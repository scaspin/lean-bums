import ClamsCert.Search
import ClamsArm.Parse
import ClamsExamples.AwsLcIndex
open ClamsArm ClamsCert Clams ClamsContracts.AwsLcIndex

namespace ClamsBridge

inductive Sexp where
  | atom (text : String)
  | list (items : List Sexp)
  deriving Inhabited

def tokens (s : String) : List String :=
  ((s.replace "(" " ( ").replace ")" " ) ").splitOn " " |>.filter (· ≠ "")

partial def readSexp : List String → Option (Sexp × List String)
  | "(" :: rest =>
    let rec items (acc : List Sexp) : List String → Option (Sexp × List String)
      | ")" :: rest => some (.list acc.reverse, rest)
      | ts => do
        let (item, rest) ← readSexp ts
        items (item :: acc) rest
    items [] rest
  | ")" :: _ => none
  | t :: rest => some (.atom t, rest)
  | [] => none

def parseSexp (s : String) : Option Sexp := (readSexp (tokens s)).map (·.1)

def isCounter (name : String) : Bool :=
  name.startsWith "loop" && name.endsWith "_?"

def isLoopSymbol (name : String) : Bool :=
  name.startsWith "loop" && (name.splitOn "_?").length > 1

structure Names where
  counters : List String
  auxiliaries : List String

def Names.atomFor (names : Names) (name : String) : Option Atom :=
  if let some j := names.counters.idxOf? name then some (.var j)
  else if let some j := names.auxiliaries.idxOf? name then some (.var (names.counters.length + j))
  else if name = "sp" then some .entrySp
  else if name = "return" then some (.entryReg 30)
  else if name.startsWith "x" && (name.drop 1).toString.toNat?.isSome then
    some (.entryReg (name.drop 1).toString.toNat!)
  else if name.startsWith "fresh" || name.contains '?' then none
  else some (.sym name)

def powerOfTwo (k : Int) : Option Nat :=
  if 0 ≤ k ∧ k < 64 then some (2 ^ k.toNat) else none

partial def toLin (names : Names) : Sexp → Option Lin
  | .atom t =>
    match t.toInt? with
    | some n => some (Lin.ofConst n)
    | none => (names.atomFor t).map Lin.atom
  | .list [.atom op, a, b] => do
    match op with
    | "+" => return (← toLin names a).add (← toLin names b)
    | "-" => return (← toLin names a).sub (← toLin names b)
    | "*" =>
      let la ← toLin names a
      let lb ← toLin names b
      match la.norm.constant?, lb.norm.constant? with
      | some c, _ => return lb.scale c
      | _, some c => return la.scale c
      | _, _ => none
    | "lsr" | ">>" =>
      let l := (← toLin names a).norm
      let k ← (← toLin names b).norm.constant?
      let d ← powerOfTwo k
      match l.terms with
      | [(atom, 1)] => if l.const = 0 then return Lin.atom (.quot atom d)
                       else return Lin.atom (.quotOff atom l.const d)
      | _ => none
    | "%" =>
      let l := (← toLin names a).norm
      let k ← (← toLin names b).norm.constant?
      let d ← if k > 0 && (k.toNat &&& (k.toNat - 1)) = 0 then some k.toNat else none
      match l.terms with
      | [(atom, 1)] =>
        let q := if l.const = 0 then Atom.quot atom d else Atom.quotOff atom l.const d
        return l.sub ((Lin.atom q).scale d)
      | _ => none
    | "lsl" | "<<" =>
      let k ← (← toLin names b).norm.constant?
      let d ← powerOfTwo k
      return (← toLin names a).scale d
    | _ => none
  | _ => none

def factLins (op : String) (l r : Lin) : List Lin :=
  match op with
  | ">=" => [l.sub r]
  | "<=" => [r.sub l]
  | ">" => [(l.sub r).addConst (-1)]
  | "<" => [(r.sub l).addConst (-1)]
  | "==" => [l.sub r, r.sub l]
  | _ => []

partial def symbolsOf : Sexp → List String
  | .atom t => if t.toInt?.isSome then [] else [t]
  | .list items => items.flatMap symbolsOf

structure RawCut where
  index : Nat
  name : String
  taken : Bool
  regs : List (Nat × Sexp)
  facts : List (String × Sexp × Sexp)

def parseCuts (text : String) : List RawCut := Id.run do
  let mut out : List RawCut := []
  let mut current : Option RawCut := none
  for line in text.splitOn "\n" do
    match line.splitOn " " with
    | "cut" :: index :: name :: direction :: _ => current := some ⟨index.toNat!, name, direction == "taken", [], []⟩
    | "reg" :: i :: rest =>
      if let (some c, some e) := (current, parseSexp (" ".intercalate rest)) then
        current := some { c with regs := c.regs ++ [(i.toNat!, e)] }
    | "fact" :: op :: rest =>
      if let some c := current then
        match readSexp (tokens (" ".intercalate rest)) with
        | some (l, ts) => match readSexp ts with
          | some (r, _) => current := some { c with facts := c.facts ++ [(op, l, r)] }
          | none => pure ()
        | none => pure ()
    | ["end"] =>
      if let some c := current then out := out ++ [c]
      current := none
    | _ => pure ()
  return out

def mentionsVar (j : Nat) (l : Lin) : Bool := l.nonzero.any (·.1 = .var j)

def substituteEquality (j : Nat) (facts : List Lin) : List Lin :=
  let isEquality (f : Lin) : Bool :=
    (f.norm.coeff (.var j)).natAbs = 1 && facts.any (fun g => (f.add g).norm == Lin.ofConst 0)
  match facts.find? isEquality with
  | none => facts
  | some f =>
    let c := f.norm.coeff (.var j)
    let value := ((f.norm.sub ((Lin.atom (.var j)).scale c)).scale (-c)).norm
    facts.filterMap fun g =>
      let k := g.norm.coeff (.var j)
      if k = 0 then some g
      else
        let replaced := ((g.norm.sub ((Lin.atom (.var j)).scale k)).add (value.scale k)).norm
        if replaced.terms.isEmpty then none else some replaced

def translate (setup : Setup) (p : Program) (raw : RawCut) : Option (Nat × Inv) := do
  let head ← if raw.taken then p[raw.index]?.bind branchTarget else some (raw.index + 1)
  let symbols := (raw.regs.flatMap (symbolsOf ·.2)) ++
    raw.facts.flatMap (fun (_, l, r) => symbolsOf l ++ symbolsOf r)
  let counters := (symbols.filter isCounter).eraseDups
  let auxiliaries := (symbols.filter (fun s => isLoopSymbol s && !isCounter s)).eraseDups
  let names : Names := ⟨counters, auxiliaries⟩
  let regs := raw.regs.filterMap fun (i, e) => (toLin names e).map (i, ·.norm)
  let facts := raw.facts.flatMap fun (op, l, r) =>
    match toLin names l, toLin names r with
    | some a, some b => factLins op a.norm b.norm
    | _, _ => []
  let auxVars := (List.range auxiliaries.length).map (counters.length + ·)
  let facts := auxVars.foldl (fun fs j => substituteEquality j fs) facts
  let facts := eliminate (auxVars.map Atom.var) facts
  let facts := facts.filter fun f => !auxVars.any (mentionsVar · f)
  let regs := regs.filter fun (_, l) => !auxVars.any (mentionsVar · l)
  let pivots ← (List.range counters.length).mapM fun j =>
    (regs.find? fun (i, l) => i < 31 && mentionsVar j l).map (·.1)
  let general := alignFacts setup.dataAlign ++ dataFacts setup.dataSize ++ contractFacts setup.contract
  some (head, {
    regs := regs.filter (·.1 < 31)
    sp := (regs.find? (·.1 = 31)).map (·.2)
    slots := []
    pivots
    facts := general ++ facts
    lows := []
    cells := [] })

def dedup (cuts : List (Nat × Inv)) : List (Nat × Inv) :=
  cuts.foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) []

def arrivalsAll (setup : Setup) (p : Program) (entry : Nat) (cuts : List (Nat × Inv)) :
    Option (List (Nat × AState)) := do
  let heads := (cuts.map (·.1)).eraseDups
  let fuel := walkFuel p
  let fromEntry ← checkedArrivals setup p heads fuel false (initial setup) entry
  let fromCuts ← cuts.mapM fun (pc, inv) => checkedArrivals setup p heads fuel true inv.toState pc
  return fromEntry ++ fromCuts.flatten

def refineIn (inv : Inv) (σ : AState) : Inv :=
  match instOf σ inv with
  | none => refineWith inv σ
  | some inst =>
    let refined := refineWith inv σ
    { refined with
      regs := inv.regs.filter fun (k, l) => agreesIn σ.facts inst l (σ.regs k)
      sp := inv.sp.filter fun l => agreesIn σ.facts inst l σ.sp }

def weakenOnce (setup : Setup) (p : Program) (entry : Nat) (cuts : List (Nat × Inv)) :
    Option (List (Nat × Inv)) := do
  let arrived ← arrivalsAll setup p entry cuts
  match arrived.find? (fun (pc, σ) => !(cutsAt cuts pc).any (subsumes σ ·)) with
  | none => return cuts
  | some (pc, σ) =>
    let target := (cuts.zipIdx.find? fun ((q, inv), _) => q = pc && (instOf σ inv).isSome)
      |>.orElse fun _ => cuts.zipIdx.find? fun ((q, _), _) => q = pc
    let ((_, inv), i) ← target
    return cuts.set i (pc, refineIn inv σ)

def weaken (setup : Setup) (p : Program) (entry : Nat) : Nat → List (Nat × Inv) → Option (List (Nat × Inv))
  | 0, _ => none
  | n + 1, cuts =>
    if check setup p entry cuts then some cuts
    else do
      let next ← weakenOnce setup p entry cuts
      if next == cuts then none else weaken setup p entry n next

end ClamsBridge

open ClamsBridge

partial def why (setup : Setup) (p : Program) (cuts : List (Nat × Inv)) :
    Nat → Bool → AState → Nat → List String → Option String
  | 0, _, _, pc, _ => some s!"fuel at {pc}"
  | fuel + 1, start, σ, pc, trail =>
    match (if start then [] else cutsAt cuts pc) with
    | inv :: rest => if (inv :: rest).any (subsumes σ ·) then none else some s!"cut {pc} not subsumed via {trail.take 6}\n  inv={reprStr inv}\n  σregs={reprStr ((List.range 31).map σ.regs)}\n  σfacts={reprStr σ.facts}"
    | [] =>
      match p[pc]? with
      | none => some s!"no instruction at {pc}"
      | some i =>
        if i = .ret then
          match returnPc p σ with
          | some k => why setup p cuts fuel false σ k (s!"{pc}" :: trail)
          | none => if returnsToCaller σ && returnsOk setup σ then none
                    else some s!"bad return at {pc} caller={returnsToCaller σ} ok={returnsOk setup σ} x0={reprStr (σ.regs 0)} bound0={σ.bound 0}"
        else
          match astep setup i σ pc with
          | none => some s!"astep failed at {pc}: {reprStr i}\n  σregs={reprStr ((List.range 31).map σ.regs)}\n  σsp={reprStr σ.sp}\n  facts={reprStr σ.facts}"
          | some next => next.findSome? fun q => why setup p cuts fuel false q.1 q.2 (s!"{pc}" :: trail)




def leastReserve (passes : Nat → Bool) : Option Nat :=
  if !passes 1024 then none else ((List.range 65).map (16 * ·)).find? passes

def detail (dir cutsDir symbol : String) : IO Unit := do
  for f in ← System.FilePath.readDir dir do
    if f.path.extension = some "S" then
      if let .ok p := Parse.parse (← IO.FS.readFile f.path) then
        if let some entry := p.entry symbol then
          let c := ((all.find? (·.1 == symbol)).get!).2.head!
          let setup : Setup := ⟨c, 1024, p.data.size, p.data.toList, p.dataAlign⟩
          let raws := parseCuts (← IO.FS.readFile (cutsDir / s!"{symbol}.cuts" : System.FilePath))
          let cuts := dedup (raws.filterMap (translate setup p.program))
          IO.println s!"entry {entry}"
          for (pc, inv) in cuts do
            IO.println s!"cut {pc} ({reprStr p.program[pc]?}): pivots {inv.pivots}\n regs {reprStr inv.regs}\n sp {reprStr inv.sp}\n facts {reprStr (inv.facts.drop ((contractFacts c).length + (alignFacts p.dataAlign).length + (dataFacts p.data.size).length))}"
          let fuel := walkFuel p.program
          let cuts ← match weaken setup p.program entry 200 cuts with
            | some w => do IO.println "weakening succeeded"; pure w
            | none => do
              let rec go : Nat → List (Nat × Inv) → List (Nat × Inv)
                | 0, cs => cs
                | n + 1, cs => match weakenOnce setup p.program entry cs with
                  | some next => if next == cs then cs else go n next
                  | none => cs
              let last := go 200 cuts
              IO.println s!"weakening stopped; arrivals {(arrivalsAll setup p.program entry last).isSome}"
              let heads := (last.map (·.1)).eraseDups
              let reach := fun (start : Bool) (σ : AState) (pc : Nat) =>
                why setup p.program (heads.map fun h => (h, ({ regs := [], sp := none, slots := [], pivots := [], facts := [], lows := [], cells := [] } : Inv))) fuel start σ pc []
              IO.println s!"  entry walk: {(reach false (initial setup) entry).map (·.take 600)}"
              for (pc, inv) in last do
                IO.println s!"  cut {pc} walk: {(reach true inv.toState pc).map (·.take 600)}"
              for (pc, inv) in last do
                IO.println s!"weakened cut {pc}: regs {(inv.regs.map (·.1))} facts {reprStr (inv.facts.drop ((contractFacts c).length + (alignFacts p.dataAlign).length + (dataFacts p.data.size).length))}"
              pure last
          IO.println s!"from entry: {why setup p.program cuts fuel false (initial setup) entry []}"
          for (pc, inv) in cuts do
            IO.println s!"from cut {pc}: {why setup p.program cuts fuel true inv.toState pc []}"

def main (args : List String) : IO Unit := do
  if let [dir, cutsDir, symbol] := args then return ← detail dir cutsDir symbol
  let [dir, cutsDir] := args | IO.println "usage: clams-bridge ASM_DIR CUTS_DIR [SYMBOL]"
  let files ← System.FilePath.readDir dir
  let mut parsed : List (String × Parse.Parsed) := []
  for f in files do
    if f.path.extension = some "S" then
      if let .ok p := Parse.parse (← IO.FS.readFile f.path) then
        parsed := parsed ++ [(f.fileName, p)]
  for (symbol, contracts) in all do
    let some (_, p) := parsed.find? (fun (_, p) => (p.entry symbol).isSome)
      | IO.println s!"{symbol}\tNOSYMBOL"
    let entry := (p.entry symbol).get!
    let c := contracts.head!
    let path : System.FilePath := cutsDir / s!"{symbol}.cuts"
    let raws ← if ← path.pathExists then pure (parseCuts (← IO.FS.readFile path)) else pure []
    let t0 ← IO.monoMsNow
    let outcome (image : List UInt8) : String × Option Nat :=
      let widest : Setup := ⟨c, 1024, p.data.size, image, p.dataAlign⟩
      let translated := raws.filterMap (translate widest p.program)
      let cuts := dedup translated
      let reserveWith (cs : List (Nat × Inv)) := leastReserve fun reserve =>
        check { widest with reserve } p.program entry cs
      match reserveWith cuts with
      | some r => ("bums cuts", some r)
      | none =>
        match weaken widest p.program entry 200 cuts with
        | some weakened => match reserveWith weakened with
          | some r => ("bums cuts weakened", some r)
          | none => ("fail", none)
        | none => ("fail", none)
    let (how, reserve) := match outcome [] with
      | (h, some r) => (h, some r)
      | _ => if p.data.isEmpty then ("fail", none) else outcome p.data.toList
    let t1 ← IO.monoMsNow
    let translatedCount := (raws.filterMap (translate ⟨c, 1024, p.data.size, [], p.dataAlign⟩ p.program ·)).length
    IO.println s!"{symbol}\t{raws.length} cuts ({translatedCount} translated)\t{how}{match reserve with | some r => s!" reserve {r}" | none => ""}\t{t1 - t0} ms"
    (← IO.getStdout).flush
