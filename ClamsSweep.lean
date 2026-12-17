import ClamsCert.Search
import ClamsArm.Parse
import ClamsExamples.AwsLcIndex
open ClamsArm ClamsCert Clams ClamsContracts.AwsLcIndex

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



def brief (s : String) : String := (((s.splitOn "\n").head!).take 160).toString

def detail (dir symbol : String) : IO Unit := do
  let files ← System.FilePath.readDir dir
  for f in files do
    if f.path.extension = some "S" then
      if let .ok p := Parse.parse (← IO.FS.readFile f.path) then
        if let some entry := p.entry symbol then
          let c := ((all.find? (·.1 == symbol)).get!).2.head!
          let setup : Setup := ⟨c, 1024, p.data.size, p.data.toList, p.dataAlign⟩
          let cuts := searchDense setup p.program entry 32
          let fuel := walkFuel p.program
          IO.println s!"entry {entry}, cuts {cuts.map (·.1)}"
          for (pc, inv) in cuts do
            IO.println s!"cut {pc}: pivots {inv.pivots} regs {reprStr inv.regs} facts {reprStr inv.facts}"
          IO.println s!"from entry: {why setup p.program cuts fuel false (initial setup) entry []}"
          for (pc, inv) in cuts do
            IO.println s!"from cut {pc}: {why setup p.program cuts fuel true inv.toState pc []}"

def main (args : List String) : IO Unit := do
  if let [dir, symbol] := args then return ← detail dir symbol
  let [dir] := args | return
  let files ← System.FilePath.readDir dir
  let mut parsed : List (String × Parse.Parsed) := []
  for f in files do
    if f.path.extension = some "S" then
      if let .ok p := Parse.parse (← IO.FS.readFile f.path) then
        parsed := parsed ++ [(f.fileName, p)]
  for (symbol, contracts) in all do
    let some (file, p) := parsed.find? (fun (_, p) => (p.entry symbol).isSome)
      | IO.println s!"{symbol}\tNOSYMBOL"
    let entry := (p.entry symbol).get!
    let c := contracts.head!
    let t0 ← IO.monoMsNow
    let attempt (image : List UInt8) : Option Nat :=
      let widest : Setup := ⟨c, 1024, p.data.size, image, p.dataAlign⟩
      let cuts := searchDense widest p.program entry 32
      let passes (reserve : Nat) : Bool :=
        check { widest with reserve } p.program entry cuts
      if !passes 1024 then none else ((List.range 65).map (16 * ·)).findSome? fun reserve =>
        if passes reserve then some reserve else none
    let found := match attempt [] with
      | some r => some (r, "")
      | none => if p.data.isEmpty then none else (attempt p.data.toList).map (·, " with data contents")
    let t1 ← IO.monoMsNow
    (← IO.getStdout).flush
    match found with
    | some (r, how) => IO.println s!"{symbol}\t{file}\tverified reserve {r}{how}\t{t1 - t0} ms"
    | none =>
      let setup : Setup := ⟨c, 1024, p.data.size, p.data.toList, p.dataAlign⟩
      let cuts := searchDense setup p.program entry 32
      let fuel := walkFuel p.program
      let reason := match why setup p.program cuts fuel false (initial setup) entry [] with
        | some r => brief r
        | none => match cuts.findSome? (fun (q : Nat × Inv) => let pc := q.1; let inv := q.2; why setup p.program cuts fuel true inv.toState pc []) with
          | some r => brief r
          | none => "?"
      IO.println s!"{symbol}\t{file}\tFAIL\t{reason}\t{t1 - t0} ms"
