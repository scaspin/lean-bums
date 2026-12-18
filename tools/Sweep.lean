import ClamsTools
import ClamsExamples.AwsLc
open ClamsArm ClamsCert Clams

def all : List (String × List Contract) := contracts_in% ClamsContracts.«crypto-playground»

def registers (σ : AState) : String := reprStr ((List.range 31).map σ.regs)

partial def why (setup : Setup) (p : Program) (cuts : List (Nat × Inv)) :
    Nat → Bool → AState → Nat → List String → Option String
  | 0, _, _, pc, _ => some s!"fuel at {pc}"
  | fuel + 1, start, σ, pc, trail =>
    match (if start then [] else cutsAt cuts pc) with
    | inv :: rest =>
      if (inv :: rest).any (subsumes σ ·) then none
      else some s!"cut {pc} not subsumed via {trail.take 6}\n  inv={reprStr inv}\n  σregs={registers σ}\n  σfacts={reprStr σ.facts}"
    | [] => match p[pc]? with
      | none => some s!"no instruction at {pc}"
      | some .ret =>
        match returnPc p σ with
        | some k => why setup p cuts fuel false σ k (s!"{pc}" :: trail)
        | none =>
          if returnsToCaller σ && returnsOk setup σ then none
          else some s!"bad return at {pc} caller={returnsToCaller σ} ok={returnsOk setup σ} x0={reprStr (σ.regs 0)} bound0={σ.bound 0}"
      | some i =>
        match astep setup i σ pc with
        | none => some s!"astep failed at {pc}: {reprStr i}\n  σregs={registers σ}\n  σsp={reprStr σ.sp}\n  σcmp={reprStr σ.cmp}\n  facts={reprStr σ.facts}"
        | some next => next.findSome? fun q => why setup p cuts fuel false q.1 q.2 (s!"{pc}" :: trail)

def firstFailure (setup : Setup) (p : Program) (entry : Nat) (cuts : List (Nat × Inv)) : Option String :=
  let fuel := walkFuel p
  (why setup p cuts fuel false (initial setup) entry []).orElse fun _ =>
    cuts.findSome? fun (pc, inv) => why setup p cuts fuel true inv.toState pc []

def largestReserve : Nat := 2 ^ 20

def leastPassing (passes : Nat → Bool) (low high : Nat) : Nat :=
  if h : low + 1 < high then
    let mid := (low + high) / 2
    if passes (16 * mid) then leastPassing passes low mid else leastPassing passes mid high
  else 16 * high
termination_by high - low

def smallestReserve (c : Contract) (p : Parse.Parsed) (entry : Nat) (image : List UInt8) :
    Setup × List (Nat × Inv) × Option Nat :=
  let widest : Setup := ⟨c, largestReserve, p.data.size, image, p.dataAlign⟩
  let cuts := searchDense widest p.program entry 32
  let passes (reserve : Nat) : Bool := check { widest with reserve } p.program entry cuts
  (widest, cuts,
    if passes 1024 then ((List.range 65).map (16 * ·)).find? passes
    else if passes largestReserve then some (leastPassing passes 64 (largestReserve / 16))
    else none)

def detail (parsed : List (String × Parse.Parsed)) (symbol : String) : IO Unit := do
  for (_, p) in parsed do
    if let some entry := p.entry symbol then
      let setup : Setup := ⟨(all.lookup symbol).get!.head!, largestReserve, p.data.size, p.data.toList, p.dataAlign⟩
      let cuts := searchDense setup p.program entry 32
      let fuel := walkFuel p.program
      IO.println s!"entry {entry}, cuts {cuts.map (·.1)}"
      for (pc, inv) in cuts do
        IO.println s!"cut {pc}: pivots {inv.pivots} slots {reprStr inv.slots} lows {reprStr inv.lows} cells {reprStr inv.cells} regs {reprStr inv.regs} cmp {reprStr inv.cmp} facts {reprStr inv.facts}"
      IO.println s!"from entry: {why setup p.program cuts fuel false (initial setup) entry []}"
      for (pc, inv) in cuts do
        IO.println s!"from cut {pc}: {why setup p.program cuts fuel true inv.toState pc []}"

def brief (s : String) : String := (((s.splitOn "\n").head!).take 160).toString

def sweep (dir : String) (only : Option (List String)) : IO Unit := do
  let parsed ← parseAsmDir dir
  for (symbol, contracts) in all.filter (fun (n, _) => only.all (·.contains n)) do
    let some (file, p) := parsed.find? (fun (_, p) => (p.entry symbol).isSome)
      | IO.println s!"{symbol}\tNOSYMBOL"
    let entry := (p.entry symbol).get!
    let t0 ← IO.monoMsNow
    let plain := smallestReserve contracts.head! p entry []
    let ((setup, cuts, _), found) := match plain.2.2 with
      | some r => (plain, some (r, ""))
      | none =>
        if p.data.isEmpty then (plain, none)
        else
          let withData := smallestReserve contracts.head! p entry p.data.toList
          (withData, withData.2.2.map (·, " with data contents"))
    let t1 ← IO.monoMsNow
    (← IO.getStdout).flush
    match found with
    | some (r, how) => IO.println s!"{symbol}\t{file}\tverified reserve {r}{how}\t{t1 - t0} ms"
    | none =>
      let reason := ((firstFailure setup p.program entry cuts).map brief).getD "?"
      IO.println s!"{symbol}\t{file}\tFAIL\t{reason}\t{t1 - t0} ms"

def main : List String → IO Unit
  | [dir, "--only", names] => sweep dir (some (names.splitOn ","))
  | [dir, symbol] => do detail (← parseAsmDir dir) symbol
  | [dir] => sweep dir none
  | _ => IO.println "usage: clams-sweep ASM_DIR [SYMBOL | --only A,B,...]"
