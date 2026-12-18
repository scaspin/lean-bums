import Lean.Elab.Term
import ClamsCert.Search
import ClamsArm.Parse

open Lean Elab Term Meta in
elab "contracts_in% " ns:ident : term => do
  let listOfContracts := mkApp (mkConst ``List [.zero]) (mkConst ``Clams.Contract)
  let mut found : Array ((Nat × Nat) × Name) := #[]
  for (name, info) in (← getEnv).constants.map₁.toList do
    if name.getPrefix == ns.getId && info.type == listOfContracts then
      let some ranges ← findDeclarationRanges? name | continue
      found := found.push ((((← getEnv).getModuleIdxFor? name).map (·.toNat) |>.getD 0,
        ranges.range.pos.line), name)
  let sorted := found.qsort (fun ((m, l), _) ((m', l'), _) => m < m' || (m == m' && l < l')) |>.toList.map (·.2)
  let pairs := sorted.map fun name =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``String) listOfContracts
      (mkStrLit name.getString!) (mkConst name)
  mkListLit (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) listOfContracts) pairs

open ClamsArm Clams

def contractOf (contracts : List (String × List Contract)) (symbol : String) : IO Contract :=
  match contracts.lookup symbol with
  | some (c :: _) => pure c
  | _ => throw (IO.userError s!"no contract for {symbol}")

def parseAsm (asmDir stem : String) : IO Parse.Parsed := do
  match Parse.parse (← IO.FS.readFile s!"{asmDir}/{stem}.S") with
  | .ok parsed => pure parsed
  | .error e => throw (IO.userError s!"{stem}: {e}")

def parseAsmDir (dir : String) : IO (List (String × Parse.Parsed)) := do
  let mut parsed := []
  for f in ← System.FilePath.readDir dir do
    if f.path.extension = some "S" then
      if let .ok p := Parse.parse (← IO.FS.readFile f.path) then
        parsed := parsed ++ [(f.fileName, p)]
  return parsed

def entryOf (parsed : Parse.Parsed) (symbol : String) : IO Nat :=
  match parsed.entry symbol with
  | some e => pure e
  | none => throw (IO.userError s!"no symbol {symbol}")
