import ClamsCert
import ClamsArm.Parse
import ClamsExamples.Bignum

open ClamsArm ClamsCert Clams Clams.Lowering
open ClamsContracts.«bignum-playground».«src/p384.rs»

def header : String :=
  "import ClamsCert\nimport ClamsExamples.Bignum\nset_option maxRecDepth 1000000\n" ++
  "set_option maxHeartbeats 0\nopen ClamsArm ClamsCert\n" ++
  "open ClamsContracts.«bignum-playground».«src/p384.rs»\n"

def chunked {α : Type} (n : Nat) (l : List α) : List (List α) :=
  let rec go : Nat → List α → List (List α)
    | 0, rest => [rest]
    | _, [] => []
    | fuel + 1, rest => rest.take n :: go fuel (rest.drop n)
  go l.length l

def rightNested (names : List String) : String :=
  match names.reverse with
  | [] => "[]"
  | last :: rest => rest.foldl (fun acc n => s!"{n} ++ ({acc})") last

def emit (ns : String) (p : Program) (entry : Nat) (contractName : String)
    (cuts : List (Nat × Inv)) (perChunk : Nat) (withSearch : Bool) : String := Id.run do
  let chunks := chunked (max 1 perChunk) cuts
  let names := (List.range chunks.length).map (s!"cuts_{·}")
  let mut out := s!"namespace {ns}\ndef prog : Program := {reprStr p}\n"
  out := out ++ s!"def setup : Setup := ⟨{contractName}.head!, 4096⟩\n"
  for (name, c) in names.zip chunks do
    out := out ++ s!"def {name} : List (Nat × Inv) := {reprStr c}\n"
  out := out ++ s!"def cuts : List (Nat × Inv) := {rightNested names}\n"
  out := out ++ "def chk (q : Nat × Inv) : Bool := walk setup prog cuts (prog.size + 1) true q.2.toState q.1\n"
  out := out ++ "set_option profiler true in\ntheorem shape : (decide (setup.contract.isa = .aarch64) && setup.contract.pointerElements.isEmpty) = true := by decide +kernel\n"
  out := out ++ s!"set_option profiler true in\ntheorem entry_ok : walk setup prog cuts (prog.size + 1) false (initial setup.contract) {entry} = true := by decide +kernel\n"
  for name in names do
    out := out ++ s!"set_option profiler true in\ntheorem {name}_ok : {name}.all chk = true := by decide +kernel\n"
  let combined := match names.reverse with
    | [] => "(rfl : ([] : List (Nat × Inv)).all chk = true)"
    | last :: rest => rest.foldl (fun acc n => s!"(all_append_of {n}_ok {acc})") s!"{last}_ok"
  out := out ++ s!"theorem cert : check setup prog {entry} cuts = true := check_of_parts shape entry_ok ({combined} : cuts.all chk = true)\n"
  out := out ++ s!"theorem safe : setup.contract.SafeOnStack 4096 (fun _ _ => []) (Runs prog {entry}) := check_sound cert\n"
  if withSearch then
    out := out ++ s!"set_option profiler true in\ntheorem searched : check setup prog {entry} (search setup prog {entry}) = true := by decide +kernel\n"
  out := out ++ s!"end {ns}\n#print axioms {ns}.safe\n"
  return out

def straightLine : List (String × String × List Contract) := [
  ("bignum_add_p384", "bignum_add_p384", bignum_add_p384),
  ("bignum_sub_p384", "bignum_sub_p384", bignum_sub_p384),
  ("bignum_neg_p384", "bignum_neg_p384", bignum_neg_p384),
  ("bignum_nonzero_6", "bignum_nonzero_6", bignum_nonzero_6),
  ("bignum_littleendian_6", "bignum_littleendian_6", bignum_littleendian_6),
  ("bignum_littleendian_6", "bignum_fromlebytes_6", bignum_fromlebytes_6),
  ("bignum_littleendian_6", "bignum_tolebytes_6", bignum_tolebytes_6),
  ("bignum_deamont_p384", "bignum_deamont_p384", bignum_deamont_p384),
  ("bignum_deamont_p384", "bignum_deamont_p384_alt", bignum_deamont_p384_alt),
  ("bignum_tomont_p384", "bignum_tomont_p384", bignum_tomont_p384),
  ("bignum_tomont_p384", "bignum_tomont_p384_alt", bignum_tomont_p384_alt),
  ("bignum_montmul_p384_alt", "bignum_montmul_p384_alt", bignum_montmul_p384_alt),
  ("bignum_montsqr_p384_alt", "bignum_montsqr_p384_alt", bignum_montsqr_p384_alt)]

def montinvVariant (zKind : RegionKind) (zBytes xBytes : Nat) : Contract :=
  Contract.lower .aarch64 "bignum_montinv_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addRegion zKind "z_as_mut_ptr" (.imm zBytes)
    addAbstractFrom 1 "x_as_ptr"
    addRegion .read "x_as_ptr" (.imm xBytes)

def addVariant (zKind : RegionKind) (zBytes xBytes yBytes : Nat) : Contract :=
  Contract.lower .aarch64 "bignum_add_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addRegion zKind "z_as_mut_ptr" (.imm zBytes)
    addAbstractFrom 1 "x_as_ptr"
    addRegion .read "x_as_ptr" (.imm xBytes)
    addAbstractFrom 2 "y_as_ptr"
    addRegion .read "y_as_ptr" (.imm yBytes)

def load (asmDir file : String) : IO Parse.Parsed := do
  match Parse.parse (← IO.FS.readFile s!"{asmDir}/{file}.S") with
  | .ok parsed => pure parsed
  | .error e => throw (IO.userError s!"{file}: {e}")

def entryOf (parsed : Parse.Parsed) (symbol : String) : IO Nat :=
  match parsed.entry symbol with
  | some e => pure e
  | none => throw (IO.userError s!"no symbol {symbol}")

def main (args : List String) : IO UInt32 := do
  let [asmDir, outDir] := args
    | IO.eprintln "usage: clams-bench-gen ASM_DIR OUT_DIR"; return 2
  IO.FS.createDirAll outDir
  IO.println "compiled check (search for cut points, then check):"
  let mut line := header
  for (file, symbol, contracts) in straightLine do
    let parsed ← load asmDir file
    let entry ← entryOf parsed symbol
    let setup : Setup := ⟨contracts.head!, 4096⟩
    let cuts := search setup parsed.program entry
    IO.println s!"  {symbol}: {parsed.program.size} instructions, {check setup parsed.program entry cuts}"
    line := line ++ emit symbol parsed.program entry symbol cuts 1 true
  IO.FS.writeFile s!"{outDir}/K_line.lean" line
  let inv ← load asmDir "bignum_montinv_p384"
  let invEntry ← entryOf inv "bignum_montinv_p384"
  let invSetup : Setup := ⟨bignum_montinv_p384.head!, 4096⟩
  let loopCuts := search invSetup inv.program invEntry
  IO.println s!"  bignum_montinv_p384: {inv.program.size} instructions, {loopCuts.length} loop cut(s), {check invSetup inv.program invEntry loopCuts}"
  IO.FS.writeFile s!"{outDir}/K_inv_loop.lean"
    (header ++ emit "inv" inv.program invEntry "bignum_montinv_p384" loopCuts 1 false)
  IO.FS.writeFile s!"{outDir}/K_inv_search.lean"
    (header ++ s!"namespace inv\ndef prog : Program := {reprStr inv.program}\n" ++
      "def setup : Setup := ⟨bignum_montinv_p384.head!, 4096⟩\n" ++
      s!"set_option profiler true in\ntheorem searched : check setup prog {invEntry} (search setup prog {invEntry}) = true := by decide +kernel\nend inv\n")
  IO.println "montinv dense certificates:"
  for stride in [8, 16, 32, 64, 128] do
    let t0 ← IO.monoMsNow
    let cuts := searchDense invSetup inv.program invEntry stride
    let ok := check invSetup inv.program invEntry cuts
    let t1 ← IO.monoMsNow
    IO.println s!"  stride {stride}: {cuts.length} cuts, {(reprStr cuts).length} chars, compiled search+check {t1 - t0} ms, {ok}"
    IO.FS.writeFile s!"{outDir}/K_inv_{stride}.lean"
      (header ++ emit "inv" inv.program invEntry "bignum_montinv_p384" cuts (128 / stride) false)
  IO.println "negative controls (expected true: add exact, montinv exact, montinv reserve 304; all others false):"
  let add ← load asmDir "bignum_add_p384"
  let addEntry ← entryOf add "bignum_add_p384"
  for (label, c) in [("add exact", addVariant .write 48 48 48), ("add z 40", addVariant .write 40 48 48),
      ("add x 47", addVariant .write 48 47 48), ("add y 32", addVariant .write 48 48 32),
      ("add z read-only", addVariant .read 48 48 48)] do
    let setup : Setup := ⟨c, 4096⟩
    IO.println s!"  {label}: {check setup add.program addEntry (search setup add.program addEntry)}"
  for (label, c, reserve) in [("montinv exact", montinvVariant .write 48 48, 4096),
      ("montinv z 40", montinvVariant .write 40 48, 4096), ("montinv x 40", montinvVariant .write 48 40, 4096),
      ("montinv z read-only", montinvVariant .read 48 48, 4096),
      ("montinv reserve 256", montinvVariant .write 48 48, 256),
      ("montinv reserve 304", montinvVariant .write 48 48, 304)] do
    let setup : Setup := ⟨c, reserve⟩
    IO.println s!"  {label}: {check setup inv.program invEntry (search setup inv.program invEntry)}"
  return 0
