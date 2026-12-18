import ClamsTools
import ClamsExamples.Bignum
import ClamsExamples.AwsLc

open ClamsArm ClamsCert Clams Clams.Lowering

def p384Contracts : List (String × List Contract) :=
  contracts_in% ClamsContracts.«bignum-playground».«src/p384.rs»

def awsLcContracts : List (String × List Contract) := contracts_in% ClamsContracts.«crypto-playground»

def leanHeader (imports : List String) (contracts : String) : String :=
  String.join (("ClamsCert" :: imports).map (s!"import {·}\n")) ++
    s!"set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nopen ClamsArm ClamsCert\nopen {contracts}\n"

def p384Header : String :=
  leanHeader ["ClamsExamples.Bignum"] "ClamsContracts.«bignum-playground».«src/p384.rs»"

def awsLcHeader (imports : List String) : String :=
  leanHeader ("ClamsExamples.AwsLc" :: imports) "ClamsContracts.«crypto-playground»"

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

def theoremByKernel (statement : String) : String :=
  s!"set_option profiler true in\ntheorem {statement} := by decide +kernel\n"

def emitWith (ns progDef : String) (entry : Nat) (contractName : String) (reserve dataSize dataAlign : Nat)
    (image : List UInt8) (cuts : List (Nat × Inv)) (perChunk : Nat) (withSearch : Bool) : String :=
  let chunks := chunked (max 1 perChunk) cuts
  let names := (List.range chunks.length).map (s!"cuts_{·}")
  let combined := match names.reverse with
    | [] => "(rfl : ([] : List (Nat × Inv)).all chk = true)"
    | last :: rest => rest.foldl (fun acc n => s!"(all_append_of {n}_ok {acc})") s!"{last}_ok"
  let soundness := if image.isEmpty then
      s!"theorem safe : setup.contract.SafeOnStack {reserve} (programData {dataSize}) (Runs prog {dataSize} {dataAlign} [] {entry}) := check_sound_without_image cert rfl\n"
    else
      s!"theorem safe : SafeWithImage setup.contract {reserve} setup.image.length (programData {dataSize}) (Runs prog {dataSize} {dataAlign} setup.image {entry}) := check_sound cert\n"
  s!"namespace {ns}\n{progDef}" ++
  s!"def setup : Setup := ⟨{contractName}.head!, {reserve}, {dataSize}, {reprStr image}, {dataAlign}⟩\n" ++
  String.join ((names.zip chunks).map fun (name, c) => s!"def {name} : List (Nat × Inv) := {reprStr c}\n") ++
  s!"def cuts : List (Nat × Inv) := {rightNested names}\n" ++
  "def chk (q : Nat × Inv) : Bool := walk setup prog cuts (walkFuel prog) true q.2.toState q.1\n" ++
  theoremByKernel "shape : (decide (setup.contract.isa = .aarch64) && setup.contract.pointerElements.isEmpty) = true" ++
  theoremByKernel s!"entry_ok : walk setup prog cuts (walkFuel prog) false (initial setup) {entry} = true" ++
  String.join (names.map fun name => theoremByKernel s!"{name}_ok : {name}.all chk = true") ++
  s!"theorem cert : check setup prog {entry} cuts = true := check_of_parts shape entry_ok ({combined} : cuts.all chk = true)\n" ++
  soundness ++
  (if withSearch then theoremByKernel s!"searched : check setup prog {entry} (search setup prog {entry}) = true" else "") ++
  s!"end {ns}\n#print axioms {ns}.safe\n"

def emit (ns : String) (p : Program) (entry : Nat) (contractName : String)
    (cuts : List (Nat × Inv)) (perChunk : Nat) (withSearch : Bool) : String :=
  emitWith ns s!"def prog : Program := {reprStr p}\n" entry contractName 4096 0 0 [] cuts perChunk withSearch

def pointerRegions (symbol : String) (regions : List (String × RegionKind × Nat))
    (conditions : Lowering Unit := pure ()) : Contract :=
  Contract.lower .aarch64 symbol do
    conditions
    for ((name, kind, bytes), argument) in regions.zipIdx do
      addAbstractFrom argument name
      addRegion kind name (.imm bytes)

def montinvVariant (zKind : RegionKind) (zBytes xBytes : Nat) : Contract :=
  pointerRegions "bignum_montinv_p384" [("z_as_mut_ptr", zKind, zBytes), ("x_as_ptr", .read, xBytes)]

def addVariant (zKind : RegionKind) (zBytes xBytes yBytes : Nat) : Contract :=
  pointerRegions "bignum_add_p384"
    [("z_as_mut_ptr", zKind, zBytes), ("x_as_ptr", .read, xBytes), ("y_as_ptr", .read, yBytes)]

def p256Variant (symbol : String) (res a b : Nat) : Contract :=
  pointerRegions symbol [("res", .write, res), ("a", .read, a), ("b", .read, b)]

def beeuVariant (out a n : Nat) (hi : Int) : Contract :=
  pointerRegions "beeu_mod_inverse_vartime" [("out", .write, out), ("a", .read, a), ("n", .read, n)]
    (requireOfReturnValue ⟨"ok", (.unsigned 32), [((.imm 0), (.imm hi))]⟩)

def mlkemReduceVariant (bytes : Nat) : Contract :=
  pointerRegions "mlkem_poly_reduce_asm" [("p", .write, bytes)]

def bnVariant (name : String) (outputBytes : Term) (linkB : Bool) (hi : Int) : Contract :=
  Contract.lower .aarch64 name do
    requireOfReturnValue ⟨"carry", (.unsigned 32), [((.imm 0), (.imm hi))]⟩
    addAbstractFrom 0 "output"
    addRegion .write "output" outputBytes
    addAbstractFrom 1 "a"
    addRegion .read "a" (.bin .mul (.sym "a_len") (.imm 8))
    addAbstractFrom 2 "b"
    addRegion .read "b" (.bin .mul (.sym "b_len") (.imm 8))
    addAbstractFrom 3 "output_len"
    addInvariant ⟨.eq, (.sym "output_len"), (.sym "a_len")⟩
    if linkB then addInvariant ⟨.eq, (.sym "output_len"), (.sym "b_len")⟩

def blockHashVariant (symbol : String) (inputBytes : Term) (atLeastOneBlock : Bool) (context : Nat) :
    Contract :=
  Contract.lower .aarch64 symbol do
    addAbstractFrom 0 "context"
    addRegion .write "context" (.imm context)
    addAbstractFrom 1 "input"
    addRegion .read "input" inputBytes
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 64))
    if atLeastOneBlock then addInvariant ⟨.ge, (.sym "input_len"), (.imm 64)⟩

def aesBlockVariant (symbol : String) (input output keys : Nat) (withRounds : Bool) (hiRounds : Int)
    (even : Bool) : Contract :=
  Contract.lower .aarch64 symbol do
    for ((name, kind, bytes), argument) in
        [("input_as_ptr", RegionKind.read, input), ("output_as_mut_ptr", .write, output),
         ("keys_as_mut_ptr", .read, keys)].zipIdx do
      addAbstractFrom argument name
      addInvariant ⟨.ne, (.sym name), (.imm 0)⟩
      addRegion kind name (.imm bytes)
    if withRounds then
      addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
      addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
      addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
      addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 10)⟩
      addInvariant ⟨.le, (.sym "keys_field1"), (.imm hiRounds)⟩
      if even then addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 0)⟩

structure Control where
  symbol : String
  label : String
  contract : Contract
  reserve : Nat
  expected : Bool
  image : List UInt8 := []
  dataSize : Option Nat := none

def controlsOf (symbol : String) (rows : List (String × Contract × Nat × Bool)) : List Control :=
  rows.map fun (label, contract, reserve, expected) =>
    { symbol, label := s!"{symbol} {label}", contract, reserve, expected }

def p256Controls (parsed : Parse.Parsed) : List Control :=
  let row (symbol label : String) (contract : Contract) (reserve dataSize : Nat) : Control :=
    { symbol, label, contract, reserve, expected := false, dataSize }
  let mulMont := "ecp_nistz256_mul_mont"
  let pointAdd := "ecp_nistz256_point_add"
  let dataSize := parsed.data.size
  [row mulMont "mul_mont res 24" (p256Variant mulMont 24 32 32) 4096 dataSize,
   row mulMont "mul_mont b 24" (p256Variant mulMont 32 32 24) 4096 dataSize,
   row mulMont "mul_mont without data" (p256Variant mulMont 32 32 32) 4096 0,
   row mulMont "mul_mont data 24 bytes" (p256Variant mulMont 32 32 32) 4096 24,
   row pointAdd "point_add a 88" (p256Variant pointAdd 96 88 96) 4096 dataSize,
   row pointAdd "point_add reserve 256" (p256Variant pointAdd 96 96 96) 256 dataSize]

def bnControls : List Control :=
  let len8 : Term := .bin .mul (.sym "output_len") (.imm 8)
  ["bn_add_words", "bn_sub_words"].flatMap fun symbol => controlsOf symbol [
    ("exact", bnVariant symbol len8 true 1, 0, true),
    ("output 8*len-8", bnVariant symbol (.bin .sub len8 (.imm 8)) true 1, 0, false),
    ("b unlinked", bnVariant symbol len8 false 1, 0, false),
    ("returns 0 only", bnVariant symbol len8 true 0, 0, false)]

def inputLen : Term := .sym "input_len"

def inputLenMinusOne : Term := .bin .sub inputLen (.imm 1)

def sha256NohwControls (parsed : Parse.Parsed) : List Control :=
  let symbol := "sha256_block_data_order_nohw"
  let v := blockHashVariant symbol
  let image := parsed.data.toList
  let row (label : String) (contract : Contract) (reserve : Nat) (image : List UInt8) (expected : Bool) :
      Control :=
    { symbol, label := s!"{symbol} {label}", contract, reserve, expected, image }
  [row "exact" (v inputLen true 32) 144 image true,
   row "without data contents" (v inputLen true 32) 144 [] false,
   row "table terminator 1" (v inputLen true 32) 144 (image.set 256 1) false,
   row "input len-1" (v inputLenMinusOne true 32) 144 image false,
   row "context 31" (v inputLen true 31) 144 image false,
   row "reserve 128" (v inputLen true 32) 128 image false]

def blockHashControls (symbol : String) (context reserve smallerContext smallerReserve : Nat) :
    List Control :=
  let v := blockHashVariant symbol
  controlsOf symbol [
    ("exact", v inputLen true context, reserve, true),
    ("input len-1", v inputLenMinusOne true context, reserve, false),
    ("no block minimum", v inputLen false context, reserve, false),
    (s!"context {smallerContext}", v inputLen true smallerContext, reserve, false),
    (s!"reserve {smallerReserve}", v inputLen true context, smallerReserve, false)]

def md5Controls : List Control :=
  let v := blockHashVariant "md5_block_asm_data_order"
  controlsOf "md5_block_asm_data_order" [
    ("exact", v inputLen true 16, 80, true),
    ("no block minimum", v inputLen false 16, 80, false),
    ("input len-1", v inputLenMinusOne true 16, 80, false),
    ("context 12", v inputLen true 12, 80, false),
    ("reserve 64", v inputLen true 16, 64, false)]

def beeuControls : List Control :=
  controlsOf "beeu_mod_inverse_vartime" [
    ("exact", beeuVariant 32 32 32 1, 112, true),
    ("out 24", beeuVariant 24 32 32 1, 112, false),
    ("a 24", beeuVariant 32 24 32 1, 112, false),
    ("n 24", beeuVariant 32 32 24 1, 112, false),
    ("returns 0 only", beeuVariant 32 32 32 0, 112, false),
    ("reserve 96", beeuVariant 32 32 32 1, 96, false)]

def mlkemReduceControls : List Control :=
  controlsOf "mlkem_poly_reduce_asm" [
    ("exact", mlkemReduceVariant 512, 0, true),
    ("p 511", mlkemReduceVariant 511, 0, false),
    ("p 496", mlkemReduceVariant 496, 0, false)]

def aesControls : List Control :=
  let enc := aesBlockVariant "aes_hw_encrypt"
  let dec := aesBlockVariant "aes_hw_decrypt"
  controlsOf "aes_hw_encrypt" [
    ("exact", enc 16 16 244 true 14 true, 0, true),
    ("input 15", enc 15 16 244 true 14 true, 0, false),
    ("output 15", enc 16 15 244 true 14 true, 0, false),
    ("keys 228", enc 16 16 228 true 14 true, 0, false),
    ("rounds up to 16", enc 16 16 244 true 16 true, 0, false),
    ("odd rounds allowed", enc 16 16 244 true 14 false, 0, true),
    ("odd rounds up to 15", enc 16 16 244 true 15 false, 0, false),
    ("rounds unknown", enc 16 16 244 false 14 true, 0, false)] ++
  controlsOf "aes_hw_decrypt" [
    ("exact", dec 16 16 244 true 14 true, 0, true),
    ("keys 228", dec 16 16 228 true 14 true, 0, false),
    ("rounds up to 16", dec 16 16 244 true 16 true, 0, false)]

structure Suite where
  name : String
  file : String
  tag : String
  symbols : List String
  withImage : Bool := false
  controlsHeading : String := "controls:"
  controls : Parse.Parsed → List Control := fun _ => []

def suites : List Suite := [
  { name := "p256", file := "p256-armv8-asm", tag := "P256",
    symbols := ["ecp_nistz256_mul_mont", "ecp_nistz256_sqr_mont", "ecp_nistz256_div_by_2",
      "ecp_nistz256_mul_by_2", "ecp_nistz256_mul_by_3", "ecp_nistz256_sub", "ecp_nistz256_neg",
      "ecp_nistz256_ord_mul_mont", "ecp_nistz256_ord_sqr_mont", "ecp_nistz256_point_double",
      "ecp_nistz256_point_add", "ecp_nistz256_point_add_affine"],
    controlsHeading := "negative controls (all expected false):", controls := p256Controls },
  { name := "bn", file := "bn-armv8", tag := "Bn", symbols := ["bn_add_words", "bn_sub_words"],
    controls := fun _ => bnControls },
  { name := "sha1", file := "sha1-armv8", tag := "Sha1", symbols := ["sha1_block_data_order_nohw"],
    controls := fun _ => blockHashControls "sha1_block_data_order_nohw" 20 96 16 80 },
  { name := "beeu", file := "p256_beeu-armv8-asm", tag := "Beeu", symbols := ["beeu_mod_inverse_vartime"],
    controls := fun _ => beeuControls },
  { name := "ghash", file := "ghashv8-armx", tag := "Ghash", symbols := ["gcm_init_v8", "gcm_gmult_v8"] },
  { name := "ghashneon", file := "ghash-neon-armv8", tag := "GhashNeon", symbols := ["gcm_init_neon"] },
  { name := "sha256hw", file := "sha256-armv8", tag := "Sha256Hw", symbols := ["sha256_block_data_order_hw"],
    controls := fun _ => blockHashControls "sha256_block_data_order_hw" 32 16 31 0 },
  { name := "mlkemntt", file := "ntt", tag := "MlkemNtt", symbols := ["mlkem_ntt_asm"] },
  { name := "mldsantt", file := "ntt_aarch64_asm", tag := "MldsaNtt", symbols := ["mldsa_ntt_aarch64_asm"] },
  { name := "mlkemreduce", file := "poly_reduce_asm", tag := "MlkemReduce", symbols := ["mlkem_poly_reduce_asm"],
    controls := fun _ => mlkemReduceControls },
  { name := "aes", file := "aesv8-armx", tag := "Aes",
    symbols := ["aes_hw_set_encrypt_key", "aes_hw_encrypt", "aes_hw_decrypt"],
    controls := fun _ => aesControls },
  { name := "sha256nohw", file := "sha256-armv8", tag := "Sha256Nohw", symbols := ["sha256_block_data_order_nohw"],
    withImage := true, controls := sha256NohwControls },
  { name := "md5", file := "md5-armv8", tag := "Md5", symbols := ["md5_block_asm_data_order"],
    controls := fun _ => md5Controls },
  { name := "gcm", file := "aesv8-gcm-armv8", tag := "Gcm", symbols := ["aes_gcm_enc_kernel", "aes_gcm_dec_kernel"] },
  { name := "gcm8x", file := "aesv8-gcm-armv8-unroll8", tag := "Gcm8x", symbols := ["aesv8_gcm_8x_enc_128"] },
  { name := "vpaes", file := "vpaes-armv8", tag := "Vpaes",
    symbols := ["vpaes_encrypt", "vpaes_decrypt", "vpaes_set_encrypt_key", "vpaes_set_decrypt_key"] }]

def smallestReserve (c : Contract) (dataSize dataAlign : Nat) (image : List UInt8) (p : Program) (entry stride : Nat) :
    Option (Nat × List (Nat × Inv)) :=
  ((List.range 257).map (16 * ·)).findSome? fun reserve =>
    let setup : Setup := ⟨c, reserve, dataSize, image, dataAlign⟩
    let cuts := searchDense setup p entry stride
    if check setup p entry cuts then some (reserve, cuts) else none

def runControls (suite : Suite) (parsed : Parse.Parsed) (stride : Nat) : IO Nat := do
  let controls := suite.controls parsed
  if controls.isEmpty then return 0
  IO.println suite.controlsHeading
  let mut wrong := 0
  for c in controls do
    let entry ← entryOf parsed c.symbol
    let setup : Setup := ⟨c.contract, c.reserve, c.dataSize.getD parsed.data.size, c.image, parsed.dataAlign⟩
    let verdict := check setup parsed.program entry (searchDense setup parsed.program entry stride)
    if verdict ≠ c.expected then wrong := wrong + 1
    IO.println s!"  {c.label}: {verdict}"
  return wrong

def suiteMain (suite : Suite) (asmDir outDir : String) (stride : Nat) : IO UInt32 := do
  let parsed ← parseAsm asmDir suite.file
  let dataSize := parsed.data.size
  let tag := suite.tag
  IO.println s!"{suite.file}: {parsed.program.size} instructions ({parsed.unsupported.length} outside the model), {dataSize} data bytes, stride {stride}"
  IO.FS.writeFile s!"{outDir}/{tag}_prog.lean"
    (awsLcHeader [] ++ s!"namespace {tag}\ndef prog : Program := {reprStr parsed.program}\nend {tag}\n")
  let image := if suite.withImage then parsed.data.toList else []
  let mut failures := 0
  for symbol in suite.symbols do
    let contract ← contractOf awsLcContracts symbol
    let entry ← entryOf parsed symbol
    let t0 ← IO.monoMsNow
    let found := smallestReserve contract dataSize parsed.dataAlign image parsed.program entry stride
    let t1 ← IO.monoMsNow
    match found with
    | none =>
      failures := failures + 1
      IO.println s!"  {symbol}: not verified up to reserve 4096 ({t1 - t0} ms)"
      for (pc, inv) in searchDense ⟨contract, 4096, dataSize, image, parsed.dataAlign⟩ parsed.program entry stride do
        IO.println s!"    cut {pc}: {reprStr inv}"
    | some (reserve, cuts) =>
      IO.println s!"  {symbol}: verified, reserve {reserve}, {cuts.length} cuts, {t1 - t0} ms"
      IO.FS.writeFile s!"{outDir}/{tag}_{symbol}.lean" (awsLcHeader [s!"{tag}_prog"] ++ s!"open {tag}\n" ++
        emitWith s!"{tag}.{symbol}" "" entry s!"«{symbol}»" reserve dataSize parsed.dataAlign image cuts 1 false)
  let wrong ← runControls suite parsed stride
  return if failures + wrong = 0 then 0 else 1

def straightLine : List (String × String) := [
  ("bignum_add_p384", "bignum_add_p384"), ("bignum_sub_p384", "bignum_sub_p384"),
  ("bignum_neg_p384", "bignum_neg_p384"), ("bignum_nonzero_6", "bignum_nonzero_6"),
  ("bignum_littleendian_6", "bignum_littleendian_6"), ("bignum_littleendian_6", "bignum_fromlebytes_6"),
  ("bignum_littleendian_6", "bignum_tolebytes_6"), ("bignum_deamont_p384", "bignum_deamont_p384"),
  ("bignum_deamont_p384", "bignum_deamont_p384_alt"), ("bignum_tomont_p384", "bignum_tomont_p384"),
  ("bignum_tomont_p384", "bignum_tomont_p384_alt"), ("bignum_montmul_p384_alt", "bignum_montmul_p384_alt"),
  ("bignum_montsqr_p384_alt", "bignum_montsqr_p384_alt")]

def p384Main (asmDir outDir : String) : IO UInt32 := do
  IO.println "compiled check (search for cut points, then check):"
  let mut line := p384Header
  for (file, symbol) in straightLine do
    let parsed ← parseAsm asmDir file
    let entry ← entryOf parsed symbol
    let setup : Setup := ⟨← contractOf p384Contracts symbol, 4096, 0, [], 0⟩
    let cuts := search setup parsed.program entry
    IO.println s!"  {symbol}: {parsed.program.size} instructions, {check setup parsed.program entry cuts}"
    line := line ++ emit symbol parsed.program entry symbol cuts 1 true
  IO.FS.writeFile s!"{outDir}/K_line.lean" line
  let inv ← parseAsm asmDir "bignum_montinv_p384"
  let invEntry ← entryOf inv "bignum_montinv_p384"
  let invSetup : Setup := ⟨← contractOf p384Contracts "bignum_montinv_p384", 4096, 0, [], 0⟩
  let loopCuts := search invSetup inv.program invEntry
  IO.println s!"  bignum_montinv_p384: {inv.program.size} instructions, {loopCuts.length} loop cut(s), {check invSetup inv.program invEntry loopCuts}"
  IO.FS.writeFile s!"{outDir}/K_inv_loop.lean"
    (p384Header ++ emit "inv" inv.program invEntry "bignum_montinv_p384" loopCuts 1 false)
  IO.FS.writeFile s!"{outDir}/K_inv_search.lean"
    (p384Header ++ s!"namespace inv\ndef prog : Program := {reprStr inv.program}\n" ++
      "def setup : Setup := ⟨bignum_montinv_p384.head!, 4096, 0, [], 0⟩\n" ++
      theoremByKernel s!"searched : check setup prog {invEntry} (search setup prog {invEntry}) = true" ++ "end inv\n")
  IO.println "montinv dense certificates:"
  for stride in [8, 16, 32, 64, 128] do
    let t0 ← IO.monoMsNow
    let cuts := searchDense invSetup inv.program invEntry stride
    let ok := check invSetup inv.program invEntry cuts
    let t1 ← IO.monoMsNow
    IO.println s!"  stride {stride}: {cuts.length} cuts, {(reprStr cuts).length} chars, compiled search+check {t1 - t0} ms, {ok}"
    IO.FS.writeFile s!"{outDir}/K_inv_{stride}.lean"
      (p384Header ++ emit "inv" inv.program invEntry "bignum_montinv_p384" cuts (128 / stride) false)
  IO.println "negative controls (expected true: add exact, montinv exact, montinv reserve 304; all others false):"
  let add ← parseAsm asmDir "bignum_add_p384"
  let addEntry ← entryOf add "bignum_add_p384"
  for (label, c, reserve, parsed, entry) in [
      ("add exact", addVariant .write 48 48 48, 4096, add, addEntry),
      ("add z 40", addVariant .write 40 48 48, 4096, add, addEntry),
      ("add x 47", addVariant .write 48 47 48, 4096, add, addEntry),
      ("add y 32", addVariant .write 48 48 32, 4096, add, addEntry),
      ("add z read-only", addVariant .read 48 48 48, 4096, add, addEntry),
      ("montinv exact", montinvVariant .write 48 48, 4096, inv, invEntry),
      ("montinv z 40", montinvVariant .write 40 48, 4096, inv, invEntry),
      ("montinv x 40", montinvVariant .write 48 40, 4096, inv, invEntry),
      ("montinv z read-only", montinvVariant .read 48 48, 4096, inv, invEntry),
      ("montinv reserve 256", montinvVariant .write 48 48, 256, inv, invEntry),
      ("montinv reserve 304", montinvVariant .write 48 48, 304, inv, invEntry)] do
    let setup : Setup := ⟨c, reserve, 0, [], 0⟩
    IO.println s!"  {label}: {check setup parsed.program entry (search setup parsed.program entry)}"
  return 0

def usage : IO UInt32 := do
  IO.eprintln "usage: clams-bench-gen ASM_DIR OUT_DIR | clams-bench-gen p256|bn ASM_DIR OUT_DIR STRIDE"
  return 2

def main : List String → IO UInt32
  | [name, asmDir, outDir, stride] => do
    let some suite := suites.find? (·.name == name) | usage
    IO.FS.createDirAll outDir
    suiteMain suite asmDir outDir stride.toNat!
  | [asmDir, outDir] => do
    IO.FS.createDirAll outDir
    p384Main asmDir outDir
  | _ => usage
