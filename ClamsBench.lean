import ClamsCert
import ClamsArm.Parse
import ClamsExamples.Bignum
import ClamsExamples.AwsLc

open ClamsArm ClamsCert Clams Clams.Lowering
open ClamsContracts.«bignum-playground».«src/p384.rs»

def header : String :=
  "import ClamsCert\nimport ClamsExamples.Bignum\nset_option maxRecDepth 1000000\n" ++
  "set_option maxHeartbeats 0\nopen ClamsArm ClamsCert\n" ++
  "open ClamsContracts.«bignum-playground».«src/p384.rs»\n"

def p256Header : String :=
  "import ClamsCert\nimport ClamsExamples.AwsLc\nset_option maxRecDepth 1000000\n" ++
  "set_option maxHeartbeats 0\nopen ClamsArm ClamsCert\n" ++
  "open ClamsContracts.«crypto-playground»\n"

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

def emitWith (ns : String) (progDef : String) (entry : Nat) (contractName : String)
    (reserve dataSize dataAlign : Nat) (image : List UInt8) (cuts : List (Nat × Inv)) (perChunk : Nat) (withSearch : Bool) :
    String := Id.run do
  let chunks := chunked (max 1 perChunk) cuts
  let names := (List.range chunks.length).map (s!"cuts_{·}")
  let mut out := s!"namespace {ns}\n{progDef}"
  out := out ++ s!"def setup : Setup := ⟨{contractName}.head!, {reserve}, {dataSize}, {reprStr image}, {dataAlign}⟩\n"
  for (name, c) in names.zip chunks do
    out := out ++ s!"def {name} : List (Nat × Inv) := {reprStr c}\n"
  out := out ++ s!"def cuts : List (Nat × Inv) := {rightNested names}\n"
  out := out ++ "def chk (q : Nat × Inv) : Bool := walk setup prog cuts (walkFuel prog) true q.2.toState q.1\n"
  out := out ++ "set_option profiler true in\ntheorem shape : (decide (setup.contract.isa = .aarch64) && setup.contract.pointerElements.isEmpty) = true := by decide +kernel\n"
  out := out ++ s!"set_option profiler true in\ntheorem entry_ok : walk setup prog cuts (walkFuel prog) false (initial setup) {entry} = true := by decide +kernel\n"
  for name in names do
    out := out ++ s!"set_option profiler true in\ntheorem {name}_ok : {name}.all chk = true := by decide +kernel\n"
  let combined := match names.reverse with
    | [] => "(rfl : ([] : List (Nat × Inv)).all chk = true)"
    | last :: rest => rest.foldl (fun acc n => s!"(all_append_of {n}_ok {acc})") s!"{last}_ok"
  out := out ++ s!"theorem cert : check setup prog {entry} cuts = true := check_of_parts shape entry_ok ({combined} : cuts.all chk = true)\n"
  out := out ++ (if image.isEmpty then
    s!"theorem safe : setup.contract.SafeOnStack {reserve} (programData {dataSize}) (Runs prog {dataSize} {dataAlign} [] {entry}) := check_sound_without_image cert rfl\n"
  else
    s!"theorem safe : SafeWithImage setup.contract {reserve} setup.image.length (programData {dataSize}) (Runs prog {dataSize} {dataAlign} setup.image {entry}) := check_sound cert\n")
  if withSearch then
    out := out ++ s!"set_option profiler true in\ntheorem searched : check setup prog {entry} (search setup prog {entry}) = true := by decide +kernel\n"
  out := out ++ s!"end {ns}\n#print axioms {ns}.safe\n"
  return out

def emit (ns : String) (p : Program) (entry : Nat) (contractName : String)
    (cuts : List (Nat × Inv)) (perChunk : Nat) (withSearch : Bool) : String :=
  emitWith ns s!"def prog : Program := {reprStr p}\n" entry contractName 4096 0 0 [] cuts perChunk withSearch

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

open ClamsContracts.«crypto-playground» in
def p256Functions : List (String × List Contract) := [
  ("ecp_nistz256_mul_mont", «ecp_nistz256_mul_mont»),
  ("ecp_nistz256_sqr_mont", «ecp_nistz256_sqr_mont»),
  ("ecp_nistz256_div_by_2", «ecp_nistz256_div_by_2»),
  ("ecp_nistz256_mul_by_2", «ecp_nistz256_mul_by_2»),
  ("ecp_nistz256_mul_by_3", «ecp_nistz256_mul_by_3»),
  ("ecp_nistz256_sub", «ecp_nistz256_sub»),
  ("ecp_nistz256_neg", «ecp_nistz256_neg»),
  ("ecp_nistz256_ord_mul_mont", «ecp_nistz256_ord_mul_mont»),
  ("ecp_nistz256_ord_sqr_mont", «ecp_nistz256_ord_sqr_mont»),
  ("ecp_nistz256_point_double", «ecp_nistz256_point_double»),
  ("ecp_nistz256_point_add", «ecp_nistz256_point_add»),
  ("ecp_nistz256_point_add_affine", «ecp_nistz256_point_add_affine»)]

open ClamsContracts.«crypto-playground» in
def bnFunctions : List (String × List Contract) := [
  ("bn_add_words", «bn_add_words»),
  ("bn_sub_words", «bn_sub_words»)]

open ClamsContracts.«crypto-playground» in
def sha1Functions : List (String × List Contract) := [
  ("sha1_block_data_order_nohw", «sha1_block_data_order_nohw»)]

open ClamsContracts.«crypto-playground» in
def beeuFunctions : List (String × List Contract) := [
  ("beeu_mod_inverse_vartime", «beeu_mod_inverse_vartime»)]

open ClamsContracts.«crypto-playground» in
def ghashFunctions : List (String × List Contract) := [
  ("gcm_init_v8", «gcm_init_v8»), ("gcm_gmult_v8", «gcm_gmult_v8»)]

open ClamsContracts.«crypto-playground» in
def ghashNeonFunctions : List (String × List Contract) := [
  ("gcm_init_neon", «gcm_init_neon»)]

open ClamsContracts.«crypto-playground» in
def sha256HwFunctions : List (String × List Contract) := [
  ("sha256_block_data_order_hw", «sha256_block_data_order_hw»)]

open ClamsContracts.«crypto-playground» in
def md5Functions : List (String × List Contract) := [
  ("md5_block_asm_data_order", «md5_block_asm_data_order»)]

open ClamsContracts.«crypto-playground» in
def sha256NohwFunctions : List (String × List Contract) := [
  ("sha256_block_data_order_nohw", «sha256_block_data_order_nohw»)]

open ClamsContracts.«crypto-playground» in
def mlkemReduceFunctions : List (String × List Contract) := [
  ("mlkem_poly_reduce_asm", «mlkem_poly_reduce_asm»)]

open ClamsContracts.«crypto-playground» in
def mlkemNttFunctions : List (String × List Contract) := [("mlkem_ntt_asm", «mlkem_ntt_asm»)]

open ClamsContracts.«crypto-playground» in
def mldsaNttFunctions : List (String × List Contract) := [
  ("mldsa_ntt_aarch64_asm", «mldsa_ntt_aarch64_asm»)]

open ClamsContracts.«crypto-playground» in
def aesFunctions : List (String × List Contract) := [
  ("aes_hw_set_encrypt_key", «aes_hw_set_encrypt_key»), ("aes_hw_encrypt", «aes_hw_encrypt»),
  ("aes_hw_decrypt", «aes_hw_decrypt»)]

open ClamsContracts.«crypto-playground» in
def gcmFunctions : List (String × List Contract) := [
  ("aes_gcm_enc_kernel", «aes_gcm_enc_kernel»), ("aes_gcm_dec_kernel", «aes_gcm_dec_kernel»)]

open ClamsContracts.«crypto-playground» in
def gcm8xFunctions : List (String × List Contract) := [
  ("aesv8_gcm_8x_enc_128", «aesv8_gcm_8x_enc_128»)]

open ClamsContracts.«crypto-playground» in
def vpaesFunctions : List (String × List Contract) := [
  ("vpaes_encrypt", «vpaes_encrypt»), ("vpaes_decrypt", «vpaes_decrypt»),
  ("vpaes_set_encrypt_key", «vpaes_set_encrypt_key»), ("vpaes_set_decrypt_key", «vpaes_set_decrypt_key»)]

structure Suite where
  file : String
  tag : String
  functions : List (String × List Contract)
  withImage : Bool

def suiteOf : String → Option Suite
  | "p256" => some ⟨"p256-armv8-asm", "P256", p256Functions, false⟩
  | "bn" => some ⟨"bn-armv8", "Bn", bnFunctions, false⟩
  | "sha1" => some ⟨"sha1-armv8", "Sha1", sha1Functions, false⟩
  | "beeu" => some ⟨"p256_beeu-armv8-asm", "Beeu", beeuFunctions, false⟩
  | "ghash" => some ⟨"ghashv8-armx", "Ghash", ghashFunctions, false⟩
  | "ghashneon" => some ⟨"ghash-neon-armv8", "GhashNeon", ghashNeonFunctions, false⟩
  | "sha256hw" => some ⟨"sha256-armv8", "Sha256Hw", sha256HwFunctions, false⟩
  | "mlkemntt" => some ⟨"ntt", "MlkemNtt", mlkemNttFunctions, false⟩
  | "mldsantt" => some ⟨"ntt_aarch64_asm", "MldsaNtt", mldsaNttFunctions, false⟩
  | "mlkemreduce" => some ⟨"poly_reduce_asm", "MlkemReduce", mlkemReduceFunctions, false⟩
  | "aes" => some ⟨"aesv8-armx", "Aes", aesFunctions, false⟩
  | "sha256nohw" => some ⟨"sha256-armv8", "Sha256Nohw", sha256NohwFunctions, true⟩
  | "md5" => some ⟨"md5-armv8", "Md5", md5Functions, false⟩
  | "gcm" => some ⟨"aesv8-gcm-armv8", "Gcm", gcmFunctions, false⟩
  | "gcm8x" => some ⟨"aesv8-gcm-armv8-unroll8", "Gcm8x", gcm8xFunctions, false⟩
  | "vpaes" => some ⟨"vpaes-armv8", "Vpaes", vpaesFunctions, false⟩
  | _ => none

def smallestReserve (c : Contract) (dataSize dataAlign : Nat) (image : List UInt8) (p : Program) (entry stride : Nat) :
    Option (Nat × List (Nat × Inv)) :=
  ((List.range 257).map (16 * ·)).findSome? fun reserve =>
    let setup : Setup := ⟨c, reserve, dataSize, image, dataAlign⟩
    let cuts := searchDense setup p entry stride
    if check setup p entry cuts then some (reserve, cuts) else none

def p256Controls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 := do
  let dataSize := parsed.data.size
  IO.println "negative controls (all expected false):"
  let mulMont ← entryOf parsed "ecp_nistz256_mul_mont"
  let pointAdd ← entryOf parsed "ecp_nistz256_point_add"
  let shrink (name : String) (res a b : Nat) : Contract :=
    Contract.lower .aarch64 name do
      addAbstractFrom 0 "res"
      addRegion .write "res" (.imm res)
      addAbstractFrom 1 "a"
      addRegion .read "a" (.imm a)
      addAbstractFrom 2 "b"
      addRegion .read "b" (.imm b)
  for (label, c, entry, reserve, size) in [
      ("mul_mont res 24", shrink "ecp_nistz256_mul_mont" 24 32 32, mulMont, 4096, dataSize),
      ("mul_mont b 24", shrink "ecp_nistz256_mul_mont" 32 32 24, mulMont, 4096, dataSize),
      ("mul_mont without data", shrink "ecp_nistz256_mul_mont" 32 32 32, mulMont, 4096, 0),
      ("mul_mont data 24 bytes", shrink "ecp_nistz256_mul_mont" 32 32 32, mulMont, 4096, 24),
      ("point_add a 88", shrink "ecp_nistz256_point_add" 96 88 96, pointAdd, 4096, dataSize),
      ("point_add reserve 256", shrink "ecp_nistz256_point_add" 96 96 96, pointAdd, 256, dataSize)] do
    let setup : Setup := ⟨c, reserve, size, [], parsed.dataAlign⟩
    IO.println s!"  {label}: {check setup parsed.program entry (searchDense setup parsed.program entry stride)}"
  return 0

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

def bnControls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 := do
  IO.println "controls:"
  let len8 : Term := .bin .mul (.sym "output_len") (.imm 8)
  let mut wrong := 0
  for symbol in ["bn_add_words", "bn_sub_words"] do
    let entry ← entryOf parsed symbol
    for (label, c, expected) in [
        ("exact", bnVariant symbol len8 true 1, true),
        ("output 8*len-8", bnVariant symbol (.bin .sub len8 (.imm 8)) true 1, false),
        ("b unlinked", bnVariant symbol len8 false 1, false),
        ("returns 0 only", bnVariant symbol len8 true 0, false)] do
      let setup : Setup := ⟨c, 0, 0, [], 0⟩
      let verdict := check setup parsed.program entry (searchDense setup parsed.program entry stride)
      if verdict ≠ expected then wrong := wrong + 1
      IO.println s!"  {symbol} {label}: {verdict}"
  return wrong

def blockHashVariant (symbol : String) (inputBytes : Term) (atLeastOneBlock : Bool) (context : Nat) :
    Contract :=
  Contract.lower .aarch64 symbol do
    addAbstractFrom 0 "context"
    addRegion .write "context" (.imm context)
    addAbstractFrom 1 "input"
    addRegion .read "input" inputBytes
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 64))
    if atLeastOneBlock then addInvariant ⟨.ge, (.sym "input_len"), (.imm 64)⟩

def sha1Variant := blockHashVariant "sha1_block_data_order_nohw"

def mlkemReduceVariant (bytes : Nat) : Contract :=
  Contract.lower .aarch64 "mlkem_poly_reduce_asm" do
    addAbstractFrom 0 "p"
    addRegion .write "p" (.imm bytes)

def beeuVariant (out a n : Nat) (hi : Int) : Contract :=
  Contract.lower .aarch64 "beeu_mod_inverse_vartime" do
    requireOfReturnValue ⟨"ok", (.unsigned 32), [((.imm 0), (.imm hi))]⟩
    addAbstractFrom 0 "out"
    addRegion .write "out" (.imm out)
    addAbstractFrom 1 "a"
    addRegion .read "a" (.imm a)
    addAbstractFrom 2 "n"
    addRegion .read "n" (.imm n)

def aesBlockVariant (symbol : String) (input output keys : Nat) (withRounds : Bool) (hiRounds : Int)
    (even : Bool) : Contract :=
  Contract.lower .aarch64 symbol do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.imm input)
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.imm output)
    addAbstractFrom 2 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm keys)
    if withRounds then
      addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
      addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
      addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
      addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 10)⟩
      addInvariant ⟨.le, (.sym "keys_field1"), (.imm hiRounds)⟩
      if even then addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 0)⟩

def runControlsWith (parsed : Parse.Parsed) (stride : Nat) (symbol : String)
    (cases : List (String × Contract × Nat × List UInt8 × Bool)) : IO UInt32 := do
  IO.println "controls:"
  let entry ← entryOf parsed symbol
  let mut wrong := 0
  for (label, c, reserve, image, expected) in cases do
    let setup : Setup := ⟨c, reserve, parsed.data.size, image, parsed.dataAlign⟩
    let verdict := check setup parsed.program entry (searchDense setup parsed.program entry stride)
    if verdict ≠ expected then wrong := wrong + 1
    IO.println s!"  {symbol} {label}: {verdict}"
  return wrong

def runControls (parsed : Parse.Parsed) (stride : Nat) (symbol : String)
    (cases : List (String × Contract × Nat × Bool)) : IO UInt32 :=
  runControlsWith parsed stride symbol (cases.map fun (l, c, r, e) => (l, c, r, [], e))

def sha256NohwControls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 :=
  let len : Term := .sym "input_len"
  let v := blockHashVariant "sha256_block_data_order_nohw"
  let image := parsed.data.toList
  let unterminated := image.set 256 1
  runControlsWith parsed stride "sha256_block_data_order_nohw" [
    ("exact", v len true 32, 144, image, true),
    ("without data contents", v len true 32, 144, [], false),
    ("table terminator 1", v len true 32, 144, unterminated, false),
    ("input len-1", v (.bin .sub len (.imm 1)) true 32, 144, image, false),
    ("context 31", v len true 31, 144, image, false),
    ("reserve 128", v len true 32, 128, image, false)]

def md5Controls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 :=
  let len : Term := .sym "input_len"
  let v := blockHashVariant "md5_block_asm_data_order"
  runControls parsed stride "md5_block_asm_data_order" [
    ("exact", v len true 16, 80, true),
    ("no block minimum", v len false 16, 80, false),
    ("input len-1", v (.bin .sub len (.imm 1)) true 16, 80, false),
    ("context 12", v len true 12, 80, false),
    ("reserve 64", v len true 16, 64, false)]

def sha1Controls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 :=
  let len : Term := .sym "input_len"
  runControls parsed stride "sha1_block_data_order_nohw" [
    ("exact", sha1Variant len true 20, 96, true),
    ("input len-1", sha1Variant (.bin .sub len (.imm 1)) true 20, 96, false),
    ("no block minimum", sha1Variant len false 20, 96, false),
    ("context 16", sha1Variant len true 16, 96, false),
    ("reserve 80", sha1Variant len true 20, 80, false)]

def sha256HwControls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 :=
  let len : Term := .sym "input_len"
  let v := blockHashVariant "sha256_block_data_order_hw"
  runControls parsed stride "sha256_block_data_order_hw" [
    ("exact", v len true 32, 16, true),
    ("input len-1", v (.bin .sub len (.imm 1)) true 32, 16, false),
    ("no block minimum", v len false 32, 16, false),
    ("context 31", v len true 31, 16, false),
    ("reserve 0", v len true 32, 0, false)]

def mlkemReduceControls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 :=
  runControls parsed stride "mlkem_poly_reduce_asm" [
    ("exact", mlkemReduceVariant 512, 0, true),
    ("p 511", mlkemReduceVariant 511, 0, false),
    ("p 496", mlkemReduceVariant 496, 0, false)]

def beeuControls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 :=
  runControls parsed stride "beeu_mod_inverse_vartime" [
    ("exact", beeuVariant 32 32 32 1, 112, true),
    ("out 24", beeuVariant 24 32 32 1, 112, false),
    ("a 24", beeuVariant 32 24 32 1, 112, false),
    ("n 24", beeuVariant 32 32 24 1, 112, false),
    ("returns 0 only", beeuVariant 32 32 32 0, 112, false),
    ("reserve 96", beeuVariant 32 32 32 1, 96, false)]

def aesControls (parsed : Parse.Parsed) (stride : Nat) : IO UInt32 := do
  let v := aesBlockVariant "aes_hw_encrypt"
  let enc ← runControls parsed stride "aes_hw_encrypt" [
    ("exact", v 16 16 244 true 14 true, 0, true),
    ("input 15", v 15 16 244 true 14 true, 0, false),
    ("output 15", v 16 15 244 true 14 true, 0, false),
    ("keys 228", v 16 16 228 true 14 true, 0, false),
    ("rounds up to 16", v 16 16 244 true 16 true, 0, false),
    ("odd rounds allowed", v 16 16 244 true 14 false, 0, true),
    ("odd rounds up to 15", v 16 16 244 true 15 false, 0, false),
    ("rounds unknown", v 16 16 244 false 14 true, 0, false)]
  let d := aesBlockVariant "aes_hw_decrypt"
  let dec ← runControls parsed stride "aes_hw_decrypt" [
    ("exact", d 16 16 244 true 14 true, 0, true),
    ("keys 228", d 16 16 228 true 14 true, 0, false),
    ("rounds up to 16", d 16 16 244 true 16 true, 0, false)]
  return enc + dec

def suiteMain (suite : Suite) (asmDir outDir : String) (stride : Nat) : IO UInt32 := do
  let parsed ← load asmDir suite.file
  let dataSize := parsed.data.size
  let tag := suite.tag
  IO.println s!"{suite.file}: {parsed.program.size} instructions ({parsed.unsupported.length} outside the model), {dataSize} data bytes, stride {stride}"
  let progDef := s!"def prog : Program := {reprStr parsed.program}\n"
  IO.FS.writeFile s!"{outDir}/{tag}_prog.lean"
    (p256Header ++ s!"namespace {tag}\n{progDef}end {tag}\n")
  let mut failures := 0
  for (symbol, contracts) in suite.functions do
    let entry ← entryOf parsed symbol
    let t0 ← IO.monoMsNow
    let image := if suite.withImage then parsed.data.toList else []
    let found := smallestReserve contracts.head! dataSize parsed.dataAlign image parsed.program entry stride
    let t1 ← IO.monoMsNow
    match found with
    | none =>
      failures := failures + 1
      IO.println s!"  {symbol}: not verified up to reserve 4096 ({t1 - t0} ms)"
      for (pc, inv) in searchDense ⟨contracts.head!, 4096, dataSize, image, parsed.dataAlign⟩ parsed.program entry stride do
        IO.println s!"    cut {pc}: {reprStr inv}"
    | some (reserve, cuts) =>
      IO.println s!"  {symbol}: verified, reserve {reserve}, {cuts.length} cuts, {t1 - t0} ms"
      if suite.tag = "Bn" then
        for (pc, inv) in cuts do
          IO.println s!"    cut {pc}: {reprStr inv}"
      let body := emitWith s!"{tag}.{symbol}" "" entry s!"«{symbol}»" reserve dataSize parsed.dataAlign image cuts 1 false
      IO.FS.writeFile s!"{outDir}/{tag}_{symbol}.lean"
        ((p256Header.replace "import ClamsExamples.AwsLc" s!"import ClamsExamples.AwsLc\nimport {tag}_prog") ++
          s!"open {tag}\n" ++ body)
  if suite.tag = "P256" then
    return (← p256Controls parsed stride) + failures
  if suite.tag = "Bn" then
    return (← bnControls parsed stride) + failures
  if suite.tag = "Sha1" then
    return (← sha1Controls parsed stride) + failures
  if suite.tag = "Beeu" then
    return (← beeuControls parsed stride) + failures
  if suite.tag = "Sha256Hw" then
    return (← sha256HwControls parsed stride) + failures
  if suite.tag = "MlkemReduce" then
    return (← mlkemReduceControls parsed stride) + failures
  if suite.tag = "Md5" then
    return (← md5Controls parsed stride) + failures
  if suite.tag = "Sha256Nohw" then
    return (← sha256NohwControls parsed stride) + failures
  if suite.tag = "Aes" then
    return (← aesControls parsed stride) + failures
  return if failures = 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  if let [name, asmDir, outDir, stride] := args then
    if let some suite := suiteOf name then
      IO.FS.createDirAll outDir
      return ← suiteMain suite asmDir outDir stride.toNat!
  let [asmDir, outDir] := args
    | IO.eprintln "usage: clams-bench-gen ASM_DIR OUT_DIR | clams-bench-gen p256|bn ASM_DIR OUT_DIR STRIDE"; return 2
  IO.FS.createDirAll outDir
  IO.println "compiled check (search for cut points, then check):"
  let mut line := header
  for (file, symbol, contracts) in straightLine do
    let parsed ← load asmDir file
    let entry ← entryOf parsed symbol
    let setup : Setup := ⟨contracts.head!, 4096, 0, [], 0⟩
    let cuts := search setup parsed.program entry
    IO.println s!"  {symbol}: {parsed.program.size} instructions, {check setup parsed.program entry cuts}"
    line := line ++ emit symbol parsed.program entry symbol cuts 1 true
  IO.FS.writeFile s!"{outDir}/K_line.lean" line
  let inv ← load asmDir "bignum_montinv_p384"
  let invEntry ← entryOf inv "bignum_montinv_p384"
  let invSetup : Setup := ⟨bignum_montinv_p384.head!, 4096, 0, [], 0⟩
  let loopCuts := search invSetup inv.program invEntry
  IO.println s!"  bignum_montinv_p384: {inv.program.size} instructions, {loopCuts.length} loop cut(s), {check invSetup inv.program invEntry loopCuts}"
  IO.FS.writeFile s!"{outDir}/K_inv_loop.lean"
    (header ++ emit "inv" inv.program invEntry "bignum_montinv_p384" loopCuts 1 false)
  IO.FS.writeFile s!"{outDir}/K_inv_search.lean"
    (header ++ s!"namespace inv\ndef prog : Program := {reprStr inv.program}\n" ++
      "def setup : Setup := ⟨bignum_montinv_p384.head!, 4096, 0, [], 0⟩\n" ++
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
    let setup : Setup := ⟨c, 4096, 0, [], 0⟩
    IO.println s!"  {label}: {check setup add.program addEntry (search setup add.program addEntry)}"
  for (label, c, reserve) in [("montinv exact", montinvVariant .write 48 48, 4096),
      ("montinv z 40", montinvVariant .write 40 48, 4096), ("montinv x 40", montinvVariant .write 48 40, 4096),
      ("montinv z read-only", montinvVariant .read 48 48, 4096),
      ("montinv reserve 256", montinvVariant .write 48 48, 256),
      ("montinv reserve 304", montinvVariant .write 48 48, 304)] do
    let setup : Setup := ⟨c, reserve, 0, [], 0⟩
    IO.println s!"  {label}: {check setup inv.program invEntry (search setup inv.program invEntry)}"
  return 0
