import ClamsCert.Search
import ClamsArm.Parse
import ClamsExamples.AwsLc
open ClamsArm ClamsCert Clams ClamsContracts.«crypto-playground»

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
          | none => some s!"astep failed at {pc}: {reprStr i}\n  σregs={reprStr ((List.range 31).map σ.regs)}\n  σsp={reprStr σ.sp}\n  σcmp={reprStr σ.cmp}\n  facts={reprStr σ.facts}"
          | some next => next.findSome? fun q => why setup p cuts fuel false q.1 q.2 (s!"{pc}" :: trail)


def all : List (String × List Contract) := [
  ("aes_hw_set_encrypt_key", «aes_hw_set_encrypt_key»),
  ("aes_hw_set_decrypt_key", «aes_hw_set_decrypt_key»),
  ("aes_hw_encrypt", «aes_hw_encrypt»),
  ("aes_hw_decrypt", «aes_hw_decrypt»),
  ("aes_hw_cbc_encrypt", «aes_hw_cbc_encrypt»),
  ("aes_hw_ctr32_encrypt_blocks", «aes_hw_ctr32_encrypt_blocks»),
  ("aes_gcm_enc_kernel", «aes_gcm_enc_kernel»),
  ("aes_gcm_dec_kernel", «aes_gcm_dec_kernel»),
  ("aesv8_gcm_8x_enc_128", «aesv8_gcm_8x_enc_128»),
  ("aesv8_gcm_8x_dec_128", «aesv8_gcm_8x_dec_128»),
  ("aesv8_gcm_8x_enc_192", «aesv8_gcm_8x_enc_192»),
  ("aesv8_gcm_8x_dec_192", «aesv8_gcm_8x_dec_192»),
  ("aesv8_gcm_8x_enc_256", «aesv8_gcm_8x_enc_256»),
  ("aesv8_gcm_8x_dec_256", «aesv8_gcm_8x_dec_256»),
  ("vpaes_set_encrypt_key", «vpaes_set_encrypt_key»),
  ("vpaes_set_decrypt_key", «vpaes_set_decrypt_key»),
  ("vpaes_cbc_encrypt", «vpaes_cbc_encrypt»),
  ("vpaes_ctr32_encrypt_blocks", «vpaes_ctr32_encrypt_blocks»),
  ("vpaes_decrypt", «vpaes_decrypt»),
  ("vpaes_encrypt", «vpaes_encrypt»),
  ("bn_add_words", «bn_add_words»),
  ("bn_sub_words", «bn_sub_words»),
  ("bn_mul_mont", «bn_mul_mont»),
  ("ChaCha20_ctr32_neon", «ChaCha20_ctr32_neon»),
  ("ChaCha20_ctr32_nohw", «ChaCha20_ctr32_nohw»),
  ("chacha20_poly1305_seal", «chacha20_poly1305_seal»),
  ("chacha20_poly1305_open", «chacha20_poly1305_open»),
  ("gcm_init_neon", «gcm_init_neon»),
  ("gcm_gmult_neon", «gcm_gmult_neon»),
  ("gcm_ghash_neon", «gcm_ghash_neon»),
  ("gcm_init_v8", «gcm_init_v8»),
  ("gcm_gmult_v8", «gcm_gmult_v8»),
  ("gcm_ghash_v8", «gcm_ghash_v8»),
  ("KeccakF1600_hw", «KeccakF1600_hw»),
  ("md5_block_asm_data_order", «md5_block_asm_data_order»),
  ("mldsa_ntt_aarch64_asm", «mldsa_ntt_aarch64_asm»),
  ("mldsa_intt_aarch64_asm", «mldsa_intt_aarch64_asm»),
  ("mldsa_rej_uniform_aarch64_asm", «mldsa_rej_uniform_aarch64_asm»),
  ("mldsa_rej_uniform_eta2_aarch64_asm", «mldsa_rej_uniform_eta2_aarch64_asm»),
  ("mldsa_rej_uniform_eta4_aarch64_asm", «mldsa_rej_uniform_eta4_aarch64_asm»),
  ("mldsa_poly_decompose_32_aarch64_asm", «mldsa_poly_decompose_32_aarch64_asm»),
  ("mldsa_poly_decompose_88_aarch64_asm", «mldsa_poly_decompose_88_aarch64_asm»),
  ("mldsa_poly_caddq_aarch64_asm", «mldsa_poly_caddq_aarch64_asm»),
  ("mldsa_poly_use_hint_32_aarch64_asm", «mldsa_poly_use_hint_32_aarch64_asm»),
  ("mldsa_poly_use_hint_88_aarch64_asm", «mldsa_poly_use_hint_88_aarch64_asm»),
  ("mldsa_poly_chknorm_aarch64_asm", «mldsa_poly_chknorm_aarch64_asm»),
  ("mldsa_polyz_unpack_17_aarch64_asm", «mldsa_polyz_unpack_17_aarch64_asm»),
  ("mldsa_polyz_unpack_19_aarch64_asm", «mldsa_polyz_unpack_19_aarch64_asm»),
  ("mldsa_poly_pointwise_montgomery_aarch64_asm", «mldsa_poly_pointwise_montgomery_aarch64_asm»),
  ("mldsa_polyvecl_pointwise_acc_montgomery_l4_aarch64_asm", «mldsa_polyvecl_pointwise_acc_montgomery_l4_aarch64_asm»),
  ("mldsa_polyvecl_pointwise_acc_montgomery_l5_aarch64_asm", «mldsa_polyvecl_pointwise_acc_montgomery_l5_aarch64_asm»),
  ("mldsa_polyvecl_pointwise_acc_montgomery_l7_aarch64_asm", «mldsa_polyvecl_pointwise_acc_montgomery_l7_aarch64_asm»),
  ("mlkem_ntt_asm", «mlkem_ntt_asm»),
  ("mlkem_intt_asm", «mlkem_intt_asm»),
  ("mlkem_poly_mulcache_compute_asm", «mlkem_poly_mulcache_compute_asm»),
  ("mlkem_poly_reduce_asm", «mlkem_poly_reduce_asm»),
  ("mlkem_poly_tobytes_asm", «mlkem_poly_tobytes_asm»),
  ("mlkem_poly_tomont_asm", «mlkem_poly_tomont_asm»),
  ("mlkem_polyvec_basemul_acc_montgomery_cached_asm_k2", «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k2»),
  ("mlkem_polyvec_basemul_acc_montgomery_cached_asm_k3", «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k3»),
  ("mlkem_polyvec_basemul_acc_montgomery_cached_asm_k4", «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k4»),
  ("mlkem_rej_uniform_asm", «mlkem_rej_uniform_asm»),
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
  ("ecp_nistz256_point_add_affine", «ecp_nistz256_point_add_affine»),
  ("ecp_nistz256_select_w5", «ecp_nistz256_select_w5»),
  ("ecp_nistz256_select_w7", «ecp_nistz256_select_w7»),
  ("beeu_mod_inverse_vartime", «beeu_mod_inverse_vartime»),
  ("CRYPTO_rndr_multiple8", «CRYPTO_rndr_multiple8»),
  ("sha1_block_data_order_hw", «sha1_block_data_order_hw»),
  ("sha1_block_data_order_nohw", «sha1_block_data_order_nohw»),
  ("sha256_block_data_order_hw", «sha256_block_data_order_hw»),
  ("sha256_block_data_order_nohw", «sha256_block_data_order_nohw»),
  ("sha512_block_data_order_hw", «sha512_block_data_order_hw»),
  ("sha512_block_data_order_nohw", «sha512_block_data_order_nohw»)]

def largestReserve : Nat := 2 ^ 20

def leastPassing (passes : Nat → Bool) (low high : Nat) : Nat :=
  if h : low + 1 < high then
    let mid := (low + high) / 2
    if passes (16 * mid) then leastPassing passes low mid else leastPassing passes mid high
  else 16 * high
termination_by high - low

def brief (s : String) : String := (((s.splitOn "\n").head!).take 160).toString

def detail (dir symbol : String) : IO Unit := do
  let files ← System.FilePath.readDir dir
  for f in files do
    if f.path.extension = some "S" then
      if let .ok p := Parse.parse (← IO.FS.readFile f.path) then
        if let some entry := p.entry symbol then
          let c := ((all.find? (·.1 == symbol)).get!).2.head!
          let setup : Setup := ⟨c, largestReserve, p.data.size, p.data.toList, p.dataAlign⟩
          let cuts := searchDense setup p.program entry 32
          let fuel := walkFuel p.program
          IO.println s!"entry {entry}, cuts {cuts.map (·.1)}"
          for (pc, inv) in cuts do
            IO.println s!"cut {pc}: pivots {inv.pivots} slots {reprStr inv.slots} lows {reprStr inv.lows} cells {reprStr inv.cells} regs {reprStr inv.regs} cmp {reprStr inv.cmp} facts {reprStr inv.facts}"
          IO.println s!"from entry: {why setup p.program cuts fuel false (initial setup) entry []}"
          for (pc, inv) in cuts do
            IO.println s!"from cut {pc}: {why setup p.program cuts fuel true inv.toState pc []}"

def main (args : List String) : IO Unit := do
  let (dir, only) ← match args with
    | [dir, "--only", names] => pure (dir, some (names.splitOn ","))
    | [dir, symbol] => do detail dir symbol; return
    | [dir] => pure (dir, none)
    | _ => do IO.println "usage: clams-sweep ASM_DIR [SYMBOL | --only A,B,...]"; return
  let files ← System.FilePath.readDir dir
  let mut parsed : List (String × Parse.Parsed) := []
  for f in files do
    if f.path.extension = some "S" then
      if let .ok p := Parse.parse (← IO.FS.readFile f.path) then
        parsed := parsed ++ [(f.fileName, p)]
  for (symbol, contracts) in all.filter (fun (n, _) => only.all (·.contains n)) do
    let some (file, p) := parsed.find? (fun (_, p) => (p.entry symbol).isSome)
      | IO.println s!"{symbol}\tNOSYMBOL"
    let entry := (p.entry symbol).get!
    let c := contracts.head!
    let t0 ← IO.monoMsNow
    let attempt (image : List UInt8) : Setup × List (Nat × Inv) × Option Nat :=
      let widest : Setup := ⟨c, largestReserve, p.data.size, image, p.dataAlign⟩
      let cuts := searchDense widest p.program entry 32
      let passes (reserve : Nat) : Bool :=
        check { widest with reserve } p.program entry cuts
      (widest, cuts, if passes 1024 then ((List.range 65).map (16 * ·)).findSome? fun reserve =>
        if passes reserve then some reserve else none
      else if passes largestReserve then some (leastPassing passes 64 (largestReserve / 16))
      else none)
    let plain := attempt []
    let (setup, cuts, found) := match plain.2.2 with
      | some r => (plain.1, plain.2.1, some (r, ""))
      | none =>
        if p.data.isEmpty then (plain.1, plain.2.1, none)
        else
          let withData := attempt p.data.toList
          (withData.1, withData.2.1, withData.2.2.map (·, " with data contents"))
    let t1 ← IO.monoMsNow
    (← IO.getStdout).flush
    match found with
    | some (r, how) => IO.println s!"{symbol}\t{file}\tverified reserve {r}{how}\t{t1 - t0} ms"
    | none =>
      let fuel := walkFuel p.program
      let reason := match why setup p.program cuts fuel false (initial setup) entry [] with
        | some r => brief r
        | none => match cuts.findSome? (fun (q : Nat × Inv) => let pc := q.1; let inv := q.2; why setup p.program cuts fuel true inv.toState pc []) with
          | some r => brief r
          | none => "?"
      IO.println s!"{symbol}\t{file}\tFAIL\t{reason}\t{t1 - t0} ms"
