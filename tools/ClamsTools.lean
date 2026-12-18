import ClamsCert.Search
import ClamsArm.Parse
import ClamsExamples.Bignum
import ClamsExamples.AwsLc

open ClamsArm Clams

def bySymbol (contracts : List (List Contract)) : List (String × List Contract) :=
  contracts.filterMap fun cs => cs.head?.map (·.symbol, cs)

open ClamsContracts.«crypto-playground» in
def awsLcContracts : List (String × List Contract) := bySymbol [
  «aes_hw_set_encrypt_key», «aes_hw_set_decrypt_key», «aes_hw_encrypt», «aes_hw_decrypt»,
  «aes_hw_cbc_encrypt», «aes_hw_ctr32_encrypt_blocks», «aes_gcm_enc_kernel»,
  «aes_gcm_dec_kernel», «aesv8_gcm_8x_enc_128», «aesv8_gcm_8x_dec_128», «aesv8_gcm_8x_enc_192»,
  «aesv8_gcm_8x_dec_192», «aesv8_gcm_8x_enc_256», «aesv8_gcm_8x_dec_256»,
  «vpaes_set_encrypt_key», «vpaes_set_decrypt_key», «vpaes_cbc_encrypt»,
  «vpaes_ctr32_encrypt_blocks», «vpaes_decrypt», «vpaes_encrypt», «bn_add_words»,
  «bn_sub_words», «bn_mul_mont», «ChaCha20_ctr32_neon», «ChaCha20_ctr32_nohw»,
  «chacha20_poly1305_seal», «chacha20_poly1305_open», «gcm_init_neon», «gcm_gmult_neon»,
  «gcm_ghash_neon», «gcm_init_v8», «gcm_gmult_v8», «gcm_ghash_v8», «KeccakF1600_hw»,
  «md5_block_asm_data_order», «mldsa_ntt_aarch64_asm», «mldsa_intt_aarch64_asm»,
  «mldsa_rej_uniform_aarch64_asm», «mldsa_rej_uniform_eta2_aarch64_asm»,
  «mldsa_rej_uniform_eta4_aarch64_asm», «mldsa_poly_decompose_32_aarch64_asm»,
  «mldsa_poly_decompose_88_aarch64_asm», «mldsa_poly_caddq_aarch64_asm»,
  «mldsa_poly_use_hint_32_aarch64_asm», «mldsa_poly_use_hint_88_aarch64_asm»,
  «mldsa_poly_chknorm_aarch64_asm», «mldsa_polyz_unpack_17_aarch64_asm»,
  «mldsa_polyz_unpack_19_aarch64_asm», «mldsa_poly_pointwise_montgomery_aarch64_asm»,
  «mldsa_polyvecl_pointwise_acc_montgomery_l4_aarch64_asm»,
  «mldsa_polyvecl_pointwise_acc_montgomery_l5_aarch64_asm»,
  «mldsa_polyvecl_pointwise_acc_montgomery_l7_aarch64_asm», «mlkem_ntt_asm», «mlkem_intt_asm»,
  «mlkem_poly_mulcache_compute_asm», «mlkem_poly_reduce_asm», «mlkem_poly_tobytes_asm»,
  «mlkem_poly_tomont_asm», «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k2»,
  «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k3»,
  «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k4», «mlkem_rej_uniform_asm»,
  «ecp_nistz256_mul_mont», «ecp_nistz256_sqr_mont», «ecp_nistz256_div_by_2»,
  «ecp_nistz256_mul_by_2», «ecp_nistz256_mul_by_3», «ecp_nistz256_sub», «ecp_nistz256_neg»,
  «ecp_nistz256_ord_mul_mont», «ecp_nistz256_ord_sqr_mont», «ecp_nistz256_point_double»,
  «ecp_nistz256_point_add», «ecp_nistz256_point_add_affine», «ecp_nistz256_select_w5»,
  «ecp_nistz256_select_w7», «beeu_mod_inverse_vartime», «CRYPTO_rndr_multiple8»,
  «sha1_block_data_order_hw», «sha1_block_data_order_nohw», «sha256_block_data_order_hw»,
  «sha256_block_data_order_nohw», «sha512_block_data_order_hw», «sha512_block_data_order_nohw»]

open ClamsContracts.«bignum-playground».«src/p384.rs» in
def p384Contracts : List (String × List Contract) := bySymbol [
  «bignum_add_p384», «bignum_deamont_p384», «bignum_deamont_p384_alt», «bignum_littleendian_6»,
  «bignum_fromlebytes_6», «bignum_tolebytes_6», «bignum_montinv_p384», «bignum_montmul_p384»,
  «bignum_montmul_p384_alt», «bignum_montsqr_p384», «bignum_montsqr_p384_alt»,
  «bignum_neg_p384», «bignum_nonzero_6», «bignum_sub_p384», «bignum_tomont_p384»,
  «bignum_tomont_p384_alt», «p384_montjdouble», «p384_montjdouble_alt», «p384_montjscalarmul»,
  «p384_montjscalarmul_alt»]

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
