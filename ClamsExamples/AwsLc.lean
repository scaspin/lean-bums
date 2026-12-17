import ClamsSpec

open Clams Clams.Lowering

namespace ClamsContracts.«crypto-playground»

def «aes_hw_set_encrypt_key» : List Contract := [
  Contract.lower .aarch64 "aes_hw_set_encrypt_key" do
    requireOfReturnValue ⟨"a bool, 0 or 1 across the 32 bits of w0 that the caller reads", (.unsigned 32), [((.imm 0), (.imm 1))]⟩
    addAbstractFrom 0 "user_key_as_ptr"
    addInvariant ⟨.ne, (.sym "user_key_as_ptr"), (.imm 0)⟩
    addRegion .read "user_key_as_ptr" (.bin .mul (.sym "user_key_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "bits"), (.imm 0)⟩
    addAbstractFrom 1 "bits"
    addAbstractFrom 2 "key_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "key_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "key_as_mut_ptr" (.imm 244)
    addInvariant ⟨.ge, (.sym "bits"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "user_key_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "bits"), (.imm 128)⟩
    addInvariant ⟨.le, (.sym "bits"), (.imm 256)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "bits") (.imm 64)), (.imm 0)⟩
    addInvariant ⟨.ge, (.bin .mul (.sym "user_key_len") (.imm 8)), (.sym "bits")⟩
]

def «aes_hw_set_decrypt_key» : List Contract := [
  Contract.lower .aarch64 "aes_hw_set_decrypt_key" do
    requireOfReturnValue ⟨"a bool, 0 or 1 across the 32 bits of w0 that the caller reads", (.unsigned 32), [((.imm 0), (.imm 1))]⟩
    addAbstractFrom 0 "user_key_as_ptr"
    addInvariant ⟨.ne, (.sym "user_key_as_ptr"), (.imm 0)⟩
    addRegion .read "user_key_as_ptr" (.bin .mul (.sym "user_key_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "bits"), (.imm 0)⟩
    addAbstractFrom 1 "bits"
    addAbstractFrom 2 "key_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "key_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "key_as_mut_ptr" (.imm 244)
    addInvariant ⟨.ge, (.sym "bits"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "user_key_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "bits"), (.imm 128)⟩
    addInvariant ⟨.le, (.sym "bits"), (.imm 256)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "bits") (.imm 64)), (.imm 0)⟩
    addInvariant ⟨.ge, (.bin .mul (.sym "user_key_len") (.imm 8)), (.sym "bits")⟩
]

def «aes_hw_encrypt» : List Contract := [
  Contract.lower .aarch64 "aes_hw_encrypt" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.imm 16)
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.imm 16)
    addAbstractFrom 2 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 0)⟩
]

def «aes_hw_decrypt» : List Contract := [
  Contract.lower .aarch64 "aes_hw_decrypt" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.imm 16)
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.imm 16)
    addAbstractFrom 2 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 0)⟩
]

def «aes_hw_cbc_encrypt» : List Contract := [
  Contract.lower .aarch64 "aes_hw_cbc_encrypt" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 0)⟩
    addAbstractFrom 2 "input_len"
    addAbstractFrom 3 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "enc"
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
]

def «aes_hw_ctr32_encrypt_blocks» : List Contract := [
  Contract.lower .aarch64 "aes_hw_ctr32_encrypt_blocks" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 16))
    addAbstractFrom 3 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
]

def «aes_gcm_enc_kernel» : List Contract := [
  Contract.lower .aarch64 "aes_gcm_enc_kernel" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 1 (.bin .mul (.sym "input_len") (.imm 8))
    addAbstractFrom 2 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 3 "xi_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "xi_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "xi_as_mut_ptr" (.imm 16)
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 6 "htable_as_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_ptr"), (.imm 0)⟩
    addRegion .read "htable_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 0)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 64)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
    addInvariant ⟨.lt, (.sym "input_len"), (.imm 2305843009213693952)⟩
]

def «aes_gcm_dec_kernel» : List Contract := [
  Contract.lower .aarch64 "aes_gcm_dec_kernel" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 1 (.bin .mul (.sym "input_len") (.imm 8))
    addAbstractFrom 2 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 3 "xi_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "xi_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "xi_as_mut_ptr" (.imm 16)
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 6 "htable_as_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_ptr"), (.imm 0)⟩
    addRegion .read "htable_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 0)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 64)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
    addInvariant ⟨.lt, (.sym "input_len"), (.imm 2305843009213693952)⟩
]

def «aesv8_gcm_8x_enc_128» : List Contract := [
  Contract.lower .aarch64 "aesv8_gcm_8x_enc_128" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 1 (.bin .mul (.sym "input_len") (.imm 8))
    addAbstractFrom 2 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 3 "xi_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "xi_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "xi_as_mut_ptr" (.imm 16)
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 6 "htable_as_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_ptr"), (.imm 0)⟩
    addRegion .read "htable_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "keys_field1"), (.imm 10)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 128)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
    addInvariant ⟨.lt, (.sym "input_len"), (.imm 2305843009213693952)⟩
]

def «aesv8_gcm_8x_dec_128» : List Contract := [
  Contract.lower .aarch64 "aesv8_gcm_8x_dec_128" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 1 (.bin .mul (.sym "input_len") (.imm 8))
    addAbstractFrom 2 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 3 "xi_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "xi_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "xi_as_mut_ptr" (.imm 16)
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 6 "htable_as_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_ptr"), (.imm 0)⟩
    addRegion .read "htable_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "keys_field1"), (.imm 10)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 128)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
    addInvariant ⟨.lt, (.sym "input_len"), (.imm 2305843009213693952)⟩
]

def «aesv8_gcm_8x_enc_192» : List Contract := [
  Contract.lower .aarch64 "aesv8_gcm_8x_enc_192" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 1 (.bin .mul (.sym "input_len") (.imm 8))
    addAbstractFrom 2 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 3 "xi_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "xi_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "xi_as_mut_ptr" (.imm 16)
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 6 "htable_as_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_ptr"), (.imm 0)⟩
    addRegion .read "htable_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "keys_field1"), (.imm 12)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 128)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
    addInvariant ⟨.lt, (.sym "input_len"), (.imm 2305843009213693952)⟩
]

def «aesv8_gcm_8x_dec_192» : List Contract := [
  Contract.lower .aarch64 "aesv8_gcm_8x_dec_192" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 1 (.bin .mul (.sym "input_len") (.imm 8))
    addAbstractFrom 2 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 3 "xi_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "xi_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "xi_as_mut_ptr" (.imm 16)
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 6 "htable_as_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_ptr"), (.imm 0)⟩
    addRegion .read "htable_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "keys_field1"), (.imm 12)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 128)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
    addInvariant ⟨.lt, (.sym "input_len"), (.imm 2305843009213693952)⟩
]

def «aesv8_gcm_8x_enc_256» : List Contract := [
  Contract.lower .aarch64 "aesv8_gcm_8x_enc_256" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 1 (.bin .mul (.sym "input_len") (.imm 8))
    addAbstractFrom 2 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 3 "xi_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "xi_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "xi_as_mut_ptr" (.imm 16)
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 6 "htable_as_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_ptr"), (.imm 0)⟩
    addRegion .read "htable_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "keys_field1"), (.imm 14)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 128)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
    addInvariant ⟨.lt, (.sym "input_len"), (.imm 2305843009213693952)⟩
]

def «aesv8_gcm_8x_dec_256» : List Contract := [
  Contract.lower .aarch64 "aesv8_gcm_8x_dec_256" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 1 (.bin .mul (.sym "input_len") (.imm 8))
    addAbstractFrom 2 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 3 "xi_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "xi_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "xi_as_mut_ptr" (.imm 16)
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 6 "htable_as_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_ptr"), (.imm 0)⟩
    addRegion .read "htable_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "keys_field1"), (.imm 14)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 128)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
    addInvariant ⟨.lt, (.sym "input_len"), (.imm 2305843009213693952)⟩
]

def «vpaes_set_encrypt_key» : List Contract := [
  Contract.lower .aarch64 "vpaes_set_encrypt_key" do
    requireOfReturnValue ⟨"a bool, 0 or 1 across the 32 bits of w0 that the caller reads", (.unsigned 32), [((.imm 0), (.imm 1))]⟩
    addAbstractFrom 0 "user_key_as_ptr"
    addInvariant ⟨.ne, (.sym "user_key_as_ptr"), (.imm 0)⟩
    addRegion .read "user_key_as_ptr" (.bin .mul (.sym "user_key_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "bits"), (.imm 0)⟩
    addAbstractFrom 1 "bits"
    addAbstractFrom 2 "key_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "key_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "key_as_mut_ptr" (.imm 244)
    addInvariant ⟨.ge, (.sym "bits"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "user_key_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "bits"), (.imm 128)⟩
    addInvariant ⟨.le, (.sym "bits"), (.imm 256)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "bits") (.imm 64)), (.imm 0)⟩
    addInvariant ⟨.ge, (.bin .mul (.sym "user_key_len") (.imm 8)), (.sym "bits")⟩
]

def «vpaes_set_decrypt_key» : List Contract := [
  Contract.lower .aarch64 "vpaes_set_decrypt_key" do
    requireOfReturnValue ⟨"a bool, 0 or 1 across the 32 bits of w0 that the caller reads", (.unsigned 32), [((.imm 0), (.imm 1))]⟩
    addAbstractFrom 0 "user_key_as_ptr"
    addInvariant ⟨.ne, (.sym "user_key_as_ptr"), (.imm 0)⟩
    addRegion .read "user_key_as_ptr" (.bin .mul (.sym "user_key_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "bits"), (.imm 0)⟩
    addAbstractFrom 1 "bits"
    addAbstractFrom 2 "key_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "key_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "key_as_mut_ptr" (.imm 244)
    addInvariant ⟨.ge, (.sym "bits"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "user_key_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "bits"), (.imm 128)⟩
    addInvariant ⟨.le, (.sym "bits"), (.imm 256)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "bits") (.imm 64)), (.imm 0)⟩
    addInvariant ⟨.ge, (.bin .mul (.sym "user_key_len") (.imm 8)), (.sym "bits")⟩
]

def «vpaes_cbc_encrypt» : List Contract := [
  Contract.lower .aarch64 "vpaes_cbc_encrypt" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 0)⟩
    addAbstractFrom 2 "input_len"
    addAbstractFrom 3 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addAbstractFrom 5 "enc"
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 9)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 13)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 1)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
]

def «vpaes_ctr32_encrypt_blocks» : List Contract := [
  Contract.lower .aarch64 "vpaes_ctr32_encrypt_blocks" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 16))
    addAbstractFrom 3 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addAbstractFrom 4 "ivec_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "ivec_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "ivec_as_mut_ptr" (.imm 16)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 9)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 13)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 1)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 16)), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
]

def «vpaes_decrypt» : List Contract := [
  Contract.lower .aarch64 "vpaes_decrypt" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.imm 16)
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.imm 16)
    addAbstractFrom 2 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 9)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 13)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 1)⟩
]

def «vpaes_encrypt» : List Contract := [
  Contract.lower .aarch64 "vpaes_encrypt" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addAbstractFrom 2 "keys_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "keys_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "keys_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "keys_as_mut_ptr" 240 (.sym "keys_field1") 4
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "keys_field1"), (.imm 4294967296)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "keys_field1"), (.imm 9)⟩
    addInvariant ⟨.le, (.sym "keys_field1"), (.imm 13)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "keys_field1") (.imm 2)), (.imm 1)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
]

def «bn_add_words» : List Contract := [
  Contract.lower .aarch64 "bn_add_words" do
    requireOfReturnValue ⟨"a bool, 0 or 1 across the 32 bits of w0 that the caller reads", (.unsigned 32), [((.imm 0), (.imm 1))]⟩
    addAbstractFrom 0 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 8))
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.bin .mul (.sym "a_len") (.imm 8))
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.bin .mul (.sym "b_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "output_len"), (.imm 0)⟩
    addAbstractFrom 3 "output_len"
    addInvariant ⟨.le, (.bin .mul (.sym "a_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "b_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "output_len"), (.sym "a_len")⟩
    addInvariant ⟨.eq, (.sym "output_len"), (.sym "b_len")⟩
]

def «bn_sub_words» : List Contract := [
  Contract.lower .aarch64 "bn_sub_words" do
    requireOfReturnValue ⟨"a bool, 0 or 1 across the 32 bits of w0 that the caller reads", (.unsigned 32), [((.imm 0), (.imm 1))]⟩
    addAbstractFrom 0 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 8))
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.bin .mul (.sym "a_len") (.imm 8))
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.bin .mul (.sym "b_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "output_len"), (.imm 0)⟩
    addAbstractFrom 3 "output_len"
    addInvariant ⟨.le, (.bin .mul (.sym "a_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "b_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "output_len"), (.sym "a_len")⟩
    addInvariant ⟨.eq, (.sym "output_len"), (.sym "b_len")⟩
]

def «bn_mul_mont» : List Contract := [
  Contract.lower .aarch64 "bn_mul_mont" do
    requireOfReturnValue ⟨"a bool, 0 or 1 across the 32 bits of w0 that the caller reads", (.unsigned 32), [((.imm 0), (.imm 1))]⟩
    addAbstractFrom 0 "rp_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "rp_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "rp_as_mut_ptr" (.bin .mul (.sym "rp_len") (.imm 8))
    addAbstractFrom 1 "ap_as_ptr"
    addInvariant ⟨.ne, (.sym "ap_as_ptr"), (.imm 0)⟩
    addRegion .read "ap_as_ptr" (.bin .mul (.sym "ap_len") (.imm 8))
    addAbstractFrom 2 "bp_as_ptr"
    addInvariant ⟨.ne, (.sym "bp_as_ptr"), (.imm 0)⟩
    addRegion .read "bp_as_ptr" (.bin .mul (.sym "bp_len") (.imm 8))
    addAbstractFrom 3 "np_as_ptr"
    addInvariant ⟨.ne, (.sym "np_as_ptr"), (.imm 0)⟩
    addRegion .read "np_as_ptr" (.bin .mul (.sym "np_len") (.imm 8))
    addAbstractFrom 4 "n0_as_ptr"
    addInvariant ⟨.ne, (.sym "n0_as_ptr"), (.imm 0)⟩
    addRegion .read "n0_as_ptr" (.imm 16)
    addInvariant ⟨.ge, (.sym "rp_len"), (.imm 0)⟩
    addAbstractFrom 5 "rp_len"
    addInvariant ⟨.le, (.bin .mul (.sym "ap_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "bp_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "np_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "rp_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "rp_len"), (.sym "ap_len")⟩
    addInvariant ⟨.eq, (.sym "rp_len"), (.sym "bp_len")⟩
    addInvariant ⟨.eq, (.sym "rp_len"), (.sym "np_len")⟩
    addInvariant ⟨.ge, (.sym "rp_len"), (.imm 2)⟩
    addInvariant ⟨.le, (.sym "rp_len"), (.imm 1024)⟩
]

def «ChaCha20_ctr32_neon» : List Contract := [
  Contract.lower .aarch64 "ChaCha20_ctr32_neon" do
    addAbstractFrom 0 "out_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "out_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "out_as_mut_ptr" (.bin .mul (.sym "out_len") (.imm 1))
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 0)⟩
    addAbstractFrom 2 "input_len"
    addAbstractFrom 3 "key_as_ptr"
    addInvariant ⟨.ne, (.sym "key_as_ptr"), (.imm 0)⟩
    addRegion .read "key_as_ptr" (.imm 32)
    addAbstractFrom 4 "counter_as_ptr"
    addInvariant ⟨.ne, (.sym "counter_as_ptr"), (.imm 0)⟩
    addRegion .read "counter_as_ptr" (.imm 16)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "out_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "out_len")⟩
]

def «ChaCha20_ctr32_nohw» : List Contract := [
  Contract.lower .aarch64 "ChaCha20_ctr32_nohw" do
    addAbstractFrom 0 "out_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "out_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "out_as_mut_ptr" (.bin .mul (.sym "out_len") (.imm 1))
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 0)⟩
    addAbstractFrom 2 "input_len"
    addAbstractFrom 3 "key_as_ptr"
    addInvariant ⟨.ne, (.sym "key_as_ptr"), (.imm 0)⟩
    addRegion .read "key_as_ptr" (.imm 32)
    addAbstractFrom 4 "counter_as_ptr"
    addInvariant ⟨.ne, (.sym "counter_as_ptr"), (.imm 0)⟩
    addRegion .read "counter_as_ptr" (.imm 16)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "out_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.gt, (.sym "input_len"), (.imm 0)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "out_len")⟩
]

def «chacha20_poly1305_seal» : List Contract := [
  Contract.lower .aarch64 "chacha20_poly1305_seal" do
    addAbstractFrom 0 "out_ciphertext_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "out_ciphertext_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "out_ciphertext_as_mut_ptr" (.bin .mul (.sym "out_ciphertext_len") (.imm 1))
    addAbstractFrom 1 "plaintext_as_ptr"
    addInvariant ⟨.ne, (.sym "plaintext_as_ptr"), (.imm 0)⟩
    addRegion .read "plaintext_as_ptr" (.bin .mul (.sym "plaintext_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "plaintext_len"), (.imm 0)⟩
    addAbstractFrom 2 "plaintext_len"
    addAbstractFrom 3 "ad_as_ptr"
    addInvariant ⟨.ne, (.sym "ad_as_ptr"), (.imm 0)⟩
    addRegion .read "ad_as_ptr" (.bin .mul (.sym "ad_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "ad_len"), (.imm 0)⟩
    addAbstractFrom 4 "ad_len"
    addAbstractFrom 5 "data_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "data_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "data_as_mut_ptr" (.imm 64)
    addAbstractToMemorySized "data_as_mut_ptr" 32 (.sym "data_field1") 4
    addInvariant ⟨.ge, (.sym "data_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "data_field1"), (.imm 4294967296)⟩
    addAbstractToMemorySized "data_as_mut_ptr" 48 (.sym "data_field3") 8
    addRegion .read "data_field3" (.bin .mul (.sym "data_field4") (.imm 1))
    addAbstractToMemorySized "data_as_mut_ptr" 56 (.sym "data_field4") 8
    addInvariant ⟨.ge, (.sym "data_field4"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "ad_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "out_ciphertext_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "plaintext_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "plaintext_len"), (.sym "out_ciphertext_len")⟩
]

def «chacha20_poly1305_open» : List Contract := [
  Contract.lower .aarch64 "chacha20_poly1305_open" do
    addAbstractFrom 0 "out_plaintext_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "out_plaintext_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "out_plaintext_as_mut_ptr" (.bin .mul (.sym "out_plaintext_len") (.imm 1))
    addAbstractFrom 1 "ciphertext_as_ptr"
    addInvariant ⟨.ne, (.sym "ciphertext_as_ptr"), (.imm 0)⟩
    addRegion .read "ciphertext_as_ptr" (.bin .mul (.sym "ciphertext_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "out_plaintext_len"), (.imm 0)⟩
    addAbstractFrom 2 "out_plaintext_len"
    addAbstractFrom 3 "ad_as_ptr"
    addInvariant ⟨.ne, (.sym "ad_as_ptr"), (.imm 0)⟩
    addRegion .read "ad_as_ptr" (.bin .mul (.sym "ad_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "ad_len"), (.imm 0)⟩
    addAbstractFrom 4 "ad_len"
    addAbstractFrom 5 "data_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "data_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "data_as_mut_ptr" (.imm 48)
    addInvariant ⟨.le, (.bin .mul (.sym "ad_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "ciphertext_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "out_plaintext_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "out_plaintext_len"), (.sym "ciphertext_len")⟩
]

def «gcm_init_neon» : List Contract := [
  Contract.lower .aarch64 "gcm_init_neon" do
    addAbstractFrom 0 "htable_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "htable_as_mut_ptr" (.imm 256)
    addAbstractFrom 1 "h_as_ptr"
    addInvariant ⟨.ne, (.sym "h_as_ptr"), (.imm 0)⟩
    addRegion .read "h_as_ptr" (.imm 16)
]

def «gcm_gmult_neon» : List Contract := [
  Contract.lower .aarch64 "gcm_gmult_neon" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 16)
    addAbstractFrom 1 "h_as_ptr"
    addInvariant ⟨.ne, (.sym "h_as_ptr"), (.imm 0)⟩
    addRegion .read "h_as_ptr" (.imm 256)
]

def «gcm_ghash_neon» : List Contract := [
  Contract.lower .aarch64 "gcm_ghash_neon" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 16)
    addAbstractFrom 1 "h_as_ptr"
    addInvariant ⟨.ne, (.sym "h_as_ptr"), (.imm 0)⟩
    addRegion .read "h_as_ptr" (.imm 256)
    addAbstractFrom 2 "buf_as_ptr"
    addInvariant ⟨.ne, (.sym "buf_as_ptr"), (.imm 0)⟩
    addRegion .read "buf_as_ptr" (.bin .mul (.sym "buf_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 0)⟩
    addAbstractFrom 3 "buf_len"
    addInvariant ⟨.le, (.bin .mul (.sym "buf_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "buf_len") (.imm 16)), (.imm 0)⟩
]

def «gcm_init_v8» : List Contract := [
  Contract.lower .aarch64 "gcm_init_v8" do
    addAbstractFrom 0 "htable_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "htable_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "htable_as_mut_ptr" (.imm 256)
    addAbstractFrom 1 "h_as_ptr"
    addInvariant ⟨.ne, (.sym "h_as_ptr"), (.imm 0)⟩
    addRegion .read "h_as_ptr" (.imm 16)
]

def «gcm_gmult_v8» : List Contract := [
  Contract.lower .aarch64 "gcm_gmult_v8" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 16)
    addAbstractFrom 1 "h_as_ptr"
    addInvariant ⟨.ne, (.sym "h_as_ptr"), (.imm 0)⟩
    addRegion .read "h_as_ptr" (.imm 256)
]

def «gcm_ghash_v8» : List Contract := [
  Contract.lower .aarch64 "gcm_ghash_v8" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 16)
    addAbstractFrom 1 "h_as_ptr"
    addInvariant ⟨.ne, (.sym "h_as_ptr"), (.imm 0)⟩
    addRegion .read "h_as_ptr" (.imm 256)
    addAbstractFrom 2 "buf_as_ptr"
    addInvariant ⟨.ne, (.sym "buf_as_ptr"), (.imm 0)⟩
    addRegion .read "buf_as_ptr" (.bin .mul (.sym "buf_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 0)⟩
    addAbstractFrom 3 "buf_len"
    addInvariant ⟨.le, (.bin .mul (.sym "buf_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "buf_len") (.imm 16)), (.imm 0)⟩
]

def «KeccakF1600_hw» : List Contract := [
  Contract.lower .aarch64 "KeccakF1600_hw" do
    addAbstractFrom 0 "state_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "state_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "state_as_mut_ptr" (.imm 200)
]

def «md5_block_asm_data_order» : List Contract := [
  Contract.lower .aarch64 "md5_block_asm_data_order" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 64))
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 64)⟩
]

def «mldsa_ntt_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_ntt_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "zetas_l123456_as_ptr"
    addInvariant ⟨.ne, (.sym "zetas_l123456_as_ptr"), (.imm 0)⟩
    addRegion .read "zetas_l123456_as_ptr" (.imm 576)
    addAbstractFrom 2 "zetas_l78_as_ptr"
    addInvariant ⟨.ne, (.sym "zetas_l78_as_ptr"), (.imm 0)⟩
    addRegion .read "zetas_l78_as_ptr" (.imm 1536)
]

def «mldsa_intt_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_intt_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "zetas_l78_as_ptr"
    addInvariant ⟨.ne, (.sym "zetas_l78_as_ptr"), (.imm 0)⟩
    addRegion .read "zetas_l78_as_ptr" (.imm 1536)
    addAbstractFrom 2 "zetas_l123456_as_ptr"
    addInvariant ⟨.ne, (.sym "zetas_l123456_as_ptr"), (.imm 0)⟩
    addRegion .read "zetas_l123456_as_ptr" (.imm 640)
]

def «mldsa_rej_uniform_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_rej_uniform_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "buf_as_ptr"
    addInvariant ⟨.ne, (.sym "buf_as_ptr"), (.imm 0)⟩
    addRegion .read "buf_as_ptr" (.bin .mul (.sym "buf_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 0)⟩
    addAbstractFrom 2 "buf_len"
    addAbstractFrom 3 "table_as_ptr"
    addInvariant ⟨.ne, (.sym "table_as_ptr"), (.imm 0)⟩
    addRegion .read "table_as_ptr" (.imm 256)
    addInvariant ⟨.le, (.bin .mul (.sym "buf_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "buf_len") (.imm 24)), (.imm 0)⟩
    addInvariant ⟨.le, (.sym "buf_len"), (.imm 4294967295)⟩
]

def «mldsa_rej_uniform_eta2_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_rej_uniform_eta2_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "buf_as_ptr"
    addInvariant ⟨.ne, (.sym "buf_as_ptr"), (.imm 0)⟩
    addRegion .read "buf_as_ptr" (.bin .mul (.sym "buf_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 0)⟩
    addAbstractFrom 2 "buf_len"
    addAbstractFrom 3 "table_as_ptr"
    addInvariant ⟨.ne, (.sym "table_as_ptr"), (.imm 0)⟩
    addRegion .read "table_as_ptr" (.imm 4096)
    addInvariant ⟨.le, (.bin .mul (.sym "buf_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "buf_len") (.imm 8)), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 8)⟩
    addInvariant ⟨.le, (.sym "buf_len"), (.imm 4294967295)⟩
]

def «mldsa_rej_uniform_eta4_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_rej_uniform_eta4_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "buf_as_ptr"
    addInvariant ⟨.ne, (.sym "buf_as_ptr"), (.imm 0)⟩
    addRegion .read "buf_as_ptr" (.bin .mul (.sym "buf_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 0)⟩
    addAbstractFrom 2 "buf_len"
    addAbstractFrom 3 "table_as_ptr"
    addInvariant ⟨.ne, (.sym "table_as_ptr"), (.imm 0)⟩
    addRegion .read "table_as_ptr" (.imm 4096)
    addInvariant ⟨.le, (.bin .mul (.sym "buf_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "buf_len") (.imm 8)), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 8)⟩
    addInvariant ⟨.le, (.sym "buf_len"), (.imm 4294967295)⟩
]

def «mldsa_poly_decompose_32_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_poly_decompose_32_aarch64_asm" do
    addAbstractFrom 0 "a1_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a1_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a1_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "a0_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a0_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a0_as_mut_ptr" (.imm 1024)
]

def «mldsa_poly_decompose_88_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_poly_decompose_88_aarch64_asm" do
    addAbstractFrom 0 "a1_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a1_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a1_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "a0_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a0_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a0_as_mut_ptr" (.imm 1024)
]

def «mldsa_poly_caddq_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_poly_caddq_aarch64_asm" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 1024)
]

def «mldsa_poly_use_hint_32_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_poly_use_hint_32_aarch64_asm" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "h_as_ptr"
    addInvariant ⟨.ne, (.sym "h_as_ptr"), (.imm 0)⟩
    addRegion .read "h_as_ptr" (.imm 1024)
]

def «mldsa_poly_use_hint_88_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_poly_use_hint_88_aarch64_asm" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "h_as_ptr"
    addInvariant ⟨.ne, (.sym "h_as_ptr"), (.imm 0)⟩
    addRegion .read "h_as_ptr" (.imm 1024)
]

def «mldsa_poly_chknorm_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_poly_chknorm_aarch64_asm" do
    addAbstractFrom 0 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 1024)
    addInvariant ⟨.ge, (.sym "bound"), (.imm (-2147483648))⟩
    addInvariant ⟨.le, (.sym "bound"), (.imm 2147483647)⟩
    addAbstractExpressionFrom 1 (.bin .add (.sym "bound") (.bin .mul (.imm 4294967296) (.sym "bound_upper_bits")))
]

def «mldsa_polyz_unpack_17_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_polyz_unpack_17_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "buf_as_ptr"
    addInvariant ⟨.ne, (.sym "buf_as_ptr"), (.imm 0)⟩
    addRegion .read "buf_as_ptr" (.imm 576)
    addAbstractFrom 2 "indices_as_ptr"
    addInvariant ⟨.ne, (.sym "indices_as_ptr"), (.imm 0)⟩
    addRegion .read "indices_as_ptr" (.imm 64)
]

def «mldsa_polyz_unpack_19_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_polyz_unpack_19_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "buf_as_ptr"
    addInvariant ⟨.ne, (.sym "buf_as_ptr"), (.imm 0)⟩
    addRegion .read "buf_as_ptr" (.imm 640)
    addAbstractFrom 2 "indices_as_ptr"
    addInvariant ⟨.ne, (.sym "indices_as_ptr"), (.imm 0)⟩
    addRegion .read "indices_as_ptr" (.imm 64)
]

def «mldsa_poly_pointwise_montgomery_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_poly_pointwise_montgomery_aarch64_asm" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 1024)
]

def «mldsa_polyvecl_pointwise_acc_montgomery_l4_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_polyvecl_pointwise_acc_montgomery_l4_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 4096)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 4096)
]

def «mldsa_polyvecl_pointwise_acc_montgomery_l5_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_polyvecl_pointwise_acc_montgomery_l5_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 5120)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 5120)
]

def «mldsa_polyvecl_pointwise_acc_montgomery_l7_aarch64_asm» : List Contract := [
  Contract.lower .aarch64 "mldsa_polyvecl_pointwise_acc_montgomery_l7_aarch64_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 1024)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 7168)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 7168)
]

def «mlkem_ntt_asm» : List Contract := [
  Contract.lower .aarch64 "mlkem_ntt_asm" do
    addAbstractFrom 0 "p_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "p_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "p_as_mut_ptr" (.imm 512)
    addAbstractFrom 1 "twiddles12345_as_ptr"
    addInvariant ⟨.ne, (.sym "twiddles12345_as_ptr"), (.imm 0)⟩
    addRegion .read "twiddles12345_as_ptr" (.imm 160)
    addAbstractFrom 2 "twiddles56_as_ptr"
    addInvariant ⟨.ne, (.sym "twiddles56_as_ptr"), (.imm 0)⟩
    addRegion .read "twiddles56_as_ptr" (.imm 768)
]

def «mlkem_intt_asm» : List Contract := [
  Contract.lower .aarch64 "mlkem_intt_asm" do
    addAbstractFrom 0 "p_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "p_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "p_as_mut_ptr" (.imm 512)
    addAbstractFrom 1 "twiddles12345_as_ptr"
    addInvariant ⟨.ne, (.sym "twiddles12345_as_ptr"), (.imm 0)⟩
    addRegion .read "twiddles12345_as_ptr" (.imm 160)
    addAbstractFrom 2 "twiddles56_as_ptr"
    addInvariant ⟨.ne, (.sym "twiddles56_as_ptr"), (.imm 0)⟩
    addRegion .read "twiddles56_as_ptr" (.imm 768)
]

def «mlkem_poly_mulcache_compute_asm» : List Contract := [
  Contract.lower .aarch64 "mlkem_poly_mulcache_compute_asm" do
    addAbstractFrom 0 "cache_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "cache_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "cache_as_mut_ptr" (.imm 256)
    addAbstractFrom 1 "poly_as_ptr"
    addInvariant ⟨.ne, (.sym "poly_as_ptr"), (.imm 0)⟩
    addRegion .read "poly_as_ptr" (.imm 512)
    addAbstractFrom 2 "zetas_as_ptr"
    addInvariant ⟨.ne, (.sym "zetas_as_ptr"), (.imm 0)⟩
    addRegion .read "zetas_as_ptr" (.imm 256)
    addAbstractFrom 3 "zetas_twisted_as_ptr"
    addInvariant ⟨.ne, (.sym "zetas_twisted_as_ptr"), (.imm 0)⟩
    addRegion .read "zetas_twisted_as_ptr" (.imm 256)
]

def «mlkem_poly_reduce_asm» : List Contract := [
  Contract.lower .aarch64 "mlkem_poly_reduce_asm" do
    addAbstractFrom 0 "p_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "p_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "p_as_mut_ptr" (.imm 512)
]

def «mlkem_poly_tobytes_asm» : List Contract := [
  Contract.lower .aarch64 "mlkem_poly_tobytes_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 384)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 512)
]

def «mlkem_poly_tomont_asm» : List Contract := [
  Contract.lower .aarch64 "mlkem_poly_tomont_asm" do
    addAbstractFrom 0 "p_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "p_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "p_as_mut_ptr" (.imm 512)
]

def «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k2» : List Contract := [
  Contract.lower .aarch64 "mlkem_polyvec_basemul_acc_montgomery_cached_asm_k2" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 512)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 1024)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 1024)
    addAbstractFrom 3 "b_cache_as_ptr"
    addInvariant ⟨.ne, (.sym "b_cache_as_ptr"), (.imm 0)⟩
    addRegion .read "b_cache_as_ptr" (.imm 512)
]

def «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k3» : List Contract := [
  Contract.lower .aarch64 "mlkem_polyvec_basemul_acc_montgomery_cached_asm_k3" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 512)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 1536)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 1536)
    addAbstractFrom 3 "b_cache_as_ptr"
    addInvariant ⟨.ne, (.sym "b_cache_as_ptr"), (.imm 0)⟩
    addRegion .read "b_cache_as_ptr" (.imm 768)
]

def «mlkem_polyvec_basemul_acc_montgomery_cached_asm_k4» : List Contract := [
  Contract.lower .aarch64 "mlkem_polyvec_basemul_acc_montgomery_cached_asm_k4" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 512)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 2048)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 2048)
    addAbstractFrom 3 "b_cache_as_ptr"
    addInvariant ⟨.ne, (.sym "b_cache_as_ptr"), (.imm 0)⟩
    addRegion .read "b_cache_as_ptr" (.imm 1024)
]

def «mlkem_rej_uniform_asm» : List Contract := [
  Contract.lower .aarch64 "mlkem_rej_uniform_asm" do
    addAbstractFrom 0 "r_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "r_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "r_as_mut_ptr" (.imm 512)
    addAbstractFrom 1 "buf_as_ptr"
    addInvariant ⟨.ne, (.sym "buf_as_ptr"), (.imm 0)⟩
    addRegion .read "buf_as_ptr" (.bin .mul (.sym "buf_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "buf_len"), (.imm 0)⟩
    addAbstractFrom 2 "buf_len"
    addAbstractFrom 3 "table_as_ptr"
    addInvariant ⟨.ne, (.sym "table_as_ptr"), (.imm 0)⟩
    addRegion .read "table_as_ptr" (.imm 4096)
    addInvariant ⟨.le, (.bin .mul (.sym "buf_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "buf_len") (.imm 24)), (.imm 0)⟩
    addInvariant ⟨.le, (.sym "buf_len"), (.imm 4294967295)⟩
]

def «ecp_nistz256_mul_mont» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_mul_mont" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 32)
]

def «ecp_nistz256_sqr_mont» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_sqr_mont" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
]

def «ecp_nistz256_div_by_2» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_div_by_2" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
]

def «ecp_nistz256_mul_by_2» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_mul_by_2" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
]

def «ecp_nistz256_mul_by_3» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_mul_by_3" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
]

def «ecp_nistz256_sub» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_sub" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 32)
]

def «ecp_nistz256_neg» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_neg" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
]

def «ecp_nistz256_ord_mul_mont» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_ord_mul_mont" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 32)
]

def «ecp_nistz256_ord_sqr_mont» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_ord_sqr_mont" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
    addInvariant ⟨.ge, (.sym "rep"), (.imm 0)⟩
    addAbstractFrom 2 "rep"
    addInvariant ⟨.ge, (.sym "rep"), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "rep"), (.imm 1)⟩
    addInvariant ⟨.le, (.sym "rep"), (.imm 256)⟩
]

def «ecp_nistz256_point_double» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_point_double" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 96)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 96)
]

def «ecp_nistz256_point_add» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_point_add" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 96)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 96)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 96)
]

def «ecp_nistz256_point_add_affine» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_point_add_affine" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 96)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 96)
    addAbstractFrom 2 "b_as_ptr"
    addInvariant ⟨.ne, (.sym "b_as_ptr"), (.imm 0)⟩
    addRegion .read "b_as_ptr" (.imm 64)
]

def «ecp_nistz256_select_w5» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_select_w5" do
    addAbstractFrom 0 "val_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "val_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "val_as_mut_ptr" (.imm 96)
    addAbstractFrom 1 "in_t_as_ptr"
    addInvariant ⟨.ne, (.sym "in_t_as_ptr"), (.imm 0)⟩
    addRegion .read "in_t_as_ptr" (.imm 1536)
    addInvariant ⟨.ge, (.sym "index"), (.imm 0)⟩
    addAbstractFrom 2 "index"
    addInvariant ⟨.ge, (.sym "index"), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "index"), (.imm 0)⟩
    addInvariant ⟨.le, (.sym "index"), (.imm 16)⟩
]

def «ecp_nistz256_select_w7» : List Contract := [
  Contract.lower .aarch64 "ecp_nistz256_select_w7" do
    addAbstractFrom 0 "val_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "val_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "val_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "in_t_as_ptr"
    addInvariant ⟨.ne, (.sym "in_t_as_ptr"), (.imm 0)⟩
    addRegion .read "in_t_as_ptr" (.imm 4096)
    addInvariant ⟨.ge, (.sym "index"), (.imm 0)⟩
    addAbstractFrom 2 "index"
    addInvariant ⟨.ge, (.sym "index"), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "index"), (.imm 0)⟩
    addInvariant ⟨.le, (.sym "index"), (.imm 64)⟩
]

def «beeu_mod_inverse_vartime» : List Contract := [
  Contract.lower .aarch64 "beeu_mod_inverse_vartime" do
    requireOfReturnValue ⟨"a bool, 0 or 1 across the 32 bits of w0 that the caller reads", (.unsigned 32), [((.imm 0), (.imm 1))]⟩
    addAbstractFrom 0 "out_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "out_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "out_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "a_as_ptr"
    addInvariant ⟨.ne, (.sym "a_as_ptr"), (.imm 0)⟩
    addRegion .read "a_as_ptr" (.imm 32)
    addAbstractFrom 2 "n_as_ptr"
    addInvariant ⟨.ne, (.sym "n_as_ptr"), (.imm 0)⟩
    addRegion .read "n_as_ptr" (.imm 32)
]

def «CRYPTO_rndr_multiple8» : List Contract := [
  Contract.lower .aarch64 "CRYPTO_rndr_multiple8" do
    addAbstractFrom 0 "out_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "out_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "out_as_mut_ptr" (.bin .mul (.sym "out_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "out_len"), (.imm 0)⟩
    addAbstractFrom 1 "out_len"
    addInvariant ⟨.le, (.bin .mul (.sym "out_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "out_len"), (.imm 8)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "out_len") (.imm 8)), (.imm 0)⟩
]

def «sha1_block_data_order_hw» : List Contract := [
  Contract.lower .aarch64 "sha1_block_data_order_hw" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 20)
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 64))
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 64)⟩
]

def «sha1_block_data_order_nohw» : List Contract := [
  Contract.lower .aarch64 "sha1_block_data_order_nohw" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 20)
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 64))
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 64)⟩
]

def «sha256_block_data_order_hw» : List Contract := [
  Contract.lower .aarch64 "sha256_block_data_order_hw" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 64))
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 64)⟩
]

def «sha256_block_data_order_nohw» : List Contract := [
  Contract.lower .aarch64 "sha256_block_data_order_nohw" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 64))
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 64)⟩
]

def «sha512_block_data_order_hw» : List Contract := [
  Contract.lower .aarch64 "sha512_block_data_order_hw" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 128))
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 128)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 128)), (.imm 0)⟩
]

def «sha512_block_data_order_nohw» : List Contract := [
  Contract.lower .aarch64 "sha512_block_data_order_nohw" do
    addAbstractFrom 0 "context_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "context_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "context_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractExpressionFrom 2 (.bin .div (.sym "input_len") (.imm 128))
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 128)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "input_len") (.imm 128)), (.imm 0)⟩
]

end ClamsContracts.«crypto-playground»
