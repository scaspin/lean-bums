import ClamsSpec

open Clams Clams.Lowering

namespace ClamsContracts.«bignum-playground»

namespace «src/aes.rs»

def «aes_hw_xts_decrypt» : List Contract := [
  Contract.lower .aarch64 "aes_hw_xts_decrypt" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 0)⟩
    addAbstractFrom 2 "input_len"
    addAbstractFrom 3 "key1_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "key1_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "key1_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "key1_as_mut_ptr" 240 (.sym "key1_field1") 4
    addInvariant ⟨.ge, (.sym "key1_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "key1_field1"), (.imm 4294967296)⟩
    addAbstractFrom 4 "key2_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "key2_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "key2_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "key2_as_mut_ptr" 240 (.sym "key2_field1") 4
    addInvariant ⟨.ge, (.sym "key2_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "key2_field1"), (.imm 4294967296)⟩
    addAbstractFrom 5 "iv_as_ptr"
    addInvariant ⟨.ne, (.sym "iv_as_ptr"), (.imm 0)⟩
    addRegion .read "iv_as_ptr" (.imm 16)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "key1_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "key1_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "key1_field1") (.imm 2)), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "key2_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "key2_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "key2_field1") (.imm 2)), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
]

def «aes_hw_xts_encrypt» : List Contract := [
  Contract.lower .aarch64 "aes_hw_xts_encrypt" do
    addAbstractFrom 0 "input_as_ptr"
    addInvariant ⟨.ne, (.sym "input_as_ptr"), (.imm 0)⟩
    addRegion .read "input_as_ptr" (.bin .mul (.sym "input_len") (.imm 1))
    addAbstractFrom 1 "output_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "output_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "output_as_mut_ptr" (.bin .mul (.sym "output_len") (.imm 1))
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 0)⟩
    addAbstractFrom 2 "input_len"
    addAbstractFrom 3 "key1_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "key1_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "key1_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "key1_as_mut_ptr" 240 (.sym "key1_field1") 4
    addInvariant ⟨.ge, (.sym "key1_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "key1_field1"), (.imm 4294967296)⟩
    addAbstractFrom 4 "key2_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "key2_as_mut_ptr"), (.imm 0)⟩
    addRegion .read "key2_as_mut_ptr" (.imm 244)
    addAbstractToMemorySized "key2_as_mut_ptr" 240 (.sym "key2_field1") 4
    addInvariant ⟨.ge, (.sym "key2_field1"), (.imm 0)⟩
    addInvariant ⟨.lt, (.sym "key2_field1"), (.imm 4294967296)⟩
    addAbstractFrom 5 "iv_as_ptr"
    addInvariant ⟨.ne, (.sym "iv_as_ptr"), (.imm 0)⟩
    addRegion .read "iv_as_ptr" (.imm 16)
    addInvariant ⟨.le, (.bin .mul (.sym "input_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "output_len") (.imm 1)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "key1_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "key1_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "key1_field1") (.imm 2)), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "key2_field1"), (.imm 10)⟩
    addInvariant ⟨.le, (.sym "key2_field1"), (.imm 14)⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "key2_field1") (.imm 2)), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "input_len"), (.imm 16)⟩
    addInvariant ⟨.eq, (.sym "input_len"), (.sym "output_len")⟩
]

end «src/aes.rs»

namespace «src/curve25519.rs»

def «bignum_madd_n25519» : List Contract := [
  Contract.lower .aarch64 "bignum_madd_n25519" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 32)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 32)
    addAbstractFrom 3 "c_as_ptr"
    addInvariant ⟨.ne, (.sym "c_as_ptr"), (.imm 0)⟩
    addRegion .read "c_as_ptr" (.imm 32)
]

def «bignum_madd_n25519_alt» : List Contract := [
  Contract.lower .aarch64 "bignum_madd_n25519_alt" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 32)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 32)
    addAbstractFrom 3 "c_as_ptr"
    addInvariant ⟨.ne, (.sym "c_as_ptr"), (.imm 0)⟩
    addRegion .read "c_as_ptr" (.imm 32)
]

def «bignum_mod_n25519» : List Contract := [
  Contract.lower .aarch64 "bignum_mod_n25519" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 32)
    addInvariant ⟨.ge, (.sym "x_len"), (.imm 0)⟩
    addAbstractFrom 1 "x_len"
    addAbstractFrom 2 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.bin .mul (.sym "x_len") (.imm 8))
    addInvariant ⟨.le, (.bin .mul (.sym "x_len") (.imm 8)), (.imm 9223372036854775807)⟩
]

def «bignum_neg_p25519» : List Contract := [
  Contract.lower .aarch64 "bignum_neg_p25519" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 32)
]

def «curve25519_x25519_byte» : List Contract := [
  Contract.lower .aarch64 "curve25519_x25519_byte" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 32)
]

def «curve25519_x25519_byte_alt» : List Contract := [
  Contract.lower .aarch64 "curve25519_x25519_byte_alt" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 32)
]

def «curve25519_x25519base_byte» : List Contract := [
  Contract.lower .aarch64 "curve25519_x25519base_byte" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
]

def «curve25519_x25519base_byte_alt» : List Contract := [
  Contract.lower .aarch64 "curve25519_x25519base_byte_alt" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
]

def «edwards25519_decode» : List Contract := [
  Contract.lower .aarch64 "edwards25519_decode" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "c_as_ptr"
    addInvariant ⟨.ne, (.sym "c_as_ptr"), (.imm 0)⟩
    addRegion .read "c_as_ptr" (.imm 32)
]

def «edwards25519_decode_alt» : List Contract := [
  Contract.lower .aarch64 "edwards25519_decode_alt" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "c_as_ptr"
    addInvariant ⟨.ne, (.sym "c_as_ptr"), (.imm 0)⟩
    addRegion .read "c_as_ptr" (.imm 32)
]

def «edwards25519_encode» : List Contract := [
  Contract.lower .aarch64 "edwards25519_encode" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "p_as_ptr"
    addInvariant ⟨.ne, (.sym "p_as_ptr"), (.imm 0)⟩
    addRegion .read "p_as_ptr" (.imm 64)
]

def «edwards25519_scalarmulbase» : List Contract := [
  Contract.lower .aarch64 "edwards25519_scalarmulbase" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
]

def «edwards25519_scalarmulbase_alt» : List Contract := [
  Contract.lower .aarch64 "edwards25519_scalarmulbase_alt" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
]

def «edwards25519_scalarmuldouble» : List Contract := [
  Contract.lower .aarch64 "edwards25519_scalarmuldouble" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 64)
    addAbstractFrom 3 "bscalar_as_ptr"
    addInvariant ⟨.ne, (.sym "bscalar_as_ptr"), (.imm 0)⟩
    addRegion .read "bscalar_as_ptr" (.imm 32)
]

def «edwards25519_scalarmuldouble_alt» : List Contract := [
  Contract.lower .aarch64 "edwards25519_scalarmuldouble_alt" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 64)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 64)
    addAbstractFrom 3 "bscalar_as_ptr"
    addInvariant ⟨.ne, (.sym "bscalar_as_ptr"), (.imm 0)⟩
    addRegion .read "bscalar_as_ptr" (.imm 32)
]

end «src/curve25519.rs»

namespace «src/fastmul.rs»

def «bignum_emontredc_8n» : List Contract := [
  Contract.lower .aarch64 "bignum_emontredc_8n" do
    addInvariant ⟨.ge, (.sym "m_len"), (.imm 0)⟩
    addAbstractFrom 0 "m_len"
    addAbstractFrom 1 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.bin .mul (.sym "z_len") (.imm 8))
    addAbstractFrom 2 "m_as_ptr"
    addInvariant ⟨.ne, (.sym "m_as_ptr"), (.imm 0)⟩
    addRegion .read "m_as_ptr" (.bin .mul (.sym "m_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "w"), (.imm 0)⟩
    addAbstractFrom 3 "w"
    addInvariant ⟨.le, (.bin .mul (.sym "m_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "w"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "z_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "z_len"), (.bin .mul (.imm 2) (.sym "m_len"))⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "m_len") (.imm 8)), (.imm 0)⟩
]

def «bignum_kmul_16_32» : List Contract := [
  Contract.lower .aarch64 "bignum_kmul_16_32" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 256)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 128)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 128)
    addAbstractFrom 3 "t_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "t_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "t_as_mut_ptr" (.imm 256)
]

def «bignum_kmul_32_64» : List Contract := [
  Contract.lower .aarch64 "bignum_kmul_32_64" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 512)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 256)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 256)
    addAbstractFrom 3 "t_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "t_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "t_as_mut_ptr" (.imm 768)
]

def «bignum_ksqr_16_32» : List Contract := [
  Contract.lower .aarch64 "bignum_ksqr_16_32" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 256)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 128)
    addAbstractFrom 2 "t_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "t_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "t_as_mut_ptr" (.imm 192)
]

def «bignum_ksqr_32_64» : List Contract := [
  Contract.lower .aarch64 "bignum_ksqr_32_64" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 512)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 256)
    addAbstractFrom 2 "t_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "t_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "t_as_mut_ptr" (.imm 576)
]

end «src/fastmul.rs»

namespace «src/generic.rs»

def «bignum_copy_row_from_table» : List Contract := [
  Contract.lower .aarch64 "bignum_copy_row_from_table" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.bin .mul (.sym "z_len") (.imm 8))
    addAbstractFrom 1 "table_as_ptr"
    addInvariant ⟨.ne, (.sym "table_as_ptr"), (.imm 0)⟩
    addRegion .read "table_as_ptr" (.bin .mul (.sym "table_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "height"), (.imm 0)⟩
    addAbstractFrom 2 "height"
    addInvariant ⟨.ge, (.sym "z_len"), (.imm 0)⟩
    addAbstractFrom 3 "z_len"
    addInvariant ⟨.ge, (.sym "idx"), (.imm 0)⟩
    addAbstractFrom 4 "idx"
    addInvariant ⟨.ge, (.sym "height"), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "idx"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "table_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "z_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "table_len"), (.bin .mul (.sym "height") (.sym "z_len"))⟩
]

def «bignum_copy_row_from_table_16» : List Contract := [
  Contract.lower .aarch64 "bignum_copy_row_from_table_16" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 128)
    addAbstractFrom 1 "table_as_ptr"
    addInvariant ⟨.ne, (.sym "table_as_ptr"), (.imm 0)⟩
    addRegion .read "table_as_ptr" (.bin .mul (.sym "table_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "height"), (.imm 0)⟩
    addAbstractFrom 2 "height"
    addInvariant ⟨.ge, (.sym "idx"), (.imm 0)⟩
    addAbstractFrom 3 "idx"
    addInvariant ⟨.ge, (.sym "height"), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "idx"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "table_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "height"), (.imm 1)⟩
    addInvariant ⟨.eq, (.sym "table_len"), (.bin .mul (.sym "height") (.imm 16))⟩
]

def «bignum_copy_row_from_table_32» : List Contract := [
  Contract.lower .aarch64 "bignum_copy_row_from_table_32" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 256)
    addAbstractFrom 1 "table_as_ptr"
    addInvariant ⟨.ne, (.sym "table_as_ptr"), (.imm 0)⟩
    addRegion .read "table_as_ptr" (.bin .mul (.sym "table_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "height"), (.imm 0)⟩
    addAbstractFrom 2 "height"
    addInvariant ⟨.ge, (.sym "idx"), (.imm 0)⟩
    addAbstractFrom 3 "idx"
    addInvariant ⟨.ge, (.sym "height"), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "idx"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "table_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.ge, (.sym "height"), (.imm 1)⟩
    addInvariant ⟨.eq, (.sym "table_len"), (.bin .mul (.sym "height") (.imm 32))⟩
]

def «bignum_copy_row_from_table_8n» : List Contract := [
  Contract.lower .aarch64 "bignum_copy_row_from_table_8n" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.bin .mul (.sym "z_len") (.imm 8))
    addAbstractFrom 1 "table_as_ptr"
    addInvariant ⟨.ne, (.sym "table_as_ptr"), (.imm 0)⟩
    addRegion .read "table_as_ptr" (.bin .mul (.sym "table_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "height"), (.imm 0)⟩
    addAbstractFrom 2 "height"
    addInvariant ⟨.ge, (.sym "z_len"), (.imm 0)⟩
    addAbstractFrom 3 "z_len"
    addInvariant ⟨.ge, (.sym "idx"), (.imm 0)⟩
    addAbstractFrom 4 "idx"
    addInvariant ⟨.ge, (.sym "height"), (.imm 0)⟩
    addInvariant ⟨.ge, (.sym "idx"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "table_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "z_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "table_len"), (.bin .mul (.sym "height") (.sym "z_len"))⟩
    addInvariant ⟨.eq, (.bin .mod (.sym "z_len") (.imm 8)), (.imm 0)⟩
]

def «bignum_ge» : List Contract := [
  Contract.lower .aarch64 "bignum_ge" do
    addInvariant ⟨.ge, (.sym "x_len"), (.imm 0)⟩
    addAbstractFrom 0 "x_len"
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.bin .mul (.sym "x_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "y_len"), (.imm 0)⟩
    addAbstractFrom 2 "y_len"
    addAbstractFrom 3 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.bin .mul (.sym "y_len") (.imm 8))
    addInvariant ⟨.le, (.bin .mul (.sym "x_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "y_len") (.imm 8)), (.imm 9223372036854775807)⟩
]

def «bignum_mul» : List Contract := [
  Contract.lower .aarch64 "bignum_mul" do
    addInvariant ⟨.ge, (.sym "z_len"), (.imm 0)⟩
    addAbstractFrom 0 "z_len"
    addAbstractFrom 1 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.bin .mul (.sym "z_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "x_len"), (.imm 0)⟩
    addAbstractFrom 2 "x_len"
    addAbstractFrom 3 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.bin .mul (.sym "x_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "y_len"), (.imm 0)⟩
    addAbstractFrom 4 "y_len"
    addAbstractFrom 5 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.bin .mul (.sym "y_len") (.imm 8))
    addInvariant ⟨.le, (.bin .mul (.sym "x_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "y_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "z_len") (.imm 8)), (.imm 9223372036854775807)⟩
]

def «bignum_optsub» : List Contract := [
  Contract.lower .aarch64 "bignum_optsub" do
    addInvariant ⟨.ge, (.sym "z_len"), (.imm 0)⟩
    addAbstractFrom 0 "z_len"
    addAbstractFrom 1 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.bin .mul (.sym "z_len") (.imm 8))
    addAbstractFrom 2 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.bin .mul (.sym "x_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "p"), (.imm 0)⟩
    addAbstractFrom 3 "p"
    addAbstractFrom 4 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.bin .mul (.sym "y_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "p"), (.imm 0)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "x_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "y_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "z_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.eq, (.sym "x_len"), (.sym "z_len")⟩
    addInvariant ⟨.eq, (.sym "y_len"), (.sym "z_len")⟩
]

def «bignum_sqr» : List Contract := [
  Contract.lower .aarch64 "bignum_sqr" do
    addInvariant ⟨.ge, (.sym "z_len"), (.imm 0)⟩
    addAbstractFrom 0 "z_len"
    addAbstractFrom 1 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.bin .mul (.sym "z_len") (.imm 8))
    addInvariant ⟨.ge, (.sym "x_len"), (.imm 0)⟩
    addAbstractFrom 2 "x_len"
    addAbstractFrom 3 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.bin .mul (.sym "x_len") (.imm 8))
    addInvariant ⟨.le, (.bin .mul (.sym "x_len") (.imm 8)), (.imm 9223372036854775807)⟩
    addInvariant ⟨.le, (.bin .mul (.sym "z_len") (.imm 8)), (.imm 9223372036854775807)⟩
]

end «src/generic.rs»

namespace «src/p256.rs»

def «bignum_montinv_p256» : List Contract := [
  Contract.lower .aarch64 "bignum_montinv_p256" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 32)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 32)
]

def «p256_montjscalarmul» : List Contract := [
  Contract.lower .aarch64 "p256_montjscalarmul" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 96)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 96)
]

def «p256_montjscalarmul_alt» : List Contract := [
  Contract.lower .aarch64 "p256_montjscalarmul_alt" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 96)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 32)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 96)
]

end «src/p256.rs»

namespace «src/p384.rs»

def «bignum_add_p384» : List Contract := [
  Contract.lower .aarch64 "bignum_add_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 48)
]

def «bignum_deamont_p384» : List Contract := [
  Contract.lower .aarch64 "bignum_deamont_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_deamont_p384_alt» : List Contract := [
  Contract.lower .aarch64 "bignum_deamont_p384_alt" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_littleendian_6» : List Contract := [
  Contract.lower .aarch64 "bignum_littleendian_6" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_fromlebytes_6» : List Contract := [
  Contract.lower .aarch64 "bignum_fromlebytes_6" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_tolebytes_6» : List Contract := [
  Contract.lower .aarch64 "bignum_tolebytes_6" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_montinv_p384» : List Contract := [
  Contract.lower .aarch64 "bignum_montinv_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_montmul_p384» : List Contract := [
  Contract.lower .aarch64 "bignum_montmul_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 48)
]

def «bignum_montmul_p384_alt» : List Contract := [
  Contract.lower .aarch64 "bignum_montmul_p384_alt" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 48)
]

def «bignum_montsqr_p384» : List Contract := [
  Contract.lower .aarch64 "bignum_montsqr_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_montsqr_p384_alt» : List Contract := [
  Contract.lower .aarch64 "bignum_montsqr_p384_alt" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_neg_p384» : List Contract := [
  Contract.lower .aarch64 "bignum_neg_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_nonzero_6» : List Contract := [
  Contract.lower .aarch64 "bignum_nonzero_6" do
    addAbstractFrom 0 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_sub_p384» : List Contract := [
  Contract.lower .aarch64 "bignum_sub_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 48)
]

def «bignum_tomont_p384» : List Contract := [
  Contract.lower .aarch64 "bignum_tomont_p384" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «bignum_tomont_p384_alt» : List Contract := [
  Contract.lower .aarch64 "bignum_tomont_p384_alt" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 48)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 48)
]

def «p384_montjdouble» : List Contract := [
  Contract.lower .aarch64 "p384_montjdouble" do
    addAbstractFrom 0 "p3_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "p3_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "p3_as_mut_ptr" (.imm 144)
    addAbstractFrom 1 "p1_as_ptr"
    addInvariant ⟨.ne, (.sym "p1_as_ptr"), (.imm 0)⟩
    addRegion .read "p1_as_ptr" (.imm 144)
]

def «p384_montjdouble_alt» : List Contract := [
  Contract.lower .aarch64 "p384_montjdouble_alt" do
    addAbstractFrom 0 "p3_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "p3_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "p3_as_mut_ptr" (.imm 144)
    addAbstractFrom 1 "p1_as_ptr"
    addInvariant ⟨.ne, (.sym "p1_as_ptr"), (.imm 0)⟩
    addRegion .read "p1_as_ptr" (.imm 144)
]

def «p384_montjscalarmul» : List Contract := [
  Contract.lower .aarch64 "p384_montjscalarmul" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 144)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 48)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 144)
]

def «p384_montjscalarmul_alt» : List Contract := [
  Contract.lower .aarch64 "p384_montjscalarmul_alt" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 144)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 48)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 144)
]

end «src/p384.rs»

namespace «src/p521.rs»

def «bignum_add_p521» : List Contract := [
  Contract.lower .aarch64 "bignum_add_p521" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 72)
]

def «bignum_fromlebytes_p521» : List Contract := [
  Contract.lower .aarch64 "bignum_fromlebytes_p521" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 66)
]

def «bignum_inv_p521» : List Contract := [
  Contract.lower .aarch64 "bignum_inv_p521" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
]

def «bignum_mul_p521» : List Contract := [
  Contract.lower .aarch64 "bignum_mul_p521" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 72)
]

def «bignum_mul_p521_alt» : List Contract := [
  Contract.lower .aarch64 "bignum_mul_p521_alt" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 72)
]

def «bignum_neg_p521» : List Contract := [
  Contract.lower .aarch64 "bignum_neg_p521" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
]

def «bignum_sqr_p521» : List Contract := [
  Contract.lower .aarch64 "bignum_sqr_p521" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
]

def «bignum_sqr_p521_alt» : List Contract := [
  Contract.lower .aarch64 "bignum_sqr_p521_alt" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
]

def «bignum_sub_p521» : List Contract := [
  Contract.lower .aarch64 "bignum_sub_p521" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 72)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
    addAbstractFrom 2 "y_as_ptr"
    addInvariant ⟨.ne, (.sym "y_as_ptr"), (.imm 0)⟩
    addRegion .read "y_as_ptr" (.imm 72)
]

def «bignum_tolebytes_p521» : List Contract := [
  Contract.lower .aarch64 "bignum_tolebytes_p521" do
    addAbstractFrom 0 "z_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "z_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "z_as_mut_ptr" (.imm 66)
    addAbstractFrom 1 "x_as_ptr"
    addInvariant ⟨.ne, (.sym "x_as_ptr"), (.imm 0)⟩
    addRegion .read "x_as_ptr" (.imm 72)
]

def «p521_jdouble» : List Contract := [
  Contract.lower .aarch64 "p521_jdouble" do
    addAbstractFrom 0 "p3_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "p3_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "p3_as_mut_ptr" (.imm 216)
    addAbstractFrom 1 "p1_as_ptr"
    addInvariant ⟨.ne, (.sym "p1_as_ptr"), (.imm 0)⟩
    addRegion .read "p1_as_ptr" (.imm 216)
]

def «p521_jdouble_alt» : List Contract := [
  Contract.lower .aarch64 "p521_jdouble_alt" do
    addAbstractFrom 0 "p3_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "p3_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "p3_as_mut_ptr" (.imm 216)
    addAbstractFrom 1 "p1_as_ptr"
    addInvariant ⟨.ne, (.sym "p1_as_ptr"), (.imm 0)⟩
    addRegion .read "p1_as_ptr" (.imm 216)
]

def «p521_jscalarmul» : List Contract := [
  Contract.lower .aarch64 "p521_jscalarmul" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 216)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 72)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 216)
]

def «p521_jscalarmul_alt» : List Contract := [
  Contract.lower .aarch64 "p521_jscalarmul_alt" do
    addAbstractFrom 0 "res_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "res_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "res_as_mut_ptr" (.imm 216)
    addAbstractFrom 1 "scalar_as_ptr"
    addInvariant ⟨.ne, (.sym "scalar_as_ptr"), (.imm 0)⟩
    addRegion .read "scalar_as_ptr" (.imm 72)
    addAbstractFrom 2 "point_as_ptr"
    addInvariant ⟨.ne, (.sym "point_as_ptr"), (.imm 0)⟩
    addRegion .read "point_as_ptr" (.imm 216)
]

end «src/p521.rs»

namespace «src/sha3.rs»

def «sha3_keccak2_f1600» : List Contract := [
  Contract.lower .aarch64 "sha3_keccak2_f1600" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 400)
    addAbstractFrom 1 "rc_as_ptr"
    addInvariant ⟨.ne, (.sym "rc_as_ptr"), (.imm 0)⟩
    addRegion .read "rc_as_ptr" (.imm 192)
]

def «sha3_keccak4_f1600_alt» : List Contract := [
  Contract.lower .aarch64 "sha3_keccak4_f1600_alt" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 800)
    addAbstractFrom 1 "rc_as_ptr"
    addInvariant ⟨.ne, (.sym "rc_as_ptr"), (.imm 0)⟩
    addRegion .read "rc_as_ptr" (.imm 192)
    addAbstractFrom 2 "rho8_as_ptr"
    addInvariant ⟨.ne, (.sym "rho8_as_ptr"), (.imm 0)⟩
    addRegion .read "rho8_as_ptr" (.imm 32)
    addAbstractFrom 3 "rho56_as_ptr"
    addInvariant ⟨.ne, (.sym "rho56_as_ptr"), (.imm 0)⟩
    addRegion .read "rho56_as_ptr" (.imm 32)
]

def «sha3_keccak4_f1600_alt2» : List Contract := [
  Contract.lower .aarch64 "sha3_keccak4_f1600_alt2" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 800)
    addAbstractFrom 1 "rc_as_ptr"
    addInvariant ⟨.ne, (.sym "rc_as_ptr"), (.imm 0)⟩
    addRegion .read "rc_as_ptr" (.imm 192)
]

def «sha3_keccak_f1600» : List Contract := [
  Contract.lower .aarch64 "sha3_keccak_f1600" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 200)
    addAbstractFrom 1 "rc_as_ptr"
    addInvariant ⟨.ne, (.sym "rc_as_ptr"), (.imm 0)⟩
    addRegion .read "rc_as_ptr" (.imm 192)
]

def «sha3_keccak_f1600_alt» : List Contract := [
  Contract.lower .aarch64 "sha3_keccak_f1600_alt" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 200)
    addAbstractFrom 1 "rc_as_ptr"
    addInvariant ⟨.ne, (.sym "rc_as_ptr"), (.imm 0)⟩
    addRegion .read "rc_as_ptr" (.imm 192)
]

def «sha3_keccak_f1600_alt2» : List Contract := [
  Contract.lower .aarch64 "sha3_keccak_f1600_alt2" do
    addAbstractFrom 0 "a_as_mut_ptr"
    addInvariant ⟨.ne, (.sym "a_as_mut_ptr"), (.imm 0)⟩
    addRegion .write "a_as_mut_ptr" (.imm 200)
    addAbstractFrom 1 "rc_as_ptr"
    addInvariant ⟨.ne, (.sym "rc_as_ptr"), (.imm 0)⟩
    addRegion .read "rc_as_ptr" (.imm 192)
]

end «src/sha3.rs»

end ClamsContracts.«bignum-playground»
