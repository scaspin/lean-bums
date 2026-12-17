import ClamsSpec

namespace ClamsExamples.Checks

open Clams Clams.Lowering

example : Bits.sext 32 0xFFFFFFFF = -1 := by decide
example : Bits.sext 32 0x7FFFFFFF = 0x7FFFFFFF := by decide
example : Bits.zext 64 (-1) = 2 ^ 64 - 1 := by decide
example : Bits.clz 64 1 = 63 := by decide
example : Bits.clz 32 0 = 32 := by decide
example : Bits.clz 32 (2 ^ 32 + 1) = 31 := by decide
example : Bits.land (-8) 0x1F = 0x18 := by decide
example : Bits.land (-1) (-8) = -8 := by decide
example : Bits.lor 0x10 (-0x20) = -0x10 := by decide
example : Bits.lxor (-1) 5 = -6 := by decide
example : Op.apply .lsr (-1) 60 = some 15 := by decide
example : Op.apply .asr (2 ^ 64 - 16) 2 = some (-4) := by decide
example : Op.apply .umulh (2 ^ 63) 4 = some 2 := by decide
example : Op.apply .zext 5 0 = none := by decide

def lengthTimesEight : Term := .bin .mul (.sym "len") (.imm 8)

example : lengthTimesEight.eval (fun _ => 3) = some 24 := by decide

def returnsThroughPointer (isa : Isa) : Contract :=
  Contract.lower isa "f" do
    returnThroughPointer "f_result" 32
    addAbstractFrom 0 "a_as_ptr"
    addAbstractFrom 6 "seventh"

example : (returnsThroughPointer .x86_64).entry =
    [(.reg "rdi", .sym "f_result"), (.reg "rsi", .sym "a_as_ptr"), (.stack 16, .sym "seventh")] := by
  decide

example : (returnsThroughPointer .aarch64).entry =
    [(.reg "x8", .sym "f_result"), (.reg "x0", .sym "a_as_ptr"), (.reg "x6", .sym "seventh")] := by
  decide

example : (returnsThroughPointer .x86_64).returnConditions.length = 1 := by decide
example : (returnsThroughPointer .aarch64).returnConditions.length = 0 := by decide

def copy : Contract :=
  Contract.lower .aarch64 "copy" do
    addAbstractFrom 0 "dst_as_mut_ptr"
    addRegion .write "dst_as_mut_ptr" (.bin .mul (.sym "dst_len") (.imm 8))
    addAbstractFrom 1 "src_as_ptr"
    addRegion .read "src_as_ptr" (.bin .mul (.sym "src_len") (.imm 8))
    addAbstractFrom 2 "len"
    addInvariant ⟨.eq, (.sym "dst_len"), (.sym "len")⟩
    addInvariant ⟨.eq, (.sym "src_len"), (.sym "len")⟩

def θ : Valuation := fun
  | "dst_as_mut_ptr" => 0x10000
  | "src_as_ptr" => 0x20000
  | "dst_len" | "src_len" | "len" => 4
  | _ => 0

def entryMachine : MachineView where
  reg
    | "x0" => 0x10000
    | "x1" => 0x20000
    | "x2" => 4
    | "sp" => 0x80000
    | _ => 0
  load _ _ := 0

example : (copy.declaredExtents θ).map (fun e => (e.base, e.length)) =
    [(0x10000, 32), (0x20000, 32)] := by decide

example : copy.Allows θ entryMachine [] ⟨.write, 0x10000 + 24, 8, 0x80000⟩ :=
  Or.inr ⟨⟨.write, 0x10000, 32⟩, by decide, by decide⟩

example : ¬ ∃ e ∈ copy.declaredExtents θ, e.Contains ⟨.write, 0x20000, 8, 0x80000⟩ := by decide

example : ¬ ∃ e ∈ copy.declaredExtents θ, e.Contains ⟨.read, 0x10000 + 25, 8, 0x80000⟩ := by
  decide

example : copy.InStackFrame entryMachine ⟨.write, 0x80000 - 16, 16, 0x80000 - 16⟩ := by decide

example : ¬ copy.InStackFrame entryMachine ⟨.read, 0x80000 - 16, 16, 0x80000⟩ := by decide

end ClamsExamples.Checks
