import ClamsArm.Semantics

namespace ClamsArm

open Clams

def regOfName (name : String) : Option Nat :=
  (List.range 31).find? fun k => name == s!"x{k}"

def dataRegister : String := "$data"

def view (s : State) : MachineView where
  reg name :=
    if name = "sp" then s.sp.toNat
    else if name = dataRegister then s.dataBase.toNat
    else match regOfName name with
      | some k => (s.x k).toNat
      | none => 0
  load address bytes := (readBytes s.mem (BitVec.ofInt 64 address) bytes).toNat

inductive Steps (p : Program) : State → List Contract.Access → State → Prop
  | refl (s : State) : Steps p s [] s
  | step {s s' s'' : State} {i : Instr} {acc acc' : List Contract.Access} :
      p[s.pc]? = some i → exec i s = some (s', acc) → Steps p s' acc' s'' →
      Steps p s (acc ++ acc') s''
  | havoc {s s' s'' : State} {i : Instr} {acc : List Contract.Access} :
      p[s.pc]? = some i → Havocs i s s' → Steps p s' acc s'' → Steps p s acc s''

def ReturnsOutside (p : Program) (s : State) : Prop :=
  ∀ k, codeIndex s.codeBase (s.x 30) = some k → p.size ≤ k

def programData (dataSize : Nat) : Valuation → MachineView → List Contract.Extent :=
  fun _ m => [⟨.read, m.reg dataRegister, dataSize⟩]

def ImageLoaded (image : List UInt8) (s : State) : Prop :=
  ∀ i < image.length, s.mem (s.dataBase + BitVec.ofNat 64 i) = (image.getD i 0).toBitVec

def Runs (p : Program) (dataSize dataAlign : Nat) (image : List UInt8) (entry : Nat) (m : MachineView)
    (b : Behaviour) : Prop :=
  ∃ s₀ s, view s₀ = m ∧ s₀.pc = entry ∧ ReturnsOutside p s₀ ∧
    (s₀.dataBase.toNat : Int) + dataSize < wordModulus ∧ s₀.dataBase.toNat % 2 ^ dataAlign = 0 ∧
    s₀.sp.toNat % 16 = 0 ∧ ImageLoaded image s₀ ∧
    Steps p s₀ b.accesses s ∧
    (b.exit = none ∨ (p[s.pc]? = some .ret ∧ ReturnsOutside p s ∧ b.exit = some (view s)))

def ImageClear (c : Contract) (θ : Valuation) (m : MachineView) (reserve image : Nat) : Prop :=
  image = 0 ∨
  (m.reg dataRegister + image < wordModulus ∧
    (m.sp c.isa + Contract.stackArgumentBytes c ≤ m.reg dataRegister ∨
      m.reg dataRegister + image ≤ m.sp c.isa - reserve) ∧
    ∀ e ∈ Contract.declaredExtents c θ, e.kind.permits .write = true → 0 < e.length →
      e.base + e.length ≤ m.reg dataRegister ∨ m.reg dataRegister + image ≤ e.base)

def SafeWithImage (c : Contract) (reserve image : Nat)
    (statics : Valuation → MachineView → List Contract.Extent)
    (runs : MachineView → Behaviour → Prop) : Prop :=
  ∀ θ m, c.Describes θ m → c.StackClear θ m reserve → ImageClear c θ m reserve image → ∀ b, runs m b →
    (∀ a ∈ b.accesses, c.Allows θ m (statics θ m) a) ∧
    ∀ exit, b.exit = some exit → c.Returns θ m exit

end ClamsArm
