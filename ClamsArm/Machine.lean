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

def Runs (p : Program) (dataSize : Nat) (entry : Nat) (m : MachineView) (b : Behaviour) : Prop :=
  ∃ s₀ s, view s₀ = m ∧ s₀.pc = entry ∧ ReturnsOutside p s₀ ∧
    (s₀.dataBase.toNat : Int) + dataSize < wordModulus ∧ Steps p s₀ b.accesses s ∧
    (b.exit = none ∨ (p[s.pc]? = some .ret ∧ ReturnsOutside p s ∧ b.exit = some (view s)))

end ClamsArm
