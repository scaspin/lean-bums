import ClamsArm.Semantics

namespace ClamsArm

open Clams

def regOfName (name : String) : Option Nat :=
  (List.range 31).find? fun k => name == s!"x{k}"

def view (s : State) : MachineView where
  reg name :=
    if name = "sp" then s.sp.toNat
    else match regOfName name with
      | some k => (s.x k).toNat
      | none => 0
  load address bytes := (readBytes s.mem (BitVec.ofInt 64 address) bytes).toNat

inductive Steps (p : Program) : State → List Contract.Access → State → Prop
  | refl (s : State) : Steps p s [] s
  | step {s s' s'' : State} {i : Instr} {acc acc' : List Contract.Access} :
      p[s.pc]? = some i → exec i s = some (s', acc) → Steps p s' acc' s'' →
      Steps p s (acc ++ acc') s''

def Runs (p : Program) (entry : Nat) (m : MachineView) (b : Behaviour) : Prop :=
  ∃ s₀ s, view s₀ = m ∧ s₀.pc = entry ∧ Steps p s₀ b.accesses s ∧
    (b.exit = none ∨ (p[s.pc]? = some .ret ∧ b.exit = some (view s)))

end ClamsArm
