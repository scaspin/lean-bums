import ClamsCert.Check

namespace ClamsCert

open ClamsArm Clams

def AState.toInv (σ : AState) : Inv :=
  ⟨(List.range 31).filterMap (fun k => (σ.regs k).map (k, ·)), σ.sp, σ.slots⟩

def joinInv (a b : Inv) : Inv :=
  ⟨a.regs.filter (· ∈ b.regs), if a.sp = b.sp then a.sp else none, a.slots.filter (· ∈ b.slots)⟩

def branchTarget : Instr → Option Nat
  | .branch target => some target
  | .branchCond _ target => some target
  | .compareBranch _ _ _ target => some target
  | .testBranch _ _ _ target => some target
  | _ => none

def backEdgeTargets (p : Program) : List Nat :=
  (List.range p.size).filterMap fun pc =>
    (p[pc]?.bind branchTarget).bind fun target => if target ≤ pc then some target else none

def arrivals (setup : Setup) (p : Program) (heads : List Nat) :
    Nat → Bool → AState → Nat → List (Nat × Inv)
  | 0, _, _, _ => []
  | fuel + 1, start, σ, pc =>
    if !start && heads.contains pc then [(pc, σ.toInv)]
    else
      match p[pc]? with
      | none => []
      | some i =>
        if i = .ret then []
        else
          match astep setup i σ pc with
          | none => []
          | some next => next.flatMap fun q => arrivals setup p heads fuel false q.1 q.2

def searchRound (setup : Setup) (p : Program) (entry : Nat) (heads : List Nat)
    (cuts : List (Nat × Inv)) : List (Nat × Inv) :=
  let fuel := p.size + 1
  let found := arrivals setup p heads fuel false (initial setup.contract) entry ++
    cuts.flatMap fun q => arrivals setup p heads fuel true q.2.toState q.1
  heads.filterMap fun head =>
    let here := (found.filter (·.1 = head)).map (·.2)
    let old := (cuts.find? (·.1 = head)).map (·.2)
    match old.toList ++ here with
    | [] => none
    | first :: rest => some (head, rest.foldl joinInv first)

def searchFrom (setup : Setup) (p : Program) (entry : Nat) (heads : List Nat) :
    Nat → List (Nat × Inv) → List (Nat × Inv)
  | 0, cuts => cuts
  | rounds + 1, cuts =>
    let next := searchRound setup p entry heads cuts
    if next = cuts then cuts else searchFrom setup p entry heads rounds next

def search (setup : Setup) (p : Program) (entry : Nat) : List (Nat × Inv) :=
  searchFrom setup p entry (backEdgeTargets p).eraseDups 16 []

def denseHeads (p : Program) (stride : Nat) : List Nat :=
  (backEdgeTargets p ++ (List.range p.size).filter (· % stride = 0)).eraseDups

def searchDense (setup : Setup) (p : Program) (entry stride : Nat) : List (Nat × Inv) :=
  searchFrom setup p entry (denseHeads p stride) (p.size + 16) []

end ClamsCert
