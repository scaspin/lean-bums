import ClamsCert.Check

namespace ClamsCert

open ClamsArm Clams

def AState.toInv (σ : AState) : Inv :=
  ⟨(List.range 31).filterMap (fun k => (σ.regs k).map (k, ·)), σ.sp, σ.slots, [], σ.facts⟩

def sameValue (a b : Option Lin) : Bool :=
  match a, b with
  | some x, some y => x.eqv y
  | _, _ => false

def joinInv (a b : Inv) : Inv :=
  ⟨a.regs.filter (fun (k, l) => sameValue (some l) (b.toState.regs k)),
    if sameValue a.sp b.sp then a.sp else none,
    a.slots.filter (fun q => b.slots.any fun r => r.1 == q.1 && q.2.eqv r.2),
    [], a.facts.filter (entails b.facts ·)⟩

def Lin.mentions (l : Lin) (a : Atom) : Bool := l.nonzero.any (·.1 = a)

def Lin.hasVar (l : Lin) : Bool :=
  l.nonzero.any fun (a, _) => match a with
    | .var _ => true
    | _ => false

def Lin.replaceAtom (a b : Atom) (l : Lin) : Lin :=
  ⟨l.const, l.terms.map fun (x, k) => (if x = a then b else x, k)⟩

def deltaOf (a b : Option Lin) : Option Int :=
  match a, b with
  | some x, some y => (y.sub x).norm.constant?
  | _, _ => none

def keptWith (deltas : List (Nat × Option Int)) (step : Int) : Nat :=
  (deltas.filter fun (_, d) => match d with
    | some d => d % step = 0
    | none => false).length

def pickPivot (base : AState) (deltas : List (Nat × Option Int)) : Option (Nat × Int × Lin) :=
  let candidates := deltas.filterMap fun (k, d) =>
    match d, base.regs k with
    | some d, some l => if d ≠ 0 && !l.hasVar then some (k, d, l) else none
    | _, _ => none
  let score := fun (q : Nat × Int × Lin) =>
    2 * keptWith deltas q.2.1 + (if q.2.2.asAtom?.isSome then 1 else 0)
  candidates.foldl (fun best q => match best with
    | none => some q
    | some b => if score q > score b then some q else best) none

def pivotRewrite (pivotValue general fact : Lin) : Option Lin :=
  match pivotValue.norm.terms with
  | (a, c) :: _ =>
    let d := fact.norm.coeff a
    if d = 0 || c = 0 || d % c ≠ 0 then none
    else some ((fact.sub (pivotValue.scale (d / c))).add (general.scale (d / c))).norm
  | [] => none

def generalizeAt (base later : AState) : Option Inv :=
  let deltas := (List.range 31).map fun k => (k, deltaOf (base.regs k) (later.regs k))
  (pickPivot base deltas).map fun (pivot, step, start) =>
    let v := Lin.atom (.var 0)
    let regs := deltas.filterMap fun (k, d) =>
      match d, base.regs k with
      | some d, some l => if !l.hasVar then some (k, (l.add (v.scale d)).norm) else none
      | _, _ => none
    let general := (start.add (v.scale step)).norm
    let renamed := base.facts.filterMap (pivotRewrite start general) ++
      match later.regs pivot with
      | some now => later.facts.filterMap (pivotRewrite now general)
      | none => []
    let floors := if step < 0 then [general, general.addConst (-1), general.addConst step] else []
    let facts := (base.facts.filter (!·.hasVar)) ++ v :: floors ++ renamed
    ⟨regs, if deltaOf base.sp later.sp = some 0 then base.sp else none,
      base.slots.filter fun q => !q.2.hasVar && later.slots.contains q, [pivot], facts⟩

def Inv.dropVars (inv : Inv) : Inv :=
  ⟨inv.regs.filter (!·.2.hasVar), (inv.sp.filter (!·.hasVar)),
    inv.slots.filter (!·.2.hasVar), [], inv.facts.filter (!·.hasVar)⟩

def refineWith (inv : Inv) (σ : AState) : Inv :=
  match instOf σ inv with
  | none => joinInv inv.dropVars σ.toInv
  | some inst =>
    { inv with
      regs := inv.regs.filter fun (k, l) => agrees inst l (σ.regs k)
      sp := inv.sp.filter fun l => agrees inst l σ.sp
      slots := inv.slots.filter fun q =>
        match q.2.subst inst with
        | some l' => σ.slots.any fun p => p.1 == q.1 && l'.eqv p.2
        | none => false
      facts := inv.facts.filter fun f =>
        match f.subst inst with
        | some f' => entails σ.facts f'
        | none => false }

def Lin.onlyVarZero (l : Lin) : Bool :=
  l.nonzero.all fun (a, _) => match a with
    | .var j => j = 0
    | _ => true

def AState.hasVar (σ : AState) : Bool :=
  (List.range 31).any (fun k => (σ.regs k).any Lin.hasVar) || σ.sp.any Lin.hasVar ||
    σ.slots.any (·.2.hasVar) || σ.facts.any Lin.hasVar

def AState.varRegister (σ : AState) (unitOnly : Bool) : Option (Nat × Int × Lin) :=
  (List.range 31).findSome? fun k =>
    (σ.regs k).bind fun l =>
      let c := l.norm.coeff (.var 0)
      if (if unitOnly then c = 1 || c = -1 else c ≠ 0) && l.onlyVarZero then
        some (k, c, (l.sub ((Lin.atom (.var 0)).scale c)).norm)
      else none

def Lin.rebase (l : Lin) (sign : Int) (rest : Lin) : Lin :=
  let v := Lin.atom (.var 0)
  let c := l.norm.coeff (.var 0)
  ((l.sub (v.scale c)).add ((v.sub rest).scale (c * sign))).norm

def AState.toInvRebased (σ : AState) (unitOnly : Bool) : Option Inv :=
  (σ.varRegister unitOnly).map fun (r, _, _) => { σ.toInv with pivots := [r] }

def AState.toInvBest (σ : AState) (isHead : Bool) : Inv :=
  if σ.hasVar then (σ.toInvRebased isHead).getD σ.toInv.dropVars else σ.toInv

def widen (isHead : Bool) (inv : Inv) (σ : AState) : Inv :=
  if subsumes σ inv then inv
  else if inv.pivots.isEmpty then
    if σ.hasVar then
      match σ.toInvRebased isHead with
      | some g => refineWith g inv.toState
      | none => joinInv inv.dropVars σ.toInv.dropVars
    else
      match generalizeAt inv.toState σ with
      | some g => g
      | none => joinInv inv σ.toInv
  else refineWith inv σ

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
    Nat → Bool → AState → Nat → List (Nat × AState)
  | 0, _, _, _ => []
  | fuel + 1, start, σ, pc =>
    if !start && heads.contains pc then [(pc, σ)]
    else
      match p[pc]? with
      | none => []
      | some i =>
        if i = .ret then
          match returnPc p σ with
          | some k => arrivals setup p heads fuel false σ k
          | none => []
        else
          match astep setup i σ pc with
          | none => []
          | some next => next.flatMap fun q => arrivals setup p heads fuel false q.1 q.2

def searchRound (setup : Setup) (p : Program) (entry : Nat) (heads : List Nat)
    (cuts : List (Nat × Inv)) : List (Nat × Inv) :=
  let fuel := p.size + 1
  let found := arrivals setup p heads fuel false (initial setup.contract) entry ++
    cuts.flatMap fun q => arrivals setup p heads fuel true q.2.toState q.1
  let loopHeads := backEdgeTargets p
  heads.filterMap fun head =>
    let here := (found.filter (·.1 = head)).map (·.2)
    let isHead := loopHeads.contains head
    match (cuts.find? (·.1 = head)).map (·.2), here with
    | none, [] => none
    | none, first :: rest => some (head, rest.foldl (widen isHead) (first.toInvBest isHead))
    | some old, _ => some (head, here.foldl (widen isHead) old)

def searchFrom (setup : Setup) (p : Program) (entry : Nat) (heads : List Nat) :
    Nat → List (Nat × Inv) → List (Nat × Inv)
  | 0, cuts => cuts
  | rounds + 1, cuts =>
    let next := searchRound setup p entry heads cuts
    if next = cuts then cuts else searchFrom setup p entry heads rounds next

def search (setup : Setup) (p : Program) (entry : Nat) : List (Nat × Inv) :=
  searchFrom setup p entry (backEdgeTargets p).eraseDups 16 []

def localSuccessors (p : Program) (pc : Nat) : List Nat :=
  match p[pc]? with
  | none | some .ret | some (.unknown _) => []
  | some (.branch target) => [target]
  | some (.call _) => [pc + 1]
  | some i =>
    match branchTarget i with
    | some target => [target, pc + 1]
    | none => [pc + 1]

def reachable (p : Program) : Nat → List Nat → Array Bool → Array Bool
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, pc :: rest, seen =>
    if seen[pc]?.getD true then reachable p fuel rest seen
    else reachable p fuel (localSuccessors p pc ++ rest) (seen.set! pc true)

def calleeBodies (p : Program) : Array Bool :=
  let targets := (List.range p.size).filterMap fun pc =>
    match (p[pc]? : Option Instr) with
    | some (.call target) => some target
    | _ => none
  reachable p (4 * p.size + 4) targets (Array.replicate p.size false)

def denseHeads (p : Program) (stride : Nat) : List Nat :=
  let inside := calleeBodies p
  (backEdgeTargets p ++ (List.range p.size).filter (· % stride = 0)).eraseDups.filter
    fun pc => !(inside[pc]?.getD false)

def searchDense (setup : Setup) (p : Program) (entry stride : Nat) : List (Nat × Inv) :=
  searchFrom setup p entry (denseHeads p stride) (p.size + 16) []

end ClamsCert
