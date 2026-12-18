import ClamsCert.Check
import Std.Data.HashMap

namespace ClamsCert

open ClamsArm Clams

deriving instance Hashable for ClamsArm.Width, Atom, Lin, Tracked, MemCell, Inv

abbrev Walks := Std.HashMap (Nat × Inv) (List (Nat × AState))

def Lin.hasVar (l : Lin) : Bool :=
  l.nonzero.any fun (a, _) => match a with
    | .var _ => true
    | _ => false

def MemCell.hasVar (c : MemCell) : Bool := c.addr.hasVar || c.value.hasVar

def stableCells (cs : List MemCell) (σ : AState) : List MemCell :=
  cs.filter fun c => !c.hasVar &&
    σ.cells.any fun d => d.width == c.width && d.addr.eqv c.addr && d.value.eqv c.value

def AState.toInv (σ : AState) : Inv :=
  ⟨(List.range 31).filterMap (fun k => (σ.regs k).map (k, ·)), σ.sp, σ.slots, [], σ.facts,
    (List.range 31).filterMap (fun k => (σ.low k).map (k, ·)), σ.cells.filter (!·.hasVar), none⟩

def sameValue (a b : Option Lin) : Bool :=
  match a, b with
  | some x, some y => x.eqv y
  | _, _ => false

def joinInv (a b : Inv) : Inv :=
  ⟨a.regs.filter (fun (k, l) => sameValue (some l) (b.toState.regs k)),
    if sameValue a.sp b.sp then a.sp else none,
    a.slots.filter (fun q => b.slots.any fun r => r.1 == q.1 && q.2.eqv r.2),
    [], a.facts.filter (entails b.facts ·),
    a.lows.filter (fun (k, l) => sameValue (some l) (b.toState.read32 k)), stableCells a.cells b.toState, none⟩

def Lin.mentions (l : Lin) (a : Atom) : Bool := l.nonzero.any (·.1 = a)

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

def generalizeAt (limits : List Int) (base later : AState) : Option Inv :=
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
    let floors := regs.flatMap fun (k, g) =>
      match deltas.lookup k with
      | some (some d) => if d < 0 then [g, g.addConst (-1), g.addConst d, g.addConst (-d), g.addConst (-d - 1)] else []
      | _ => []
    let fixed := deltas.filterMap fun (k, d) =>
      if d = some 0 then base.regs k else none
    let room := regs.flatMap fun (k, g) =>
      match deltas.lookup k with
      | some (some d) =>
        if d = 0 then []
        else
          let start := (g.sub (v.scale d)).norm
          (fixed.filter fun m => start.atoms.any m.mentions).map fun m =>
            if 0 < d then ((m.sub g).addConst (-d)).norm else ((g.sub m).addConst d).norm
      | _ => []
    let ceilings := regs.flatMap fun (k, g) =>
      match deltas.lookup k with
      | some (some d) =>
        if 0 < d && ((g.sub (v.scale d)).norm.constant?).isSome then
          limits.map fun c => ((g.scale (-1)).addConst (c - d)).norm
        else []
      | _ => []
    let plausible := fun (f : Lin) =>
      (match f.subst [Lin.ofConst 0] with
        | some f0 => entails base.facts f0
        | none => false) &&
      (match f.subst [Lin.ofConst 1] with
        | some f1 => entails later.facts f1
        | none => false)
    let lowDeltas := (List.range 31).filterMap fun k =>
      if (regs.lookup k).isSome then none
      else match deltaOf (base.read32 k) (later.read32 k), base.read32 k with
        | some d, some l => if d ≠ 0 && !l.hasVar then some (k, d, (l.add (v.scale d)).norm) else none
        | _, _ => none
    let lows := lowDeltas.map fun (k, _, g) => (k, g)
    let lowFloors := lowDeltas.flatMap fun (_, d, g) => if d < 0 then [g, g.addConst (-1), g.addConst d] else []
    let moving := regs.filter fun (k, _) => match deltas.lookup k with
      | some (some d) => d ≠ 0
      | _ => false
    let gaps := moving.flatMap fun (a, ga) => moving.flatMap fun (b, gb) =>
      if a < b then
        let d := (ga.sub gb).norm
        if d.hasVar then [d, d.addConst (-1), d.scale (-1), (d.scale (-1)).addConst (-1)] else []
      else []
    let candidates := (renamed ++ floors ++ room ++ ceilings ++ lowFloors ++ gaps).filter plausible
    let facts := (base.facts.filter (!·.hasVar)) ++ v :: candidates
    ⟨regs, if deltaOf base.sp later.sp = some 0 then base.sp else none,
      base.slots.filter fun q => !q.2.hasVar && later.slots.contains q, [pivot], facts, lows,
      stableCells (base.cells.filter (!·.hasVar)) later, none⟩

def Inv.dropVars (inv : Inv) : Inv :=
  ⟨inv.regs.filter (!·.2.hasVar), (inv.sp.filter (!·.hasVar)),
    inv.slots.filter (!·.2.hasVar), [], inv.facts.filter (!·.hasVar), inv.lows.filter (!·.2.hasVar),
    inv.cells.filter (!·.hasVar), none⟩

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
        | none => false
      lows := inv.lows.filter fun (k, l) => agrees inst l (σ.read32 k)
      cells := stableCells inv.cells σ }

def Lin.onlyVarZero (l : Lin) : Bool :=
  l.nonzero.all fun (a, _) => match a with
    | .var j => j = 0
    | _ => true

def AState.hasVar (σ : AState) : Bool :=
  (List.range 31).any (fun k => (σ.regs k).any Lin.hasVar) || σ.sp.any Lin.hasVar ||
    σ.slots.any (·.2.hasVar) || σ.facts.any Lin.hasVar

def pivotCandidate (unitOnly : Bool) (k : Nat) (l : Lin) : Option (Nat × Int × Lin) :=
  let c := l.norm.coeff (.var 0)
  if (if unitOnly then c = 1 || c = -1 else c ≠ 0) && l.onlyVarZero then
    some (k, c, (l.sub ((Lin.atom (.var 0)).scale c)).norm)
  else none

def AState.varRegister (σ : AState) (unitOnly : Bool) : Option (Nat × Int × Lin) :=
  match (List.range 31).findSome? fun k => (σ.regs k).bind (pivotCandidate unitOnly k) with
  | some found => some found
  | none => σ.slots.findSome? fun (o, l) =>
    if o ≤ 0 then pivotCandidate unitOnly (32 + o.natAbs) l else none

def Lin.rebase (l : Lin) (sign : Int) (rest : Lin) : Lin :=
  let v := Lin.atom (.var 0)
  let c := l.norm.coeff (.var 0)
  ((l.sub (v.scale c)).add ((v.sub rest).scale (c * sign))).norm

def maxCounters : Nat := 2

def Lin.varIndices (l : Lin) : List Nat :=
  l.nonzero.filterMap fun (a, _) => match a with
    | .var j => some j
    | _ => none

def AState.varIndices (σ : AState) : List Nat :=
  let inv := σ.toInv
  ((inv.regs.flatMap (·.2.varIndices)) ++ (inv.sp.map Lin.varIndices).getD [] ++
    inv.slots.flatMap (·.2.varIndices) ++ inv.facts.flatMap Lin.varIndices ++
    inv.lows.flatMap (·.2.varIndices)).eraseDups.mergeSort (· ≤ ·)

def pivotFor (unitOnly : Bool) (j : Nat) (k : Nat) (l : Lin) : Option Nat :=
  let c := l.norm.coeff (.var j)
  if (if unitOnly then c = 1 || c = -1 else c ≠ 0) && l.varIndices.all (· = j) then some k else none

def AState.pivotRegisterFor (σ : AState) (unitOnly : Bool) (j : Nat) : Option Nat :=
  match (List.range 31).findSome? fun k => (σ.regs k).bind (pivotFor unitOnly j k) with
  | some found => some found
  | none => σ.slots.findSome? fun (o, l) =>
    if o ≤ 0 then pivotFor unitOnly j (32 + o.natAbs) l else none

def Inv.renameVars (inv : Inv) (inst : List Lin) : Option Inv := do
  let regs ← inv.regs.mapM fun (k, l) => (l.subst inst).map ((k, ·.norm))
  let sp ← match inv.sp with
    | some l => (l.subst inst).map some
    | none => some none
  let slots ← inv.slots.mapM fun (o, l) => (l.subst inst).map ((o, ·.norm))
  let facts ← inv.facts.mapM fun f => (f.subst inst).map (·.norm)
  let lows ← inv.lows.mapM fun (k, l) => (l.subst inst).map ((k, ·.norm))
  pure ⟨regs, sp, slots, inv.pivots, facts, lows, inv.cells.filter (!·.hasVar), none⟩

def Inv.keepVars (inv : Inv) (vs : List Nat) : Inv :=
  let ok := fun (l : Lin) => l.varIndices.all vs.contains
  ⟨inv.regs.filter (ok ·.2), inv.sp.filter ok, inv.slots.filter (ok ·.2), inv.pivots,
    inv.facts.filter ok, inv.lows.filter (ok ·.2), inv.cells.filter (!·.hasVar), none⟩

def AState.toInvRebased (σ : AState) (unitOnly : Bool) : Option Inv := do
  let found := σ.varIndices.filterMap fun j => (σ.pivotRegisterFor unitOnly j).map (j, ·)
  if found.isEmpty || found.length > maxCounters then none else
  let vs := found.map (·.1)
  let top := (σ.varIndices.foldl max 0) + 1
  let inst := (List.range top).map fun j => Lin.atom (.var (vs.idxOf j))
  let renamed ← (σ.toInv.keepVars vs).renameVars inst
  pure { renamed with pivots := found.map (·.2) }

def AState.toInvBest (σ : AState) (isHead : Bool) : Inv :=
  if σ.hasVar then (σ.toInvRebased isHead).getD σ.toInv.dropVars else σ.toInv

def lossy (old : Inv) (σ : AState) (cand : Inv) : Bool :=
  (List.range 31).any fun k =>
    (old.toState.regs k).isSome && old.toState.regs k != some (Lin.atom (.entryReg k)) &&
      (σ.regs k).isSome && (cand.toState.regs k).isNone

def pinVars (n : Nat) (c : Int) : List Lin :=
  (List.range n).map (fun j => Lin.atom (.var j)) ++ [Lin.ofConst c]

def pinnedDelta (facts : List Lin) (a b : Option Lin) : Option Int :=
  match deltaOf a b, a, b with
  | some d, _, _ => some d
  | none, some x, some y =>
    let d := (y.sub x).norm
    facts.findSome? fun f =>
      match (d.sub f).norm.constant? with
      | some c => if entails facts (f.scale (-1)) then some c else none
      | none => none
  | _, _, _ => none

def Lin.content (l : Lin) : Nat := Nat.gcd (gcdOf l.norm.terms) l.const.natAbs

def Lin.unitStep (d : Lin) : Option Lin :=
  let n := d.norm
  let c := n.content
  if c = 0 then none
  else
    let negative : Bool := match n.terms.head? with
      | some q => decide (q.2 < 0)
      | none => false
    let oriented := if decide (n.const < 0) || (decide (n.const = 0) && negative) then
      n.scale (-1) else n
    oriented.divExact c

def multipleOf (u d : Lin) : Option Int :=
  let u := u.norm
  let d := d.norm
  let m := if u.const ≠ 0 then d.const / u.const
    else match u.terms.head? with
      | some (a, k) => if k ≠ 0 then d.coeff a / k else 0
      | none => 0
  if (d.sub (u.scale m)).norm == Lin.ofConst 0 then some m else none

def generalizeOuterWith (inv : Inv) (later : AState) (choose : List (Nat × Lin × Nat) → Option (Nat × Lin × Nat)) :
    Option Inv := do
  let inst ← instOf later inv
  let n := inv.pivots.length
  let base := inv.toState
  let deltas := (List.range 31).filterMap fun k =>
    match base.regs k, later.regs k with
    | some l, some m =>
      if l.hasVar then
        match l.subst inst with
        | some l' =>
          match pinnedDelta later.facts (some l') (some m) with
          | some c => if c = 0 then none else some (k, l, Lin.ofConst c)
          | none => none
        | none => none
      else match pinnedDelta later.facts (some l) (some m) with
        | some c => some (k, l, Lin.ofConst c)
        | none => some (k, l, (m.sub l).norm)
    | _, _ => none
  let scored := deltas.filterMap fun (k, _, d) =>
    if (d.norm == Lin.ofConst 0) then none
    else (d.unitStep).map fun u =>
      (k, u, (deltas.filter fun (_, _, e) => (multipleOf u e).isSome).length)
  let (pivot, unit, _) ← choose scored
  let v := Lin.atom (.var n)
  let kept := inv.regs.filter fun (k, l) => l.hasVar && agrees inst l (later.regs k)
  let steps := deltas.filterMap fun (k, l, d) => (multipleOf unit d).map fun m => (k, l, m)
  let moved := steps.map fun (k, l, m) => (k, (l.add (v.scale m)).norm)
  let floors := steps.flatMap fun (_, l, m) =>
    let g := (l.add (v.scale m)).norm
    if m < 0 then [g, g.addConst (-1), g.addConst m, g.addConst (-m), g.addConst (-m - 1)]
    else [g.scale (-1), (g.scale (-1)).addConst (-1), (g.scale (-1)).addConst (-m)]
  let holdsAt := fun (facts : List Lin) (vals : List Lin) (f : Lin) =>
    match f.subst vals with
    | some f' => entails facts f'
    | none => false
  let plausible := fun (f : Lin) =>
    holdsAt base.facts (pinVars n 0) f && holdsAt later.facts (inst ++ [unit]) f
  let oldFacts := inv.facts.filter (holdsAt later.facts (inst ++ [Lin.ofConst 0]))
  let unitVar : Option (Nat × Int) := match unit.norm with
    | ⟨0, [(.var w, c)]⟩ => if c = 1 ∨ c = -1 then some (w, c) else none
    | _ => none
  let transport := fun (l : Lin) => match unitVar with
    | some (w, c) =>
      if l.varIndices.all (· = w) then
        l.subst ((List.range w).map (fun _ => Lin.ofConst 0) ++ [v.scale c])
      else none
    | none => none
  let carried := later.facts.filterMap fun f => if f.hasVar then transport f else none
  let gaps := (List.range n).flatMap fun j =>
    match inst[j]?.bind transport with
    | some e => let d := ((Lin.atom (.var j)).sub e).norm; [d, d.scale (-1)]
    | none => []
  pure ⟨(kept ++ moved).mergeSort (fun a b => a.1 ≤ b.1),
    inv.sp.filter fun l => agrees inst l later.sp,
    inv.slots.filter fun q =>
      match q.2.subst inst with
      | some l' => later.slots.any fun r => r.1 == q.1 && l'.eqv r.2
      | none => false,
    inv.pivots ++ [pivot], oldFacts ++ v :: (floors ++ carried ++ gaps).eraseDups.filter plausible,
    inv.lows.filter fun (k, l) => agrees inst l (later.read32 k), stableCells inv.cells later, none⟩

def bestScored (scored : List (Nat × Lin × Nat)) : Option (Nat × Lin × Nat) :=
  scored.foldl (fun best q => match best with
    | none => some q
    | some b => if q.2.2 > b.2.2 then some q else best) none

def generalizeOuter (inv : Inv) (later : AState) : Option Inv :=
  generalizeOuterWith inv later bestScored

def repivoted (inv : Inv) (later : AState) : List Inv :=
  if (instOf later inv).isSome then [inv]
  else if inv.pivots.length = 1 then
    (inv.regs.filter fun (k, l) => l.varIndices == [0] && !inv.pivots.contains k).filterMap fun (k, _) =>
      let alt := { inv with pivots := [k] }
      if (instOf later alt).isSome then some alt else none
  else []

def generalizeOuterAll (inv : Inv) (later : AState) : List Inv :=
  (repivoted inv later).flatMap fun base =>
    (List.range 31).filterMap fun k =>
      generalizeOuterWith base later fun scored =>
        match bestScored scored with
        | some (_, _, top) => scored.find? fun q => q.1 = k && q.2.2 = top
        | none => none

def widen (limits : List Int) (isHead : Bool) (inv : Inv) (σ : AState) : Inv :=
  if subsumes σ inv then inv
  else if inv.pivots.isEmpty then
    if σ.hasVar then
      let rebased := match σ.toInvRebased isHead with
        | some g => refineWith g inv.toState
        | none => joinInv inv.dropVars σ.toInv.dropVars
      let keptRegs := fun (g : Inv) => (List.range 31).countP fun k => (g.toState.regs k).isSome
      match generalizeAt limits inv.toState σ with
      | some g => if keptRegs g > keptRegs rebased then g else rebased
      | none => rebased
    else
      match generalizeAt limits inv.toState σ <|> generalizeAt limits σ inv.toState with
      | some g => g
      | none => joinInv inv σ.toInv
  else
    let refined := refineWith inv σ
    if inv.pivots.length < maxCounters && lossy inv σ refined then
      (generalizeOuter inv σ).getD refined
    else refined

def instrLimit : Instr → Option Int
  | .testBranch _ _ bit _ => if bit < 32 then some (2 ^ bit) else none
  | .addSub .sub true _ 31 _ (.imm c) => some c
  | _ => none

def programLimits (p : Program) : List Int :=
  (p.toList.filterMap instrLimit).eraseDups.filter (0 < ·)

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

def checkedArrivals (setup : Setup) (p : Program) (heads : List Nat) :
    Nat → Bool → AState → Nat → Option (List (Nat × AState))
  | 0, _, _, _ => none
  | fuel + 1, start, σ, pc =>
    if !start && heads.contains pc then some [(pc, σ)]
    else
      match p[pc]? with
      | none => none
      | some i =>
        if i = .ret then
          match returnPc p σ with
          | some k => checkedArrivals setup p heads fuel false σ k
          | none => if returnsToCaller σ && returnsOk setup σ then some [] else none
        else
          match astep setup i σ pc with
          | none => none
          | some next => (next.mapM fun q => checkedArrivals setup p heads fuel false q.1 q.2).map List.flatten

def disagrees (states : List AState) : Bool :=
  match states with
  | [] => false
  | first :: rest =>
    (List.range 31).any fun k =>
      match first.regs k with
      | some l => rest.all (fun σ => (σ.regs k).isSome) && rest.any (fun σ => !sameValue (some l) (σ.regs k))
      | none => false

def constantJump (a b : Lin) : Bool :=
  match a.constant?, b.constant? with
  | some x, some y => decide (4096 < (x - y).natAbs)
  | _, _ =>
    match a.offsetFrom .dataBase, b.offsetFrom .dataBase with
    | some x, some y => x != y
    | _, _ => false

def jumps (a b : AState) : Bool :=
  (List.range 31).any (fun k =>
    match a.regs k, b.regs k with
    | some x, some y => constantJump x y
    | _, _ => false) ||
  a.slots.any fun (o, x) => b.slots.any fun (o', y) => o == o' && constantJump x y


def cutLimit : Nat := 8

def dataCutLimit : Nat := 32

def constSplit (g : Inv) (τ : AState) : Bool :=
  (List.range 31).any fun k =>
    match g.toState.regs k, τ.regs k with
    | some a, some b => a.constant?.isSome && b.constant?.isSome && !a.eqv b
    | _, _ => false

def subsumesShape (σ : AState) (inv : Inv) : Bool := subsumes σ { inv with facts := [] }

def frameJump (a b : AState) : Bool :=
  match a.sp, b.sp with
  | some x, some y =>
    match (x.sub y).norm.constant? with
    | some c => c != 0
    | none => false
  | _, _ => false

def Atom.isQuot : Atom → Bool
  | .quot .. | .quotOff .. => true
  | _ => false

def AState.parityFacts (σ : AState) : List Lin :=
  σ.facts.filter fun f => !f.hasVar && f.atoms.any Atom.isQuot

def caseSplit (a b : AState) : Bool :=
  a.parityFacts.any (fun f => entails b.facts ((f.scale (-1)).addConst (-1))) ||
  b.parityFacts.any (fun f => entails a.facts ((f.scale (-1)).addConst (-1)))

def dataDriven (states : List AState) : Bool :=
  states.any fun a => states.any fun b => jumps a b && !caseSplit a b

def absorbCase (limits : List Int) (invs : List Inv) (σ : AState) : List Inv :=
  match invs.zipIdx.find? (fun (e, _) => !caseSplit e.toState σ) with
  | some (e, j) => invs.set j (widen limits false e σ)
  | none => invs ++ [σ.toInvBest false]

def absorbAt (limits : List Int) (stable : AState → Inv → Bool) (invs : List (Option Nat × Inv))
    (arrival : Option Nat × AState) : List (Option Nat × Inv) :=
  let (origin, σ) := arrival
  if invs.any (fun e => subsumes σ e.2) then invs
  else
    let fresh := invs ++ [(none, σ.toInvBest false)]
    let sameFrame := fun (e : Option Nat × Inv) => !frameJump e.2.toState σ && !caseSplit e.2.toState σ
    let mine := invs.filter sameFrame
    let room := invs.length < dataCutLimit &&
      (mine.length < cutLimit || mine.all fun e => jumps e.2.toState σ)
    match origin with
    | none =>
      if room then fresh
      else match invs.zipIdx.find? (fun (e, _) => sameFrame e) with
        | some (e, j) => invs.set j (e.1, widen limits true e.2 σ)
        | none => fresh
    | some i =>
      let ordered := ((invs.zipIdx.filter fun (e, _) => e.1 = some i) ++
        (invs.zipIdx.filter fun (e, _) => e.1 ≠ some i)).filter fun (e, _) => sameFrame e
      let options := fun (e : Option Nat × Inv) =>
        let w := widen limits true e.2 σ
        if e.2.pivots.length < maxCounters && 0 < e.2.pivots.length && !subsumes σ e.2 then
          generalizeOuterAll e.2 σ ++ [w]
        else [w]
      match ordered.findSome? (fun (e, j) =>
          (options e).find? (fun g => !lossy e.2 σ g && stable σ g) |>.map (e, j, ·)) with
      | some (e, j, g) => invs.set j (e.1, g)
      | none =>
        if room then fresh
        else match ordered with
          | (e, j) :: _ => invs.set j (e.1, widen limits true e.2 σ)
          | [] => fresh

def absorbData (limits : List Int) (invs : List Inv) (σ : AState) : Option (List Inv) :=
  if invs.any (subsumes σ ·) then some invs
  else
    match invs.zipIdx.find? (fun (e, _) => !jumps e.toState σ && !caseSplit e.toState σ) with
    | some (e, j) => some (invs.set j (widen limits false e σ))
    | none => if invs.length < dataCutLimit then some (invs ++ [σ.toInvBest false]) else none

def absorbAllData (limits : List Int) (invs : List Inv) : List AState → Option (List Inv)
  | [] => some invs
  | σ :: rest => (absorbData limits invs σ).bind fun next => absorbAllData limits next rest

def unpivotable (σ : AState) : Bool :=
  σ.hasVar && (σ.toInvRebased false).isNone && σ.slots.any (·.2.hasVar)

def eliminateWith (zero : Lin) (l : Lin) : Lin :=
  l.varIndices.foldl (fun acc j =>
    let a := acc.norm.coeff (.var j)
    let b := zero.norm.coeff (.var j)
    if a ≠ 0 && b ≠ 0 && a % b = 0 then
      let candidate := (acc.sub (zero.scale (a / b))).norm
      if candidate.varIndices.length < acc.norm.varIndices.length then candidate else acc
    else acc) l

def AState.simplifyPinned (σ : AState) : AState :=
  let zeros := σ.facts.filter fun f => f.hasVar && entails σ.facts (f.scale (-1))
  if zeros.isEmpty then σ
  else
    let simplify := fun (l : Lin) => if l.hasVar then zeros.foldl (fun acc z => eliminateWith z acc) l else l
    { σ with
      regs := fun k => (σ.regs k).map simplify
      sp := σ.sp.map simplify
      slots := σ.slots.map fun (o, l) => (o, simplify l) }

def readsFlags : Instr → Bool
  | .branchCond .. | .condSel .. | .condCmp .. | .addSubCarry .. => true
  | _ => false

def setsFlags : Instr → Bool
  | .addSub _ setFlags .. | .logical _ setFlags .. => setFlags
  | _ => false

def endsBlock : Instr → Bool
  | .branch _ | .compareBranch .. | .testBranch .. | .call _ | .ret | .unknown _ => true
  | _ => false

def flagsLive (p : Program) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pc =>
    match p[pc]? with
    | none => false
    | some i =>
      if readsFlags i then true
      else if setsFlags i || endsBlock i then false
      else flagsLive p fuel (pc + 1)

def flagsLiveAcross (p : Program) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pc =>
    match p[pc]? with
    | none => false
    | some i =>
      if readsFlags i then true
      else if setsFlags i then false
      else match i with
        | .compareBranch .. | .testBranch .. => flagsLiveAcross p fuel (pc + 1)
        | _ => if endsBlock i then false else flagsLiveAcross p fuel (pc + 1)

def Tracked.mapLins (f : Lin → Option Lin) : Tracked → Option Tracked
  | .sub w a b => do pure (.sub w (← f a) (← f b))
  | .test w r => do pure (.test w (← f r))

def expressByRegs (σ : AState) (target : AState) (l : Lin) : Option Lin :=
  match l.norm.constant? with
  | some c => some (Lin.ofConst c)
  | none =>
    (List.range 31).findSome? fun k =>
      match σ.regs k, target.regs k with
      | some r, some r' => ((l.sub r).norm.constant?).map r'.addConst
      | _, _ => none

def carryCmp (arrived : List AState) (inv : Inv) : Inv :=
  if inv.cmp.isSome then inv
  else
    match arrived.find? (fun σ => subsumes σ inv) with
    | some σ =>
      match σ.cmp.bind (·.mapLins (expressByRegs σ inv.toState)) with
      | some t =>
        let candidate := { inv with cmp := some t }
        if subsumes σ candidate then candidate else inv
      | none => inv
    | none => inv

def walkCuts (setup : Setup) (p : Program) (heads : List Nat) (walks : Walks)
    (cuts : List (Nat × Inv)) : Walks × List (List (Nat × AState)) :=
  cuts.foldr (fun cut (walks, found) =>
    match walks[cut]? with
    | some known => (walks, known :: found)
    | none =>
      let fresh := (arrivals setup p heads (walkFuel p) true cut.2.toState cut.1).map
        fun (h, σ) => (h, σ.simplifyPinned)
      (walks.insert cut fresh, fresh :: found)) (walks, [])

def searchRound (setup : Setup) (p : Program) (heads : List Nat)
    (fromEntry : List (Nat × AState)) (walked : List (List (Nat × AState)))
    (cuts : List (Nat × Inv)) : List (Nat × Inv) × List Nat :=
  let fuel := walkFuel p
  let found := fromEntry.map (fun (h, σ) => (h, (none : Option Nat), σ)) ++
    walked.zipIdx.flatMap fun (arrived, i) => arrived.map fun (h, σ) => (h, some i, σ)
  let loopHeads := backEdgeTargets p
  let limits := programLimits p
  let here := fun head => (found.filter (·.1 = head)).map (·.2.2)
  let oldAt := fun head => (cuts.filter (·.1 = head)).map (·.2)
  let driven := fun head => dataDriven (here head ++ (oldAt head).map (·.toState))
  let dataCuts := fun head => absorbAllData limits (oldAt head) (here head)
  let lossyHeads := heads.filter fun head =>
    if driven head then (dataCuts head).isNone
    else if loopHeads.contains head then false
    else disagrees (here head) || (here head).any unpivotable ||
      (oldAt head).any fun g => (here head).any (constSplit g)
  let withCmp := fun head (invs : List (Nat × Inv)) =>
    if flagsLiveAcross p p.size head then invs.map fun (h, inv) => (h, carryCmp (here head) inv) else invs
  (heads.flatMap fun head => withCmp head <|
    if driven head then
      ((dataCuts head).getD []).map (head, ·)
    else if loopHeads.contains head then
      let old := (cuts.zipIdx.filter (·.1.1 = head)).map fun ((_, inv), i) => (some i, inv)
      let arrived := (found.filter (·.1 = head)).map (·.2)
      let stable := fun (σ : AState) (g : Inv) =>
        subsumes σ g &&
        match checkedArrivals setup p [head] fuel true g.toState head with
        | none => false
        | some found => found.all fun (h', τ) =>
          h' != head || subsumesShape τ g || constSplit g τ ||
            (let w := widen limits true g τ
             !g.pivots.isEmpty && g.pivots.length < w.pivots.length && !lossy g τ w)
      (arrived.foldl (absorbAt limits stable) old).map fun e => (head, e.2)
    else
      match oldAt head, here head with
      | [], [] => []
      | [], first :: rest => (rest.foldl (absorbCase limits) [first.toInvBest false]).map (head, ·)
      | olds, arrived => (arrived.foldl (absorbCase limits) olds).map (head, ·), lossyHeads)

def entryArrivals (setup : Setup) (p : Program) (entry : Nat) (heads : List Nat) : List (Nat × AState) :=
  (arrivals setup p heads (walkFuel p) false (initial setup) entry).map fun (h, σ) => (h, σ.simplifyPinned)

def searchFrom (setup : Setup) (p : Program) (entry : Nat) (heads : List Nat)
    (fromEntry : List (Nat × AState)) (walks : Walks) :
    Nat → List (Nat × Inv) → List (Nat × Inv)
  | 0, cuts => cuts
  | rounds + 1, cuts =>
    let (walks, walked) := walkCuts setup p heads walks cuts
    let (next, lossy) := searchRound setup p heads fromEntry walked cuts
    if lossy.isEmpty then
      if next = cuts then cuts else searchFrom setup p entry heads fromEntry walks rounds next
    else
      let heads := heads.filter (!lossy.contains ·)
      searchFrom setup p entry heads (entryArrivals setup p entry heads) {} rounds
        (cuts.filter (!lossy.contains ·.1))

def searchWith (setup : Setup) (p : Program) (entry : Nat) (heads : List Nat) (rounds : Nat) : List (Nat × Inv) :=
  searchFrom setup p entry heads (entryArrivals setup p entry heads) {} rounds []

def search (setup : Setup) (p : Program) (entry : Nat) : List (Nat × Inv) :=
  searchWith setup p entry (backEdgeTargets p).eraseDups 16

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
  let dense := (List.range p.size).filter fun pc => pc % stride = 0 && !flagsLive p 64 pc
  (backEdgeTargets p ++ dense.filter fun pc => !(inside[pc]?.getD false)).eraseDups

def searchDense (setup : Setup) (p : Program) (entry stride : Nat) : List (Nat × Inv) :=
  let heads := (denseHeads p stride).filter fun pc => pc ≠ entry || (backEdgeTargets p).contains pc
  searchWith setup p entry heads (p.size + 16)

end ClamsCert
