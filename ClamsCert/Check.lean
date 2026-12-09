import ClamsCert.Facts
import ClamsArm.Semantics

namespace ClamsCert

open ClamsArm Clams

structure AState where
  regs : Nat → Option Lin
  sp : Option Lin
  slots : List (Int × Lin)
  facts : List Lin
  cmp : Option (Lin × Lin)
  bound : Nat → Option Nat

def AState.readX (σ : AState) (n : Nat) : Option Lin :=
  if n = 31 then some (Lin.ofConst 0) else if n < 31 then σ.regs n else none

def AState.readXorSp (σ : AState) (n : Nat) : Option Lin :=
  if n = 31 then σ.sp else if n < 31 then σ.regs n else none

def AState.writeX (σ : AState) (n : Nat) (v : Option Lin) : AState :=
  if n = 31 then σ
  else { σ with regs := fun k => if k = n then v else σ.regs k,
                bound := fun k => if k = n then none else σ.bound k }

def AState.writeXorSp (σ : AState) (n : Nat) (v : Option Lin) : AState :=
  if n = 31 then { σ with sp := v }
  else { σ with regs := fun k => if k = n then v else σ.regs k,
                bound := fun k => if k = n then none else σ.bound k }

def AState.withCmp (σ : AState) (c : Option (Lin × Lin)) : AState := { σ with cmp := c }

def AState.assume (σ : AState) (fs : List Lin) : AState := { σ with facts := fs ++ σ.facts }

def AState.inRange (σ : AState) (l : Lin) : Bool :=
  entails σ.facts l && entails σ.facts ((Lin.ofConst (wordModulus - 1)).sub l)

structure Setup where
  contract : Contract
  reserve : Nat
  dataSize : Nat

def termLin : Term → Option Lin
  | .imm n => some (Lin.ofConst n)
  | .sym s => some (Lin.atom (.sym s))
  | .bin .add l r => do pure ((← termLin l).add (← termLin r))
  | .bin .sub l r => do pure ((← termLin l).sub (← termLin r))
  | .bin .mul l r => do
    let a ← termLin l
    let b ← termLin r
    match b.constant? with
    | some c => pure (a.scale c)
    | none =>
      match a.constant? with
      | some c => pure (b.scale c)
      | none => none
  | .bin .div l (.imm d) => do
    let a ← termLin l
    let x ← a.asAtom?
    if 0 < d then pure (Lin.atom (.quot x d.toNat)) else none
  | _ => none

def cmpFacts (c : Cmp) : List Lin :=
  match termLin c.left, termLin c.right with
  | some a, some b =>
    match c.rel with
    | .ge => [a.sub b]
    | .le => [b.sub a]
    | .gt => [(a.sub b).addConst (-1)]
    | .lt => [(b.sub a).addConst (-1)]
    | .eq => [a.sub b, b.sub a]
    | .ne => []
  | _, _ => []

def regionFacts (r : Region) : List Lin :=
  Lin.atom (.sym r.name) :: r.length.symbols.map (fun s => Lin.atom (.sym s)) ++
  match termLin r.length with
  | some len =>
    [(Lin.ofConst largestObjectBytes).sub len,
     ((Lin.ofConst (wordModulus - 1)).sub (Lin.atom (.sym r.name))).sub len]
  | none => []

def contractFacts (c : Contract) : List Lin :=
  c.regions.flatMap regionFacts ++ c.invariants.flatMap cmpFacts

def regionFits (facts : List Lin) (kind : AccessKind) (addr : Lin) (width : Nat) (r : Region) :
    Bool :=
  r.kind.permits kind &&
  match termLin r.length with
  | none => false
  | some len =>
    match len.constant?, addr.offsetFrom (.sym r.name) with
    | some n, some offset => decide (0 ≤ offset) && decide (offset + width ≤ n)
    | _, _ =>
      let offset := addr.sub (Lin.atom (.sym r.name))
      entails facts offset && entails facts ((len.sub offset).addConst (-(width : Int)))

def Setup.stackFits (setup : Setup) (addr : Lin) (width : Nat) (spBefore spAfter : Option Lin) :
    Bool :=
  match addr.offsetFrom .entrySp, spBefore.bind (·.offsetFrom .entrySp),
      spAfter.bind (·.offsetFrom .entrySp) with
  | some offset, some before, some after =>
    decide (-(setup.reserve : Int) ≤ offset) &&
    decide (offset + width ≤ setup.contract.stackArgumentBytes) &&
    decide (before ≤ 0) && decide (after ≤ 0) &&
    decide (-(setup.reserve : Int) ≤ before) && decide (-(setup.reserve : Int) ≤ after) &&
    decide (min before after - setup.contract.redZone ≤ offset)
  | _, _, _ => false

def Setup.dataFits (setup : Setup) (kind : AccessKind) (addr : Lin) (width : Nat) : Bool :=
  RegionKind.read.permits kind &&
  match addr.offsetFrom .dataBase with
  | some offset => decide (0 ≤ offset) && decide (offset + width ≤ setup.dataSize)
  | none => false

def Setup.accessOk (setup : Setup) (facts : List Lin) (kind : AccessKind) (addr : Lin)
    (width : Nat) (spBefore spAfter : Option Lin) : Bool :=
  setup.stackFits addr width spBefore spAfter ||
  setup.contract.regions.any (regionFits facts kind addr width) ||
  setup.dataFits kind addr width

def Setup.accessOk? (setup : Setup) (facts : List Lin) (kind : AccessKind) (addr : Option Lin)
    (width : Nat) (spBefore spAfter : Option Lin) : Bool :=
  match addr with
  | some a => setup.accessOk facts kind a width spBefore spAfter
  | none => false

def offsetLin : Offset → Option Lin
  | .imm value => some (Lin.ofConst value)
  | .reg .. => none

def addOpt : Option Lin → Option Lin → Option Lin
  | some b, some o => some (b.add o)
  | _, _ => none

structure SEffective where
  address : Option Lin
  writeback : Option (Option Lin)

def AState.effective (σ : AState) (a : Address) : SEffective :=
  let base := σ.readXorSp a.base
  let sum := addOpt base (offsetLin a.offset)
  match a.index with
  | .offset => ⟨sum, none⟩
  | .pre => ⟨sum, some sum⟩
  | .post => ⟨base, some sum⟩

def AState.applyWriteback (σ : AState) (a : Address) (e : SEffective) : AState :=
  match e.writeback with
  | none => σ
  | some v => σ.writeXorSp a.base v

def forgetOverlapping (slots : List (Int × Lin)) (offset : Int) (width : Nat) :
    List (Int × Lin) :=
  slots.filter fun p => decide (offset + width ≤ p.1) || decide (p.1 + 8 ≤ offset)

def freshSlot (reserve : Nat) (offset : Int) (width : Nat) : Option Lin → List (Int × Lin)
  | some v =>
    if width = 8 ∧ -(reserve : Int) ≤ offset ∧ offset + 8 ≤ 0 then [(offset, v)] else []
  | none => []

def AState.afterStore (σ : AState) (reserve : Nat) (addr : Lin) (width : Nat)
    (value : Option Lin) : AState :=
  match addr.offsetFrom .entrySp with
  | none => σ
  | some offset =>
    { σ with slots := freshSlot reserve offset width value ++ forgetOverlapping σ.slots offset width }

def AState.loaded (σ : AState) (addr : Lin) (width : Nat) : Option Lin :=
  if width = 8 then
    match addr.offsetFrom .entrySp with
    | some offset => (σ.slots.find? (·.1 = offset)).map (·.2)
    | none => none
  else none

def precise (op : AddSubOp) (left right : Lin) : Lin :=
  match op with
  | .add => left.add right
  | .sub => left.sub right

def symAddSub (σ : AState) (op : AddSubOp) (w : Width) (rn : Nat) (operand : Operand) :
    Option Lin :=
  match w, operand with
  | .w64, .imm v => (σ.readXorSp rn).map fun l => precise op l (Lin.ofConst v)
  | .w64, .reg m shift amount =>
    if shift = .lsl ∧ amount = 0 then
      match σ.readX rn, σ.readX m with
      | some l, some r => some (precise op l r)
      | _, _ => none
    else none
  | .w32, _ => none

def rangedAtom (σ : AState) (n : Nat) : Option Atom :=
  match σ.readX n with
  | some l =>
    match l.asAtom? with
    | some a => if σ.inRange l then some a else none
    | none => none
  | none => none

def symLogical (σ : AState) (op : LogicalOp) (setFlags : Bool) (w : Width) (rn : Nat)
    (operand : Operand) : Option Lin :=
  match op, setFlags, w, operand with
  | .orr, false, .w64, .reg m shift amount =>
    if rn = 31 ∧ shift = .lsl ∧ amount = 0 then σ.readX m
    else if rn = 31 ∧ shift = .lsr ∧ 0 < amount ∧ amount < 64 then
      (rangedAtom σ m).map fun a => Lin.atom (.quot a (2 ^ amount))
    else none
  | .eor, false, _, .reg m .lsl 0 => if rn = m then some (Lin.ofConst 0) else none
  | .and, false, .w64, .imm mask =>
    match (List.range 64).find? (fun k => 2 ^ k = mask + 1) with
    | some k =>
      (rangedAtom σ rn).map fun a =>
        (Lin.atom a).sub ((Lin.atom (.quot a (2 ^ k))).scale (2 ^ k : Nat))
    | none => none
  | _, _, _, _ => none

def trackedCmp (σ : AState) (op : AddSubOp) (w : Width) (rn : Nat) (operand : Operand) :
    Option (Lin × Lin) :=
  match op, w, operand with
  | .sub, .w64, .imm v => (σ.readXorSp rn).map fun l => (l, Lin.ofConst v)
  | .sub, .w64, .reg m shift amount =>
    if shift = .lsl ∧ amount = 0 then
      match σ.readX rn, σ.readX m with
      | some l, some r => some (l, r)
      | _, _ => none
    else none
  | _, _, _ => none

def pageTarget (σ : AState) (rn : Nat) (offset : Int) : Option Lin :=
  match σ.readXorSp rn with
  | some l => if l.offsetFrom (.dataPage offset) = some 0 then some (Lin.atomPlus .dataBase offset) else none
  | none => none

def isImm : Operand → Bool
  | .imm _ => true
  | .reg .. => false

def symStep (setup : Setup) (i : Instr) (σ : AState) : Option AState :=
  match i with
  | .addSub op setFlags w rd rn operand =>
    let v := symAddSub σ op w rn operand
    let σ' := if isImm operand && !setFlags then σ.writeXorSp rd v else σ.writeX rd v
    some (if setFlags then σ'.withCmp (trackedCmp σ op w rn operand) else σ')
  | .addSubCarry _ setFlags _ rd _ _ =>
    some (if setFlags then (σ.writeX rd none).withCmp none else σ.writeX rd none)
  | .logical op setFlags w rd rn operand =>
    let v := symLogical σ op setFlags w rn operand
    let σ' := if isImm operand && !setFlags then σ.writeXorSp rd v else σ.writeX rd v
    some (if setFlags then σ'.withCmp none else σ')
  | .movz w rd value =>
    some (σ.writeX rd (match w with
      | .w64 => some (Lin.ofConst value)
      | .w32 => none))
  | .movk _ rd _ _ => some (σ.writeX rd none)
  | .condSel op _ rd rn rm _ =>
    let σ' := σ.writeX rd none
    some (if op = .csinc ∧ rn = 31 ∧ rm = 31 ∧ rd < 31 then
      { σ' with bound := fun k => if k = rd then some 1 else σ'.bound k } else σ')
  | .condCmp .. => some (σ.withCmp none)
  | .mulAdd _ _ rd _ _ _ => some (σ.writeX rd none)
  | .mulHigh _ rd _ _ => some (σ.writeX rd none)
  | .reverseBytes _ _ rd _ | .reverseBits _ rd _ | .countLeadingZeros _ rd _ =>
    some (σ.writeX rd none)
  | .shiftVar _ _ rd _ _ => some (σ.writeX rd none)
  | .extr _ rd _ _ _ => some (σ.writeX rd none)
  | .bitfield _ _ rd _ _ _ => some (σ.writeX rd none)
  | .load bytes signed w rt a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    if !writebackOverlaps a rt && setup.accessOk? σ.facts .read e.address bytes σ.sp after.sp then
      let value := match signed, w, e.address with
        | false, .w64, some addr => σ.loaded addr bytes
        | _, _, _ => none
      some (after.writeX rt value)
    else none
  | .store bytes rt a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if !writebackOverlaps a rt && setup.accessOk σ.facts .write addr bytes σ.sp after.sp then
        some (after.afterStore setup.reserve addr bytes (σ.readX rt))
      else none
    | none => none
  | .loadPair w rt rt2 a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if !writebackOverlaps a rt && !writebackOverlaps a rt2 && rt != rt2 &&
          setup.accessOk σ.facts .read addr w.bytes σ.sp after.sp &&
          setup.accessOk σ.facts .read (addr.addConst w.bytes) w.bytes σ.sp after.sp then
        let first := match w with
          | .w64 => σ.loaded addr 8
          | .w32 => none
        let second := match w with
          | .w64 => σ.loaded (addr.addConst 8) 8
          | .w32 => none
        some ((after.writeX rt first).writeX rt2 second)
      else none
    | none => none
  | .storePair w rt rt2 a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if !writebackOverlaps a rt && !writebackOverlaps a rt2 &&
          setup.accessOk σ.facts .write addr w.bytes σ.sp after.sp &&
          setup.accessOk σ.facts .write (addr.addConst w.bytes) w.bytes σ.sp after.sp then
        let stored := after.afterStore setup.reserve addr w.bytes (σ.readX rt)
        some (stored.afterStore setup.reserve (addr.addConst w.bytes) w.bytes (σ.readX rt2))
      else none
    | none => none
  | .adrp rd offset => some (σ.writeX rd (some (Lin.atom (.dataPage offset))))
  | .addPageOffset rd rn offset => some (σ.writeXorSp rd (pageTarget σ rn offset))
  | .nop => some σ
  | .branch _ | .branchCond .. | .compareBranch .. | .testBranch .. | .ret | .call _
  | .unknown _ => none

def zeroFacts (l : Lin) : List Lin := [l, l.scale (-1)]

def nonzeroFacts (l : Lin) : List Lin := [l.addConst (-1)]

def branchFacts (σ : AState) (nonzero : Bool) (w : Width) (rt : Nat) : List Lin × List Lin :=
  match w, σ.readX rt with
  | .w64, some l =>
    if σ.inRange l then
      if nonzero then (nonzeroFacts l, zeroFacts l) else (zeroFacts l, nonzeroFacts l)
    else ([], [])
  | _, _ => ([], [])

def condFacts (σ : AState) (a b : Lin) : Cond → List Lin
  | .eq => [a.sub b, b.sub a]
  | .ne =>
    if entails σ.facts (a.sub b) then [(a.sub b).addConst (-1)]
    else if entails σ.facts (b.sub a) then [(b.sub a).addConst (-1)]
    else []
  | .cs => [a.sub b]
  | .cc => [(b.sub a).addConst (-1)]
  | .hi => [(a.sub b).addConst (-1)]
  | .ls => [b.sub a]
  | _ => []

def oppositeCond : Cond → Cond
  | .eq => .ne | .ne => .eq | .cs => .cc | .cc => .cs | .hi => .ls | .ls => .hi
  | _ => .al

def cmpBranchFacts (σ : AState) (c : Cond) : List Lin × List Lin :=
  match σ.cmp with
  | some (a, b) =>
    if σ.inRange a && σ.inRange b then (condFacts σ a b c, condFacts σ a b (oppositeCond c))
    else ([], [])
  | none => ([], [])

def astep (setup : Setup) (i : Instr) (σ : AState) (pc : Nat) : Option (List (AState × Nat)) :=
  match i with
  | .branch target => some [(σ, target)]
  | .branchCond c target =>
    let fs := cmpBranchFacts σ c
    some [(σ.assume fs.1, target), (σ.assume fs.2, pc + 1)]
  | .compareBranch nonzero w rt target =>
    let fs := branchFacts σ nonzero w rt
    some [(σ.assume fs.1, target), (σ.assume fs.2, pc + 1)]
  | .testBranch _ _ _ target => some [(σ, target), (σ, pc + 1)]
  | .call target => some [(σ.writeX 30 (some (Lin.atomPlus .codeBase (4 * (pc + 1)))), target)]
  | _ => (symStep setup i σ).map fun σ' => [(σ', pc + 1)]

structure Inv where
  regs : List (Nat × Lin)
  sp : Option Lin
  slots : List (Int × Lin)
  pivots : List Nat
  facts : List Lin
  deriving DecidableEq, Repr

def Inv.toState (inv : Inv) : AState where
  regs k := (inv.regs.find? (·.1 = k)).map (·.2)
  sp := inv.sp
  slots := inv.slots
  facts := inv.facts
  cmp := none
  bound _ := none

def instOf (σ : AState) (pivots : List Nat) : Option (List Lin) :=
  pivots.mapM fun r => if r < 31 then σ.regs r else none

def agrees (inst : List Lin) (l : Lin) (m : Option Lin) : Bool :=
  match l.subst inst, m with
  | some l', some m' => l'.eqv m'
  | _, _ => false

def subsumes (σ : AState) (inv : Inv) : Bool :=
  match instOf σ inv.pivots with
  | none => false
  | some inst =>
    (List.range 31).all (fun k => match inv.toState.regs k with
      | some l => agrees inst l (σ.regs k)
      | none => true) &&
    (match inv.sp with
      | some l => agrees inst l σ.sp
      | none => true) &&
    inv.slots.all (fun q => match q.2.subst inst with
      | some l' => σ.slots.any fun p => p.1 == q.1 && l'.eqv p.2
      | none => false) &&
    inv.facts.all (fun f => match f.subst inst with
      | some f' => entails σ.facts f'
      | none => false)

def cutAt (cuts : List (Nat × Inv)) (pc : Nat) : Option Inv :=
  (cuts.find? (·.1 = pc)).map (·.2)

def seenAs (view : ReturnView) (v : Int) : Option Int :=
  match view with
  | .whole => some v
  | .unsigned bits => some (v % 2 ^ bits)
  | .signed _ => none

def x0Within (σ : AState) (view : ReturnView) (lo hi : Int) : Bool :=
  (match σ.bound 0, view with
    | some c, .whole => decide (lo ≤ 0) && decide ((c : Int) ≤ hi)
    | some c, .unsigned _ => decide (lo ≤ 0) && decide ((c : Int) ≤ hi)
    | _, _ => false) ||
  (match (σ.regs 0).bind Lin.constant? with
    | some c =>
      decide (0 ≤ c) && decide (c < wordModulus) &&
      match seenAs view c with
      | some v => decide (lo ≤ v) && decide (v ≤ hi)
      | none => false
    | none => false)

def returnConditionOk (σ : AState) (r : ReturnCondition) : Bool :=
  r.allowed.any fun bounds =>
    match bounds with
    | (.imm lo, .imm hi) => x0Within σ r.view lo hi
    | _ => false

def returnsOk (setup : Setup) (σ : AState) : Bool :=
  setup.contract.returnConditions.all (returnConditionOk σ) &&
  (List.range 11).all fun j => σ.regs (19 + j) == some (Lin.atom (.entryReg (19 + j)))

def returnPc (p : Program) (σ : AState) : Option Nat :=
  match σ.readX 30 with
  | some l =>
    match l.offsetFrom .codeBase with
    | some c =>
      if 0 ≤ c ∧ c < wordModulus ∧ c % 4 = 0 ∧ c / 4 < p.size then some (c / 4).toNat else none
    | none => none
  | none => none

def returnsToCaller (σ : AState) : Bool :=
  match σ.readX 30 with
  | some l => l.offsetFrom (.entryReg 30) == some 0
  | none => false

def walk (setup : Setup) (p : Program) (cuts : List (Nat × Inv)) :
    Nat → Bool → AState → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, start, σ, pc =>
    match (if start then none else cutAt cuts pc) with
    | some inv => subsumes σ inv
    | none =>
      match p[pc]? with
      | none => false
      | some i =>
        if i = .ret then
          match returnPc p σ with
          | some k => walk setup p cuts fuel false σ k
          | none => returnsToCaller σ && returnsOk setup σ
        else
          match astep setup i σ pc with
          | none => false
          | some next => next.all fun q => walk setup p cuts fuel false q.1 q.2

def entryValue (c : Contract) (k : Nat) : Lin :=
  match lastBinding c.entry (.reg s!"x{k}") with
  | some t => (termLin t).getD (Lin.atom (.entryReg k))
  | none => Lin.atom (.entryReg k)

def initial (c : Contract) : AState where
  regs k := if k < 31 then some (entryValue c k) else none
  sp := some (Lin.atom .entrySp)
  slots := []
  facts := contractFacts c
  cmp := none
  bound _ := none

def check (setup : Setup) (p : Program) (entry : Nat) (cuts : List (Nat × Inv)) : Bool :=
  decide (setup.contract.isa = .aarch64) && setup.contract.pointerElements.isEmpty &&
  walk setup p cuts (p.size + 1) false (initial setup.contract) entry &&
  cuts.all fun q => walk setup p cuts (p.size + 1) true q.2.toState q.1

end ClamsCert
