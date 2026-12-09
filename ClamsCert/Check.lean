import ClamsCert.Lin
import ClamsArm.Semantics

namespace ClamsCert

open ClamsArm Clams

structure AState where
  regs : Nat → Option Lin
  sp : Option Lin
  slots : List (Int × Lin)

def AState.readX (σ : AState) (n : Nat) : Option Lin :=
  if n = 31 then some (Lin.ofConst 0) else if n < 31 then σ.regs n else none

def AState.readXorSp (σ : AState) (n : Nat) : Option Lin :=
  if n = 31 then σ.sp else if n < 31 then σ.regs n else none

def AState.writeX (σ : AState) (n : Nat) (v : Option Lin) : AState :=
  if n = 31 then σ else { σ with regs := fun k => if k = n then v else σ.regs k }

def AState.writeXorSp (σ : AState) (n : Nat) (v : Option Lin) : AState :=
  if n = 31 then { σ with sp := v } else { σ with regs := fun k => if k = n then v else σ.regs k }

structure Setup where
  contract : Contract
  reserve : Nat

def regionLengthOf : Term → Option Int
  | .imm n => some n
  | _ => none

def Setup.regionFits (kind : AccessKind) (addr : Lin) (width : Nat) (r : Region) : Bool :=
  r.kind.permits kind &&
  match regionLengthOf r.length, addr.offsetFrom (.sym r.name) with
  | some len, some offset => decide (0 ≤ offset) && decide (offset + width ≤ len)
  | _, _ => false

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

def Setup.accessOk (setup : Setup) (kind : AccessKind) (addr : Lin) (width : Nat)
    (spBefore spAfter : Option Lin) : Bool :=
  setup.stackFits addr width spBefore spAfter ||
  setup.contract.regions.any (Setup.regionFits kind addr width)

def Setup.accessOk? (setup : Setup) (kind : AccessKind) (addr : Option Lin) (width : Nat)
    (spBefore spAfter : Option Lin) : Bool :=
  match addr with
  | some a => setup.accessOk kind a width spBefore spAfter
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

def symLogical (σ : AState) (op : LogicalOp) (setFlags : Bool) (w : Width) (rn : Nat)
    (operand : Operand) : Option Lin :=
  match op, setFlags, w, operand with
  | .orr, false, .w64, .reg m shift amount =>
    if rn = 31 ∧ shift = .lsl ∧ amount = 0 then σ.readX m else none
  | _, _, _, _ => none

def isImm : Operand → Bool
  | .imm _ => true
  | .reg .. => false

def symStep (setup : Setup) (i : Instr) (σ : AState) : Option AState :=
  match i with
  | .addSub op setFlags w rd rn operand =>
    let v := symAddSub σ op w rn operand
    some (if isImm operand && !setFlags then σ.writeXorSp rd v else σ.writeX rd v)
  | .addSubCarry _ _ _ rd _ _ => some (σ.writeX rd none)
  | .logical op setFlags w rd rn operand =>
    let v := symLogical σ op setFlags w rn operand
    some (if isImm operand && !setFlags then σ.writeXorSp rd v else σ.writeX rd v)
  | .movz w rd value =>
    some (σ.writeX rd (match w with
      | .w64 => some (Lin.ofConst value)
      | .w32 => none))
  | .movk _ rd _ _ => some (σ.writeX rd none)
  | .condSel _ _ rd _ _ _ => some (σ.writeX rd none)
  | .condCmp .. => some σ
  | .mulAdd _ _ rd _ _ _ => some (σ.writeX rd none)
  | .mulHigh _ rd _ _ => some (σ.writeX rd none)
  | .shiftVar _ _ rd _ _ => some (σ.writeX rd none)
  | .extr _ rd _ _ _ => some (σ.writeX rd none)
  | .bitfield _ _ rd _ _ _ => some (σ.writeX rd none)
  | .load bytes signed w rt a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    if !writebackOverlaps a rt && setup.accessOk? .read e.address bytes σ.sp after.sp then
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
      if !writebackOverlaps a rt && setup.accessOk .write addr bytes σ.sp after.sp then
        some (after.afterStore setup.reserve addr bytes (σ.readX rt))
      else none
    | none => none
  | .loadPair w rt rt2 a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if !writebackOverlaps a rt && !writebackOverlaps a rt2 && rt != rt2 &&
          setup.accessOk .read addr w.bytes σ.sp after.sp &&
          setup.accessOk .read (addr.addConst w.bytes) w.bytes σ.sp after.sp then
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
          setup.accessOk .write addr w.bytes σ.sp after.sp &&
          setup.accessOk .write (addr.addConst w.bytes) w.bytes σ.sp after.sp then
        let stored := after.afterStore setup.reserve addr w.bytes (σ.readX rt)
        some (stored.afterStore setup.reserve (addr.addConst w.bytes) w.bytes (σ.readX rt2))
      else none
    | none => none
  | .nop => some σ
  | .branch _ | .branchCond .. | .compareBranch .. | .testBranch .. | .ret => none

def astep (setup : Setup) (i : Instr) (σ : AState) (pc : Nat) : Option (List (AState × Nat)) :=
  match i with
  | .branch target => some [(σ, target)]
  | .branchCond _ target => some [(σ, target), (σ, pc + 1)]
  | .compareBranch _ _ _ target => some [(σ, target), (σ, pc + 1)]
  | .testBranch _ _ _ target => some [(σ, target), (σ, pc + 1)]
  | _ => (symStep setup i σ).map fun σ' => [(σ', pc + 1)]

structure Inv where
  regs : List (Nat × Lin)
  sp : Option Lin
  slots : List (Int × Lin)
  deriving DecidableEq, Repr

def Inv.toState (inv : Inv) : AState where
  regs k := (inv.regs.find? (·.1 = k)).map (·.2)
  sp := inv.sp
  slots := inv.slots

def subsumes (σ inv : AState) : Bool :=
  (List.range 31).all (fun k => match inv.regs k with
    | some l => σ.regs k == some l
    | none => true) &&
  (match inv.sp with
    | some l => σ.sp == some l
    | none => true) &&
  inv.slots.all (· ∈ σ.slots)

def cutAt (cuts : List (Nat × Inv)) (pc : Nat) : Option AState :=
  (cuts.find? (·.1 = pc)).map (·.2.toState)

def returnsOk (setup : Setup) (σ : AState) : Bool :=
  setup.contract.returnConditions.isEmpty &&
  (List.range 11).all fun j => σ.regs (19 + j) == some (Lin.atom (.entryReg (19 + j)))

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
        if i = .ret then returnsOk setup σ
        else
          match astep setup i σ pc with
          | none => false
          | some next => next.all fun q => walk setup p cuts fuel false q.1 q.2

def entryValue (c : Contract) (k : Nat) : Lin :=
  match lastBinding c.entry (.reg s!"x{k}") with
  | some (.sym name) => Lin.atom (.sym name)
  | _ => Lin.atom (.entryReg k)

def initial (c : Contract) : AState where
  regs k := if k < 31 then some (entryValue c k) else none
  sp := some (Lin.atom .entrySp)
  slots := []

def check (setup : Setup) (p : Program) (entry : Nat) (cuts : List (Nat × Inv)) : Bool :=
  decide (setup.contract.isa = .aarch64) && setup.contract.pointerElements.isEmpty &&
  walk setup p cuts (p.size + 1) false (initial setup.contract) entry &&
  cuts.all fun q => walk setup p cuts (p.size + 1) true q.2.toState q.1

end ClamsCert
