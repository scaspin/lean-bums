import ClamsCert.Facts
import ClamsArm.Semantics

namespace ClamsCert

open ClamsArm Clams

inductive Tracked where
  | sub (w : Width) (a b : Lin)
  | test (w : Width) (r : Lin)
  deriving DecidableEq, Repr

structure MemCell where
  addr : Lin
  width : Nat
  value : Lin
  deriving DecidableEq, Repr

structure AState where
  regs : Nat → Option Lin
  sp : Option Lin
  slots : List (Int × Lin)
  facts : List Lin
  cmp : Option Tracked
  bound : Nat → Option Nat
  low : Nat → Option Lin
  cells : List MemCell

def AState.readX (σ : AState) (n : Nat) : Option Lin :=
  if n = 31 then some (Lin.ofConst 0) else if n < 31 then σ.regs n else none

def AState.readXorSp (σ : AState) (n : Nat) : Option Lin :=
  if n = 31 then σ.sp else if n < 31 then σ.regs n else none

def wrapConst (c : Int) : Int :=
  let r := c % wordModulus
  if 2 ^ 63 ≤ r then r - wordModulus else r

def Lin.wrap (l : Lin) : Lin := ⟨wrapConst l.const, l.terms⟩

def AState.writeX (σ : AState) (n : Nat) (v : Option Lin) : AState :=
  if n = 31 then σ
  else { σ with regs := fun k => if k = n then v.map Lin.wrap else σ.regs k,
                bound := fun k => if k = n then none else σ.bound k,
                low := fun k => if k = n then none else σ.low k }

def AState.writeXorSp (σ : AState) (n : Nat) (v : Option Lin) : AState :=
  if n = 31 then { σ with sp := v.map Lin.wrap }
  else { σ with regs := fun k => if k = n then v.map Lin.wrap else σ.regs k,
                bound := fun k => if k = n then none else σ.bound k,
                low := fun k => if k = n then none else σ.low k }

def AState.withCmp (σ : AState) (c : Option Tracked) : AState := { σ with cmp := c }

def AState.assume (σ : AState) (fs : List Lin) : AState := { σ with facts := fs ++ σ.facts }

def AState.inRange (σ : AState) (l : Lin) : Bool :=
  entails σ.facts l && entails σ.facts ((Lin.ofConst (wordModulus - 1)).sub l)

def AState.below (σ : AState) (bound : Int) (l : Lin) : Bool :=
  entails σ.facts l && entails σ.facts ((Lin.ofConst (bound - 1)).sub l)

def AState.inWidth (σ : AState) (w : Width) (l : Lin) : Bool :=
  match w with
  | .w64 => σ.inRange l
  | .w32 => σ.below (2 ^ 32) l

def AState.read32 (σ : AState) (n : Nat) : Option Lin :=
  if n = 31 then some (Lin.ofConst 0)
  else if n < 31 then
    match σ.regs n with
    | some l => some l
    | none => σ.low n
  else none

def AState.write32 (σ : AState) (n : Nat) : Option Lin → AState
  | none => σ.writeX n none
  | some l =>
    let σ' := σ.writeX n (if σ.below (2 ^ 32) l then some l else none)
    if n < 31 then
      { σ' with low := fun k => if k = n then some l else σ'.low k,
                bound := fun k => if k = n then some (2 ^ 32 - 1) else σ'.bound k }
    else σ'

def AState.promote (σ : AState) : AState :=
  let found := (List.range 31).filterMap fun k =>
    match σ.regs k, σ.low k, σ.bound k with
    | none, some l, some c => if decide (c < 2 ^ 32) && σ.below (2 ^ 32) l then some (k, l) else none
    | _, _, _ => none
  if found.isEmpty then σ
  else { σ with regs := fun k => match found.find? (·.1 = k) with
    | some q => some q.2
    | none => σ.regs k }

structure Setup where
  contract : Contract
  reserve : Nat
  dataSize : Nat
  image : List UInt8
  dataAlign : Nat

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
  | .bin .mod l (.imm d) => do
    let a ← termLin l
    let x ← a.asAtom?
    if 0 < d then pure (a.sub ((Lin.atom (.quot x d.toNat)).scale d)) else none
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

def baseFacts (c : Contract) : List Lin :=
  c.regions.flatMap regionFacts ++ c.invariants.flatMap cmpFacts

def mappedFacts (c : Contract) (known : List Lin) : List Lin :=
  c.regions.filterMap fun r =>
    match termLin r.length with
    | some len =>
      if entails known (len.addConst (-1)) then
        some ((Lin.atom (.sym r.name)).addConst (-lowestMappedAddress))
      else none
    | none => none

def contractFacts (c : Contract) : List Lin :=
  baseFacts c ++ mappedFacts c (baseFacts c)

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

@[irreducible] def Setup.stackRangeFits (setup : Setup) (facts : List Lin) (addr : Lin) (width : Nat)
    (spBefore spAfter : Option Lin) : Bool :=
  let d := (addr.sub (Lin.atom .entrySp)).norm
  match spBefore.bind (·.offsetFrom .entrySp), spAfter.bind (·.offsetFrom .entrySp) with
  | some before, some after =>
    decide (addr.norm.coeff .entrySp = 1) &&
    entails facts (d.addConst setup.reserve) &&
    entails facts ((Lin.ofConst (setup.contract.stackArgumentBytes - width)).sub d) &&
    decide (before ≤ 0) && decide (after ≤ 0) &&
    decide (-(setup.reserve : Int) ≤ before) && decide (-(setup.reserve : Int) ≤ after) &&
    entails facts (d.addConst (setup.contract.redZone - min before after))
  | _, _ => false

@[irreducible] def Setup.stackSymFits (setup : Setup) (facts : List Lin) (addr : Lin) (width : Nat)
    (spBefore spAfter : Option Lin) : Bool :=
  match spBefore, spAfter with
  | some lb, some la =>
    let d := (addr.sub (Lin.atom .entrySp)).norm
    let db := (lb.sub (Lin.atom .entrySp)).norm
    let da := (la.sub (Lin.atom .entrySp)).norm
    decide (addr.norm.coeff .entrySp = 1) &&
    entails facts (d.addConst setup.reserve) &&
    entails facts ((Lin.ofConst (setup.contract.stackArgumentBytes - width)).sub d) &&
    entails facts (db.scale (-1)) && (da == db || entails facts (da.scale (-1))) &&
    entails facts (db.addConst setup.reserve) && (da == db || entails facts (da.addConst setup.reserve)) &&
    entails facts ((d.sub db).addConst setup.contract.redZone) &&
    (da == db || entails facts ((d.sub da).addConst setup.contract.redZone))
  | _, _ => false

def Setup.dataFits (setup : Setup) (kind : AccessKind) (addr : Lin) (width : Nat) : Bool :=
  RegionKind.read.permits kind &&
  match addr.offsetFrom .dataBase with
  | some offset => decide (0 ≤ offset) && decide (offset + width ≤ setup.dataSize)
  | none => false

def imageWord (image : List UInt8) (offset : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (image.getD offset 0).toNat + 256 * imageWord image (offset + 1) k

def Setup.imageAt (setup : Setup) (addr : Lin) (bytes : Nat) : Option Lin :=
  match addr.offsetFrom .dataBase with
  | some offset =>
    if 0 ≤ offset ∧ offset + bytes ≤ setup.image.length then
      some (Lin.ofConst (imageWord setup.image offset.toNat bytes))
    else none
  | none => none

def Setup.accessOk (setup : Setup) (facts : List Lin) (kind : AccessKind) (addr : Lin)
    (width : Nat) (spBefore spAfter : Option Lin) : Bool :=
  (setup.stackFits addr width spBefore spAfter ||
    (setup.stackRangeFits facts addr width spBefore spAfter ||
      setup.stackSymFits facts addr width spBefore spAfter)) ||
  (let named := fun (r : Region) => addr.norm.coeff (.sym r.name) != 0
   (setup.contract.regions.filter named ++ setup.contract.regions.filter (!named ·)).any
     (regionFits facts kind addr width)) ||
  setup.dataFits kind addr width

def Setup.accessOk? (setup : Setup) (facts : List Lin) (kind : AccessKind) (addr : Option Lin)
    (width : Nat) (spBefore spAfter : Option Lin) : Bool :=
  match addr with
  | some a => setup.accessOk facts kind a width spBefore spAfter
  | none => false

def AState.offsetLin (σ : AState) : Offset → Option Lin
  | .imm value => some (Lin.ofConst value)
  | .reg index amount => (σ.readX index).map (·.scale (2 ^ amount))

def addOpt : Option Lin → Option Lin → Option Lin
  | some b, some o => some (b.add o)
  | _, _ => none

def subOpt : Option Lin → Option Lin → Option Lin
  | some b, some o => some (b.sub o)
  | _, _ => none

structure SEffective where
  address : Option Lin
  writeback : Option (Option Lin)

def AState.effective (σ : AState) (a : Address) : SEffective :=
  let base := σ.readXorSp a.base
  let sum := addOpt base (σ.offsetLin a.offset)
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

def inRegion (facts : List Lin) (r : Region) (addr : Lin) (width : Nat) : Bool :=
  match termLin r.length with
  | some len =>
    let offset := addr.sub (Lin.atom (.sym r.name))
    entails facts offset && entails facts ((len.sub offset).addConst (-(width : Int)))
  | none => false

def Setup.storeHosts (setup : Setup) (facts : List Lin) (addr : Lin) (width : Nat) : List Region :=
  setup.contract.regions.filter fun r => r.kind != .read && inRegion facts r addr width

def Setup.keepsCell (setup : Setup) (facts : List Lin) (addr : Lin) (width : Nat)
    (hosts : List Region) (c : MemCell) : Bool :=
  let apart := fun (_ : Unit) => (hosts.any fun _ => true) &&
    (entails facts ((c.addr.sub addr).addConst (-(width : Int))) ||
     entails facts ((addr.sub c.addr).addConst (-(c.width : Int))))
  let named := fun (s : Region) => c.addr.norm.coeff (.sym s.name) != 0
  let separate := fun (_ : Unit) => hosts.any fun r =>
    (setup.contract.regions.filter named ++ setup.contract.regions.filter (!named ·)).any fun s =>
      s.name != r.name && inRegion facts s c.addr c.width
  decide (0 < width) && decide (0 < c.width) &&
  (((c.addr.sub addr).norm.constant?.isSome && apart ()) || separate () || apart ())

def AState.keptCells (σ : AState) (setup : Setup) (addr : Lin) (width : Nat) : List MemCell :=
  match σ.cells with
  | [] => []
  | cells => cells.filter (setup.keepsCell σ.facts addr width (setup.storeHosts σ.facts addr width))

def AState.afterStore (σ : AState) (setup : Setup) (addr : Lin) (width : Nat)
    (value : Option Lin) : AState :=
  match addr.offsetFrom .entrySp with
  | none =>
    if addr.norm.coeff .entrySp = 0 then { σ with cells := σ.keptCells setup addr width }
    else { σ with cells := σ.keptCells setup addr width, slots := [] }
  | some offset =>
    { σ with slots := freshSlot setup.reserve offset width value ++ forgetOverlapping σ.slots offset width,
             cells := if -(setup.reserve : Int) ≤ offset ∧ offset + width ≤ 0 then σ.cells else [] }

def AState.loaded (σ : AState) (addr : Lin) (width : Nat) : Option Lin :=
  if width = 8 then
    match addr.offsetFrom .entrySp with
    | some offset => (σ.slots.find? (·.1 = offset)).map (·.2)
    | none => none
  else none

def AState.cellAt (σ : AState) (addr : Lin) (width : Nat) : Option Lin :=
  (σ.cells.find? fun c => c.addr.eqv addr && c.width == width).map (·.value)

def AState.loadCell (σ : AState) (rt : Nat) (addr : Lin) (width : Nat) : AState :=
  match σ.cellAt addr width with
  | some v =>
    if width = 4 then σ.write32 rt (some v)
    else σ.writeX rt (if σ.below (2 ^ (8 * width)) v then some v else none)
  | none => σ.writeX rt none

def Lin.divExact (l : Lin) (c : Int) : Option Lin :=
  if c ≠ 0 && l.const % c == 0 && l.terms.all (fun q => q.2 % c == 0) then
    some ⟨l.const / c, l.terms.map fun q => (q.1, q.2 / c)⟩
  else none

def rangedAtom (σ : AState) (n : Nat) : Option Atom :=
  match σ.readX n with
  | some l =>
    match l.asAtom? with
    | some a => if σ.inRange l then some a else none
    | none => none
  | none => none

def lsrValue (σ : AState) (m amount : Nat) : Option Lin :=
  match σ.readX m with
  | some l =>
    if σ.inRange l then
      match l.norm.constant? with
      | some c => some (Lin.ofConst (c / 2 ^ amount))
      | none =>
        match l.norm.divExact (2 ^ amount) with
        | some q => some q
        | none => l.asAtom?.map fun a => Lin.atom (.quot a (2 ^ amount))
    else none
  | none => none

def precise (op : AddSubOp) (left right : Lin) : Lin :=
  match op with
  | .add => left.add right
  | .sub => left.sub right

def symAddSub (σ : AState) (op : AddSubOp) (w : Width) (rn : Nat) (operand : Operand) :
    Option Lin :=
  match w, operand with
  | .w64, .imm v => (σ.readXorSp rn).map fun l => precise op l (Lin.ofConst v)
  | .w64, .reg m shift amount =>
    if shift = .lsl ∧ amount < 64 then
      match σ.readX rn, σ.readX m with
      | some l, some r => some (precise op l (r.scale (2 ^ amount)))
      | _, _ => none
    else if shift = .lsr ∧ 0 < amount ∧ amount < 64 then
      match σ.readX rn, lsrValue σ m amount with
      | some l, some r => some (precise op l r)
      | _, _ => none
    else none
  | .w32, .imm v => if rn = 31 then none else (σ.read32 rn).map fun l => precise op l (Lin.ofConst v)
  | .w32, .reg m shift amount =>
    if shift = .lsl ∧ amount = 0 then
      match σ.read32 rn, σ.read32 m with
      | some l, some r => some (precise op l r)
      | _, _ => none
    else none

def alignFact (k : Nat) : Lin := ((Lin.atom (.quot .dataBase (2 ^ k))).scale (2 ^ k : Nat)).sub (Lin.atom .dataBase)

def atomAlignFact (a : Atom) (k : Nat) : Lin :=
  ((Lin.atom (.quot a (2 ^ k))).scale (2 ^ k : Nat)).sub (Lin.atom a)

def spAlignFact : Lin := atomAlignFact .entrySp 4

def alignFacts (k : Nat) : List Lin := if k = 0 then [] else [alignFact k]

def dataFacts (size : Nat) : List Lin :=
  if size = 0 then [] else [Lin.atom .dataBase, (Lin.ofConst (wordModulus - 1 - size)).sub (Lin.atom .dataBase)]

def alignedAnd (σ : AState) (rn mask : Nat) : Option Lin :=
  match σ.readX rn with
  | some l =>
    if σ.inRange l then
      match l.norm with
      | ⟨c, [(.dataBase, 1)]⟩ =>
        match (List.range 65).find? (fun k => mask / 2 ^ k == 2 ^ (64 - k) - 1 && entails σ.facts (alignFact k)) with
        | some k => some (Lin.atomPlus .dataBase (c - c % 2 ^ k + ((c % 2 ^ k).toNat &&& mask % 2 ^ k : Nat)))
        | none =>
          match (List.range 65).find? (fun k => decide (mask < 2 ^ k) && entails σ.facts (alignFact k)) with
          | some k => some (Lin.ofConst (((c % 2 ^ k).toNat &&& mask : Nat) : Int))
          | none => none
      | _ => none
    else none
  | none => none

def alignedXor (σ : AState) (rn v : Nat) : Option Lin :=
  match σ.readX rn with
  | some l =>
    if σ.inRange l then
      match l.norm with
      | ⟨c, [(.dataBase, 1)]⟩ =>
        match (List.range 65).find? (fun k => decide (v < 2 ^ k) && entails σ.facts (alignFact k)) with
        | some k => some (Lin.atomPlus .dataBase (c - c % 2 ^ k + ((c % 2 ^ k).toNat ^^^ v : Nat)))
        | none => none
      | _ => none
    else none
  | none => none

def floorWith (σ : AState) (k : Nat) (c : Int) (a x : Atom) (m : Int) : Option Lin :=
  if entails σ.facts (atomAlignFact a k) && m != 0 && (2 ^ k : Int) % m == 0 && c % m == 0 then
    let q := ((2 ^ k : Int) / m).natAbs
    if 0 < m then some ((Lin.atom a).add ((Lin.atom (.quotOff x (c / m) q)).scale (2 ^ k : Nat)))
    else some ((Lin.atom a).sub ((Lin.atom (.quotOff x (c / m + q - 1) q)).scale (2 ^ k : Nat)))
  else none

def scaledFloor (σ : AState) (k : Nat) (l : Lin) : Option Lin :=
  match l.norm.terms with
  | [(p, i), (r, j)] =>
    if i = 1 then floorWith σ k l.norm.const p r j
    else if j = 1 then floorWith σ k l.norm.const r p i
    else none
  | _ => none

def highMask (σ : AState) (rn k : Nat) : Option Lin :=
  match σ.readX rn with
  | some l =>
    if σ.inRange l then
      match l.norm with
      | ⟨c, [(a, 1)]⟩ =>
        if c % 2 ^ k = 0 then some (((Lin.atom (.quot a (2 ^ k))).scale (2 ^ k : Nat)).addConst c)
        else some ((Lin.atom (.quotOff a c (2 ^ k))).scale (2 ^ k : Nat))
      | _ => scaledFloor σ k l
    else scaledFloor σ k l
  | none => none

def bitValue (σ : AState) (rn j : Nat) : Option Lin :=
  (rangedAtom σ rn).map fun a =>
    ((Lin.atom (.quot a (2 ^ j))).scale (2 ^ j : Nat)).sub
      ((Lin.atom (.quot a (2 ^ (j + 1)))).scale (2 ^ (j + 1) : Nat))

def eorConst (σ : AState) (rn v : Nat) : Option Lin :=
  match σ.readX rn with
  | some l =>
    match l.norm.constant? with
    | some c => if 0 ≤ c ∧ c < 2 ^ 64 ∧ v < 2 ^ 64 then some (Lin.ofConst ((c.toNat ^^^ v : Nat) : Int)) else none
    | none => alignedXor σ rn v
  | none => none

def symLogical (σ : AState) (op : LogicalOp) (setFlags : Bool) (w : Width) (rn : Nat)
    (operand : Operand) : Option Lin :=
  match op, operand with
  | .orr, .reg m shift amount =>
    if setFlags then none
    else match w with
      | .w32 =>
        if rn = 31 ∧ shift = .lsl ∧ amount = 0 then σ.read32 m
        else if rn = 31 ∧ shift = .lsl ∧ amount < 32 then (σ.read32 m).map (·.scale (2 ^ amount : Nat))
        else if rn = 31 ∧ shift = .lsr ∧ 0 < amount ∧ amount < 32 then
          match σ.readX m with
          | some l => if σ.below (2 ^ 32) l then lsrValue σ m amount else none
          | none => none
        else none
      | .w64 =>
        if rn = 31 ∧ shift = .lsl ∧ amount = 0 then σ.readX m
        else if rn = 31 ∧ shift = .lsr ∧ 0 < amount ∧ amount < 64 then
          lsrValue σ m amount
        else if rn = 31 ∧ shift = .lsl ∧ amount < 64 then (σ.readX m).map (·.scale (2 ^ amount : Nat))
        else none
  | .eor, .imm v =>
    match w with
    | .w64 => eorConst σ rn v
    | .w32 => none
  | .eor, .reg m shift amount =>
    if setFlags = false ∧ shift = .lsl ∧ amount = 0 ∧ rn = m then some (Lin.ofConst 0) else none
  | .and, .imm mask =>
    match (List.range w.bits).find? (fun k => 2 ^ k = mask + 1) with
    | some k =>
      match rangedAtom σ rn with
      | some a => some ((Lin.atom a).sub ((Lin.atom (.quot a (2 ^ k))).scale (2 ^ k : Nat)))
      | none => if w = .w64 then alignedAnd σ rn mask else none
    | none =>
      match w, (List.range 64).find? (fun k => mask + 2 ^ k = 2 ^ 64) with
      | .w64, some k => highMask σ rn k
      | .w64, none =>
        match (List.range 64).find? (fun j => 2 ^ j = mask) with
        | some j => bitValue σ rn j
        | none => alignedAnd σ rn mask
      | _, _ => none
  | _, _ => none

def trackedCmp (σ : AState) (op : AddSubOp) (w : Width) (rn : Nat) (operand : Operand) :
    Option Tracked :=
  match op, w, operand with
  | .sub, .w64, .imm v => (σ.readXorSp rn).map fun l => .sub .w64 l (Lin.ofConst v)
  | .add, .w64, .imm v => (σ.readXorSp rn).map fun l => .test .w64 (l.addConst v)
  | .sub, .w64, .reg m shift amount =>
    if shift = .lsl ∧ amount = 0 then
      match σ.readX rn, σ.readX m with
      | some l, some r => some (.sub .w64 l r)
      | _, _ => none
    else none
  | .sub, .w32, .imm v =>
    if rn = 31 then none else (σ.read32 rn).map fun l => .sub .w32 l (Lin.ofConst v)
  | .sub, .w32, .reg m shift amount =>
    if shift = .lsl ∧ amount = 0 then
      match σ.read32 rn, σ.read32 m with
      | some l, some r => some (.sub .w32 l r)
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
    let σ' := match w with
      | .w64 => if isImm operand && !setFlags then σ.writeXorSp rd v else σ.writeX rd v
      | .w32 => if isImm operand && !setFlags && rd = 31 then σ.writeXorSp rd none else σ.write32 rd v
    some (if setFlags then σ'.withCmp (trackedCmp σ op w rn operand) else σ')
  | .addSubCarry _ setFlags _ rd _ _ =>
    some (if setFlags then (σ.writeX rd none).withCmp none else σ.writeX rd none)
  | .logical op setFlags w rd rn operand =>
    let v := symLogical σ op setFlags w rn operand
    let σ' := match w with
      | .w64 => if isImm operand && !setFlags then σ.writeXorSp rd v else σ.writeX rd v
      | .w32 => if isImm operand && !setFlags && rd = 31 then σ.writeXorSp rd none else σ.write32 rd v
    some (if setFlags then σ'.withCmp (v.map (Tracked.test w)) else σ')
  | .movz w rd value =>
    some (σ.writeX rd (match w with
      | .w64 => some (Lin.ofConst value)
      | .w32 => some (Lin.ofConst (value % 2 ^ 32))))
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
      some (match signed, w, e.address with
        | false, .w64, some addr =>
          match setup.imageAt addr bytes, σ.loaded addr bytes with
          | some v, _ => if bytes ≤ 8 then after.writeX rt (some v) else after.writeX rt none
          | none, some v => after.writeX rt (some v)
          | none, none => after.loadCell rt addr bytes
        | false, .w32, some addr =>
          if bytes ≤ 4 then
            match setup.imageAt addr bytes with
            | some v => after.writeX rt (some v)
            | none => after.loadCell rt addr bytes
          else after.writeX rt none
        | _, _, _ => after.writeX rt none)
    else none
  | .store bytes rt a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if !writebackOverlaps a rt && setup.accessOk σ.facts .write addr bytes σ.sp after.sp then
        some (after.afterStore setup addr bytes (σ.readX rt))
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
        let stored := after.afterStore setup addr w.bytes (σ.readX rt)
        some (stored.afterStore setup (addr.addConst w.bytes) w.bytes (σ.readX rt2))
      else none
    | none => none
  | .vecLoad regs bytes a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if (vecChunks regs bytes).all fun c =>
          setup.accessOk σ.facts .read (addr.addConst c.offset) c.width σ.sp after.sp then
        some after
      else none
    | none => none
  | .vecStore regs bytes a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if (vecChunks regs bytes).all fun c =>
          setup.accessOk σ.facts .write (addr.addConst c.offset) c.width σ.sp after.sp then
        some ((vecChunks regs bytes).foldl
          (fun σ' c => σ'.afterStore setup (addr.addConst c.offset) c.width none) after)
      else none
    | none => none
  | .vecLoadElems _ cs a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if cs.all fun c => setup.accessOk σ.facts .read (addr.addConst c.offset) c.width σ.sp after.sp then
        some after
      else none
    | none => none
  | .vecStoreElems cs a =>
    let e := σ.effective a
    let after := σ.applyWriteback a e
    match e.address with
    | some addr =>
      if cs.all fun c => setup.accessOk σ.facts .write (addr.addConst c.offset) c.width σ.sp after.sp then
        some (cs.foldl
          (fun σ' c => σ'.afterStore setup (addr.addConst c.offset) c.width none) after)
      else none
    | none => none
  | .addSpReg rd rm amount =>
    some (σ.writeXorSp rd (addOpt (σ.readXorSp 31) (σ.offsetLin (.reg rm amount))))
  | .subSpReg rd rm amount =>
    some (σ.writeXorSp rd (subOpt (σ.readXorSp 31) (σ.offsetLin (.reg rm amount))))
  | .vecCompute _ => some σ
  | .vecToGpr rd _ => some (σ.writeX rd none)
  | .sysRead rd _ => some ((σ.writeX rd none).withCmp none)
  | .adrp rd offset => some (σ.writeX rd (some (Lin.atom (.dataPage offset))))
  | .addPageOffset rd rn offset => some (σ.writeXorSp rd (pageTarget σ rn offset))
  | .adr rd offset => some (σ.writeX rd (some (Lin.atomPlus .dataBase offset)))
  | .nop => some σ
  | .branch _ | .branchCond .. | .compareBranch .. | .testBranch .. | .ret | .call _
  | .unknown _ => none

def zeroFacts (l : Lin) : List Lin := [l, l.scale (-1)]

def nonzeroFacts (l : Lin) : List Lin := [l.addConst (-1)]

def negativeFacts (l : Lin) : List Lin := [(l.scale (-1)).addConst (-1)]

def branchFacts (σ : AState) (nonzero : Bool) (w : Width) (rt : Nat) : List Lin × List Lin :=
  match w, σ.readX rt with
  | .w64, some l =>
    if σ.inRange l then
      if nonzero then (nonzeroFacts l, zeroFacts l) else (zeroFacts l, nonzeroFacts l)
    else if entails σ.facts (l.scale (-1)) && entails σ.facts (l.addConst (wordModulus - 1)) then
      if nonzero then (negativeFacts l, zeroFacts l) else (zeroFacts l, negativeFacts l)
    else ([], [])
  | .w32, _ =>
    match σ.read32 rt with
    | some l =>
      if σ.below (2 ^ 32) l then
        if nonzero then (nonzeroFacts l, zeroFacts l) else (zeroFacts l, nonzeroFacts l)
      else ([], [])
    | none => ([], [])
  | _, _ => ([], [])

def testBitFacts (σ : AState) (nonzero : Bool) (rt bit : Nat) : List Lin × List Lin :=
  match σ.readX rt with
  | some l =>
    if σ.inRange l && σ.below (2 ^ (bit + 1)) l then
      let clear := [(l.scale (-1)).addConst (2 ^ bit - 1)]
      let set := [l.addConst (-(2 ^ bit))]
      if nonzero then (set, clear) else (clear, set)
    else ([], [])
  | none => ([], [])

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
  | .ge => .lt | .lt => .ge | .gt => .le | .le => .gt
  | _ => .al

def unsignedAs : Cond → Option Cond
  | .ge => some .cs | .lt => some .cc | .gt => some .hi | .le => some .ls
  | _ => none

def halfOf : Width → Int
  | .w64 => 2 ^ 63
  | .w32 => 2 ^ 31

def subFacts (σ : AState) (w : Width) (a b : Lin) (c : Cond) : List Lin :=
  match unsignedAs c with
  | some u =>
    if σ.below (halfOf w) a && σ.below (halfOf w) b then condFacts σ a b u
    else if c = .lt || c = .gt then condFacts σ a b .ne
    else []
  | none => condFacts σ a b c

def testFacts (r : Lin) : Cond → List Lin
  | .eq => [r, r.scale (-1)]
  | .ne => [r.addConst (-1)]
  | _ => []

def wrapFacts (σ : AState) (a b : Lin) : Cond → List Lin
  | .ne => if entails σ.facts (a.sub b) then [(a.sub b).addConst (-1)] else []
  | _ => []

def cmpBranchFacts (σ : AState) (c : Cond) : List Lin × List Lin :=
  match σ.cmp with
  | some (.sub w a b) =>
    if σ.inWidth w a && σ.inWidth w b then
      (subFacts σ w a b c, subFacts σ w a b (oppositeCond c))
    else (wrapFacts σ a b c, wrapFacts σ a b (oppositeCond c))
  | some (.test w r) =>
    if σ.inWidth w r then (testFacts r c, testFacts r (oppositeCond c)) else ([], [])
  | none => ([], [])

def AState.refute (σ : AState) : Bool := entails σ.facts (Lin.ofConst (-1))

def AState.learn (σ : AState) (fs : List Lin) : Option AState :=
  if fs.isEmpty then some σ
  else
    let σ' := σ.assume fs
    if σ'.refute then none else some σ'.promote

def successors (σ : AState) (fs : List Lin × List Lin) (target next : Nat) : List (AState × Nat) :=
  (match σ.learn fs.1 with
    | some τ => [(τ, target)]
    | none => []) ++
  (match σ.learn fs.2 with
    | some τ => [(τ, next)]
    | none => [])

def maskValues (mask : Nat) : List Nat :=
  (List.range (mask + 1)).filter fun v => v &&& mask = v

def singleBit (mask : Nat) : Bool := (List.range 8).any fun j => 2 ^ j == mask

def bitFacts (σ : AState) (rn mask v : Nat) : List Lin :=
  match (List.range 64).find? (fun j => 2 ^ j = mask) with
  | some j =>
    match bitValue σ rn j with
    | some l => [l.addConst (-(v : Int)), (l.scale (-1)).addConst v]
    | none => []
  | none => []

def astep (setup : Setup) (i : Instr) (σ : AState) (pc : Nat) : Option (List (AState × Nat)) :=
  match i with
  | .branch target => some [(σ, target)]
  | .branchCond c target =>
    some (successors σ (cmpBranchFacts σ c) target (pc + 1))
  | .compareBranch nonzero w rt target =>
    some (successors σ (branchFacts σ nonzero w rt) target (pc + 1))
  | .testBranch nonzero rt bit target =>
    some (successors σ (testBitFacts σ nonzero rt bit) target (pc + 1))
  | .call target => some [(σ.writeX 30 (some (Lin.atomPlus .codeBase (4 * (pc + 1)))), target)]
  | .logical .and false .w64 rd rn (.imm mask) =>
    if ((symLogical σ .and false .w64 rn (.imm mask)).isNone || singleBit mask) && rd != 31 && decide (mask < 256) &&
        decide ((maskValues mask).length ≤ 16) then
      some ((maskValues mask).map fun (v : Nat) =>
        ((σ.writeX rd (some (Lin.ofConst (v : Int)))).assume (bitFacts σ rn mask v), pc + 1))
    else (symStep setup i σ).map fun σ' => [(σ', pc + 1)]
  | .condSel .csel .w64 rd rn rm c =>
    let fs := cmpBranchFacts σ c
    if fs.1.isEmpty || fs.2.isEmpty then (symStep setup i σ).map fun σ' => [(σ', pc + 1)]
    else
      some ((successors σ fs rn rm).map fun (τ, src) => (τ.writeX rd (τ.readX src), pc + 1))
  | _ => (symStep setup i σ).map fun σ' => [(σ', pc + 1)]

structure Inv where
  regs : List (Nat × Lin)
  sp : Option Lin
  slots : List (Int × Lin)
  pivots : List Nat
  facts : List Lin
  lows : List (Nat × Lin)
  cells : List MemCell
  cmp : Option Tracked := none
  deriving DecidableEq, Repr

def Inv.toState (inv : Inv) : AState where
  regs k := (inv.regs.find? (·.1 = k)).map (·.2)
  sp := inv.sp
  slots := inv.slots
  facts := inv.facts
  cmp := inv.cmp
  bound _ := none
  low k := (inv.lows.find? (·.1 = k)).map (·.2)
  cells := inv.cells

def solveFrom (target l : Lin) (j : Nat) : Option Lin :=
  let c := l.norm.coeff (.var j)
  (target.sub (l.sub ((Lin.atom (.var j)).scale c))).norm.divExact c

def slotPivotOffset (r : Nat) : Int := -((r - 32 : Nat) : Int)

def pinnedConst (facts : List Lin) (a : Atom) : Option Int :=
  facts.findSome? fun f =>
    match f.norm.terms with
    | [(b, k)] =>
      if b = a && (k = 1 || k = -1) then
        let c := -f.norm.const * k
        if entails facts ((Lin.atom a).addConst (-c)) && entails facts ((Lin.atom a).scale (-1) |>.addConst c)
        then some c else none
      else none
    | _ => none

def AState.solveTarget (σ : AState) (target l : Lin) (j : Nat) : Option Lin :=
  match solveFrom target l j with
  | some v => some v
  | none =>
    let pinned := target.terms.foldl (fun (acc : Lin) (a, k) =>
      match a with
      | .var _ => match pinnedConst σ.facts a with
        | some c => (acc.sub ((Lin.atom a).scale k)).addConst (c * k)
        | none => acc
      | _ => acc) target
    solveFrom pinned.norm l j

def solvePivot (σ : AState) (inv : Inv) (r j : Nat) : Option Lin :=
  if r < 31 then
    match σ.regs r, (inv.regs.find? (·.1 = r)).map (·.2) with
    | some target, some l => σ.solveTarget target l j
    | _, _ => none
  else if 32 ≤ r then
    let o := slotPivotOffset r
    match (σ.slots.find? (·.1 = o)).map (·.2), (inv.slots.find? (·.1 = o)).map (·.2) with
    | some target, some l => σ.solveTarget target l j
    | _, _ => none
  else none

def pivotLin (inv : Inv) (r : Nat) : Option Lin :=
  if r < 31 then (inv.regs.find? (·.1 = r)).map (·.2)
  else (inv.slots.find? (·.1 = slotPivotOffset r)).map (·.2)

def solvePivotAfter (σ : AState) (inv : Inv) (solved : List Lin) (r j : Nat) : Option Lin :=
  match solvePivot σ inv r j with
  | some v => some v
  | none =>
    match pivotLin inv r, (if r < 31 then σ.regs r else (σ.slots.find? (·.1 = slotPivotOffset r)).map (·.2)) with
    | some l, some target =>
      match l.subst (solved ++ [Lin.atom (.var j)]) with
      | some l' => σ.solveTarget target l' j
      | none => none
    | _, _ => none

def instOf (σ : AState) (inv : Inv) : Option (List Lin) :=
  inv.pivots.zipIdx.foldlM (fun solved (r, j) =>
    (solvePivotAfter σ inv solved r j).map (solved ++ [·])) []

def agrees (inst : List Lin) (l : Lin) (m : Option Lin) : Bool :=
  match l.subst inst, m with
  | some l', some m' => l'.eqv m'
  | _, _ => false

def agreesIn (facts : List Lin) (inst : List Lin) (l : Lin) (m : Option Lin) : Bool :=
  match l.subst inst, m with
  | some l', some m' => l'.eqv m' || (entails facts (l'.sub m') && entails facts (m'.sub l'))
  | _, _ => false

def cmpAgrees (inst : List Lin) (current : Option Tracked) : Option Tracked → Bool
  | none => true
  | some (.sub w a b) =>
    match a.subst inst, b.subst inst, current with
    | some a', some b', some (.sub w' x y) => w == w' && a'.eqv x && b'.eqv y
    | _, _, _ => false
  | some (.test w r) =>
    match r.subst inst, current with
    | some r', some (.test w' x) => w == w' && r'.eqv x
    | _, _ => false

def subsumes (σ : AState) (inv : Inv) : Bool :=
  match instOf σ inv with
  | none => false
  | some inst =>
    (List.range 31).all (fun k => match inv.toState.regs k with
      | some l => agreesIn σ.facts inst l (σ.regs k)
      | none => true) &&
    (match inv.sp with
      | some l => agreesIn σ.facts inst l σ.sp
      | none => true) &&
    inv.slots.all (fun q => match q.2.subst inst with
      | some l' => σ.slots.any fun p => p.1 == q.1 && l'.eqv p.2
      | none => false) &&
    inv.facts.all (fun f => match f.subst inst with
      | some f' => entails σ.facts f'
      | none => false) &&
    inv.lows.all (fun q => decide (q.1 < 31) && agreesIn σ.facts inst q.2 (σ.read32 q.1)) &&
    inv.cells.all (fun c => match c.addr.subst inst, c.value.subst inst with
      | some a, some v => σ.cells.any fun d => d.width == c.width && d.addr.eqv a && d.value.eqv v
      | _, _ => false) &&
    cmpAgrees inst σ.cmp inv.cmp

def cutsAt (cuts : List (Nat × Inv)) (pc : Nat) : List Inv :=
  (cuts.filter (·.1 = pc)).map (·.2)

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
    | none => false) ||
  (match σ.regs 0, view with
    | some l, .whole =>
      decide (0 ≤ lo) && decide (hi < wordModulus) &&
        entails σ.facts (l.addConst (-lo)) && entails σ.facts ((Lin.ofConst hi).sub l)
    | some l, .unsigned bits =>
      decide (0 ≤ lo) && decide (hi < wordModulus) && decide (hi < 2 ^ bits) &&
        entails σ.facts (l.addConst (-lo)) && entails σ.facts ((Lin.ofConst hi).sub l)
    | _, _ => false)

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
    match (if start then [] else cutsAt cuts pc) with
    | inv :: rest => (inv :: rest).any (subsumes σ ·)
    | [] =>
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

def trustedCells (c : Contract) : List Cell :=
  c.cells.filter (fun cell => lastBinding (c.cells.map fun k => (Contract.cellKey k, k)) (Contract.cellKey cell) = some cell) ++
    c.fields

def initialCells (c : Contract) : List MemCell :=
  (trustedCells c).filterMap fun cell =>
    match c.regions.find? (·.name = cell.region), termLin cell.value with
    | some r, some v =>
      match termLin r.length with
      | some len =>
        if decide ((0 : Int) ≤ cell.offset) && decide (0 < cell.width) &&
            entails (contractFacts c) (len.addConst (-(cell.offset + (cell.width : Int)))) then
          some ⟨(Lin.atom (.sym cell.region)).addConst cell.offset, cell.width, v⟩
        else none
      | none => none
    | _, _ => none

def initial (setup : Setup) : AState where
  regs k := if k < 31 then some (entryValue setup.contract k) else none
  sp := some (Lin.atom .entrySp)
  slots := []
  facts := spAlignFact :: (alignFacts setup.dataAlign ++ dataFacts setup.dataSize ++ contractFacts setup.contract)
  cmp := none
  bound _ := none
  low _ := none
  cells := initialCells setup.contract

def walkFuel (p : Program) : Nat := 4 * p.size + 1

def check (setup : Setup) (p : Program) (entry : Nat) (cuts : List (Nat × Inv)) : Bool :=
  decide (setup.contract.isa = .aarch64) && setup.contract.pointerElements.isEmpty &&
  walk setup p cuts (walkFuel p) false (initial setup) entry &&
  cuts.all fun q => walk setup p cuts (walkFuel p) true q.2.toState q.1

end ClamsCert
