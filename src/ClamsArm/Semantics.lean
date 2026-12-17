import ClamsArm.Syntax
import ClamsSpec

namespace ClamsArm

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr, Inhabited

def Flags.ofNat (nzcv : Nat) : Flags :=
  ⟨nzcv.testBit 3, nzcv.testBit 2, nzcv.testBit 1, nzcv.testBit 0⟩

structure State where
  x : Nat → BitVec 64
  sp : BitVec 64
  flags : Flags
  mem : BitVec 64 → BitVec 8
  v : Nat → BitVec 128
  pc : Nat
  codeBase : BitVec 64
  dataBase : BitVec 64

def State.readX (s : State) (n : Nat) : BitVec 64 :=
  if n = 31 then 0 else s.x n

def State.readXorSp (s : State) (n : Nat) : BitVec 64 :=
  if n = 31 then s.sp else s.x n

def State.writeX (s : State) (n : Nat) (v : BitVec 64) : State :=
  if n = 31 then s else { s with x := fun k => if k = n then v else s.x k }

def State.writeXorSp (s : State) (n : Nat) (v : BitVec 64) : State :=
  if n = 31 then { s with sp := v } else { s with x := fun k => if k = n then v else s.x k }

def Width.trunc (w : Width) (v : BitVec 64) : BitVec 64 :=
  match w with
  | .w64 => v
  | .w32 => (v.setWidth 32).setWidth 64

def addWithCarry {n : Nat} (x y : BitVec n) (carryIn : Bool) : BitVec n × Flags :=
  let unsignedSum := x.toNat + y.toNat + carryIn.toNat
  let signedSum := x.toInt + y.toInt + (carryIn.toNat : Int)
  let result := BitVec.ofNat n unsignedSum
  (result, ⟨result.msb, decide (result = 0), decide (result.toNat ≠ unsignedSum),
    decide (result.toInt ≠ signedSum)⟩)

def addWithCarryW (w : Width) (x y : BitVec 64) (carryIn : Bool) : BitVec 64 × Flags :=
  match w with
  | .w64 => addWithCarry x y carryIn
  | .w32 =>
    let (result, flags) := addWithCarry (x.setWidth 32) (y.setWidth 32) carryIn
    (result.setWidth 64, flags)

def logicalFlags (w : Width) (result : BitVec 64) : Flags :=
  match w with
  | .w64 => ⟨result.msb, decide (result = 0), false, false⟩
  | .w32 => ⟨(result.setWidth 32).msb, decide (result.setWidth 32 = 0), false, false⟩

def conditionHolds (f : Flags) : Cond → Bool
  | .eq => f.z | .ne => !f.z
  | .cs => f.c | .cc => !f.c
  | .mi => f.n | .pl => !f.n
  | .vs => f.v | .vc => !f.v
  | .hi => f.c && !f.z | .ls => !(f.c && !f.z)
  | .ge => f.n == f.v | .lt => f.n != f.v
  | .gt => (f.n == f.v) && !f.z | .le => !((f.n == f.v) && !f.z)
  | .al => true | .nv => true

def shiftReg (w : Width) (v : BitVec 64) (shift : ShiftType) (amount : Nat) : BitVec 64 :=
  match w with
  | .w64 =>
    match shift with
    | .lsl => v <<< amount
    | .lsr => v >>> amount
    | .asr => v.sshiftRight amount
    | .ror => v.rotateRight amount
  | .w32 =>
    let narrow := v.setWidth 32
    let shifted := match shift with
      | .lsl => narrow <<< amount
      | .lsr => narrow >>> amount
      | .asr => narrow.sshiftRight amount
      | .ror => narrow.rotateRight amount
    shifted.setWidth 64

def State.operand (s : State) (w : Width) : Operand → BitVec 64
  | .imm value => w.trunc (BitVec.ofNat 64 value)
  | .reg index shift amount => shiftReg w (w.trunc (s.readX index)) shift amount

def readBytes (mem : BitVec 64 → BitVec 8) (address : BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | k + 1 => (mem address).setWidth 64 ||| (readBytes mem (address + 1) k <<< 8)

def writeBytes (mem : BitVec 64 → BitVec 8) (address : BitVec 64) (v : BitVec 64) :
    Nat → BitVec 64 → BitVec 8
  | 0 => mem
  | k + 1 => fun a =>
    if a = address then v.setWidth 8 else writeBytes mem (address + 1) (v >>> 8) k a

def signExtendBytes (bytes : Nat) (v : BitVec 64) : BitVec 64 :=
  (v.setWidth (8 * bytes)).signExtend 64

def State.offsetValue (s : State) : Offset → BitVec 64
  | .imm value => BitVec.ofInt 64 value
  | .reg index amount => s.readX index <<< amount

structure Effective where
  address : BitVec 64
  writeback : Option (BitVec 64)

def State.effective (s : State) (a : Address) : Effective :=
  let base := s.readXorSp a.base
  let offset := s.offsetValue a.offset
  match a.index with
  | .offset => ⟨base + offset, none⟩
  | .pre => ⟨base + offset, some (base + offset)⟩
  | .post => ⟨base, some (base + offset)⟩

def State.applyWriteback (s : State) (a : Address) (e : Effective) : State :=
  match e.writeback with
  | none => s
  | some v => s.writeXorSp a.base v

def accessSp (before after : State) : Int :=
  min (before.sp.toNat : Int) (after.sp.toNat : Int)

def access (kind : Clams.AccessKind) (address : BitVec 64) (width : Nat) (sp : Int) :
    Clams.Contract.Access :=
  ⟨kind, address.toNat, width, sp⟩

def writebackOverlaps (a : Address) (rt : Nat) : Bool :=
  a.index != .offset && a.base == rt && rt != 31

def State.next (s : State) : State := { s with pc := s.pc + 1 }

def vecChunks (regs : List Nat) (bytes : Nat) : List Chunk :=
  (regs.zipIdx.map fun (r, i) =>
    if bytes = 16 then [⟨r, 16 * i, 0, 8⟩, ⟨r, 16 * i + 8, 64, 8⟩]
    else [⟨r, bytes * i, 0, bytes⟩]).flatten

def vecBytesOk (bytes : Nat) : Bool := bytes = 1 || bytes = 2 || bytes = 4 || bytes = 8 || bytes = 16

def readVec (mem : BitVec 64 → BitVec 8) (address : BitVec 64) (bytes : Nat) : BitVec 128 :=
  if bytes = 16 then
    ((readBytes mem (address + 8) 8).setWidth 128 <<< 64) ||| (readBytes mem address 8).setWidth 128
  else (readBytes mem address bytes).setWidth 128

def loadVecs (v : Nat → BitVec 128) (mem : BitVec 64 → BitVec 8) (address : BitVec 64)
    (bytes : Nat) : List (Nat × Nat) → Nat → BitVec 128
  | [], k => v k
  | (r, i) :: rest, k =>
    if k = r then readVec mem (address + BitVec.ofNat 64 (bytes * i)) bytes
    else loadVecs v mem address bytes rest k

def storeChunks (v : Nat → BitVec 128) (address : BitVec 64) :
    List Chunk → (BitVec 64 → BitVec 8) → (BitVec 64 → BitVec 8)
  | [], mem => mem
  | c :: rest, mem =>
    storeChunks v address rest
      (writeBytes mem (address + BitVec.ofNat 64 c.offset) ((v c.register >>> c.shift).setWidth 64)
        c.width)

def elemMask (c : Chunk) : BitVec 128 :=
  (BitVec.ofNat 128 (2 ^ (8 * c.width) - 1)) <<< c.shift

def insertElem (mem : BitVec 64 → BitVec 8) (address : BitVec 64) (v : Nat → BitVec 128)
    (c : Chunk) : Nat → BitVec 128 :=
  fun k =>
    if k = c.register then
      (v k &&& ~~~elemMask c) |||
        ((readBytes mem (address + BitVec.ofNat 64 c.offset) c.width).setWidth 128 <<< c.shift)
    else v k

def loadElems (v : Nat → BitVec 128) (mem : BitVec 64 → BitVec 8) (address : BitVec 64)
    (zero : List Nat) (cs : List Chunk) : Nat → BitVec 128 :=
  cs.foldl (insertElem mem address) (fun k => if k ∈ zero then 0 else v k)

def elemsOk (cs : List Chunk) : Bool :=
  !cs.isEmpty && cs.all fun c => 0 < c.width && c.width ≤ 8 && c.shift + 8 * c.width ≤ 128

def chunkAccesses (kind : Clams.AccessKind) (address : BitVec 64) (sp : Int) (cs : List Chunk) :
    List Clams.Contract.Access :=
  cs.map fun c => access kind (address + BitVec.ofNat 64 c.offset) c.width sp

inductive Havocs : Instr → State → State → Prop
  | compute {s : State} (text : String) (v : Nat → BitVec 128) :
      Havocs (.vecCompute text) s { s with v, pc := s.pc + 1 }
  | toGpr {s : State} (rd : Nat) (text : String) (x : BitVec 64) :
      Havocs (.vecToGpr rd text) s (s.writeX rd x).next
  | sysRead {s : State} (rd : Nat) (text : String) (x : BitVec 64) (f : Flags) :
      Havocs (.sysRead rd text) s { s.writeX rd x with flags := f }.next

def pageSize : Nat := 4096

def pageOf (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat / pageSize * pageSize)

def pageOffsetOf (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat % pageSize)

def State.returnAddress (s : State) (pc : Nat) : BitVec 64 := s.codeBase + BitVec.ofNat 64 (4 * pc)

def codeIndex (codeBase target : BitVec 64) : Option Nat :=
  let offset := (target - codeBase).toNat
  if offset % 4 = 0 then some (offset / 4) else none

def byteAt (v : BitVec 64) (i : Nat) : Nat := (v.toNat >>> (8 * i)) % 256

def reverseBytesIn (container bits : Nat) (v : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range (bits / 8)).foldl (fun acc i =>
    let base := i / container * container
    acc + byteAt v i * 2 ^ (8 * (base + (container - 1 - i % container)))) 0)

def reverseBitsIn (bits : Nat) (v : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range bits).foldl (fun acc i =>
    if v.getLsbD i then acc + 2 ^ (bits - 1 - i) else acc) 0)

def leadingZerosIn (bits : Nat) (v : BitVec 64) : Nat :=
  ((List.range bits).find? fun i => v.getLsbD (bits - 1 - i)).getD bits

def exec (i : Instr) (s : State) : Option (State × List Clams.Contract.Access) :=
  match i with
  | .addSub op setFlags w rd rn operand =>
    let left := match operand with
      | .imm _ => w.trunc (s.readXorSp rn)
      | .reg .. => w.trunc (s.readX rn)
    let right := s.operand w operand
    let (right, carry) := match op with
      | .add => (right, false)
      | .sub => (~~~right, true)
    let (result, flags) := addWithCarryW w left right carry
    let result := w.trunc result
    let written := match operand, setFlags with
      | .imm _, false => s.writeXorSp rd result
      | _, _ => s.writeX rd result
    some ((if setFlags then { written with flags } else written).next, [])
  | .addSubCarry op setFlags w rd rn rm =>
    let left := w.trunc (s.readX rn)
    let right := w.trunc (s.readX rm)
    let right := match op with
      | .add => right
      | .sub => ~~~right
    let (result, flags) := addWithCarryW w left right s.flags.c
    let written := s.writeX rd (w.trunc result)
    some ((if setFlags then { written with flags } else written).next, [])
  | .logical op setFlags w rd rn operand =>
    let left := w.trunc (s.readX rn)
    let right := s.operand w operand
    let result := w.trunc (match op with
      | .and => left &&& right
      | .orr => left ||| right
      | .eor => left ^^^ right
      | .bic => left &&& ~~~right
      | .orn => left ||| ~~~right
      | .eon => left ^^^ ~~~right)
    let written := match operand, setFlags with
      | .imm _, false => s.writeXorSp rd result
      | _, _ => s.writeX rd result
    some ((if setFlags then { written with flags := logicalFlags w result } else written).next, [])
  | .movz w rd value => some ((s.writeX rd (w.trunc (BitVec.ofNat 64 value))).next, [])
  | .movk w rd value shift =>
    let mask : BitVec 64 := ~~~(BitVec.ofNat 64 0xFFFF <<< shift)
    let inserted := (s.readX rd &&& mask) ||| (BitVec.ofNat 64 (value % 65536) <<< shift)
    some ((s.writeX rd (w.trunc inserted)).next, [])
  | .condSel op w rd rn rm cond =>
    let chosen :=
      if conditionHolds s.flags cond then w.trunc (s.readX rn)
      else
        let other := w.trunc (s.readX rm)
        match op with
        | .csel => other
        | .csinc => other + 1
        | .csinv => ~~~other
        | .csneg => 0 - other
    some ((s.writeX rd (w.trunc chosen)).next, [])
  | .condCmp negated w rn operand nzcv cond =>
    let flags :=
      if conditionHolds s.flags cond then
        let left := w.trunc (s.readX rn)
        let right := s.operand w operand
        if negated then (addWithCarryW w left right false).2
        else (addWithCarryW w left (~~~right) true).2
      else Flags.ofNat nzcv
    some ({ s with flags }.next, [])
  | .mulAdd subtract w rd rn rm ra =>
    let product := w.trunc (s.readX rn) * w.trunc (s.readX rm)
    let accumulator := w.trunc (s.readX ra)
    let result := if subtract then accumulator - product else accumulator + product
    some ((s.writeX rd (w.trunc result)).next, [])
  | .mulHigh signed rd rn rm =>
    let high :=
      if signed then
        BitVec.ofInt 64 (((s.readX rn).toInt * (s.readX rm).toInt) >>> 64)
      else BitVec.ofNat 64 (((s.readX rn).toNat * (s.readX rm).toNat) >>> 64)
    some ((s.writeX rd high).next, [])
  | .reverseBytes container w rd rn =>
    some ((s.writeX rd (reverseBytesIn container w.bits (s.readX rn))).next, [])
  | .reverseBits w rd rn => some ((s.writeX rd (reverseBitsIn w.bits (s.readX rn))).next, [])
  | .countLeadingZeros w rd rn =>
    some ((s.writeX rd (BitVec.ofNat 64 (leadingZerosIn w.bits (s.readX rn)))).next, [])
  | .shiftVar shift w rd rn rm =>
    let amount := (s.readX rm).toNat % w.bits
    some ((s.writeX rd (shiftReg w (w.trunc (s.readX rn)) shift amount)).next, [])
  | .extr w rd rn rm lsb =>
    let result := match w with
      | .w64 => ((s.readX rn) ++ (s.readX rm)).extractLsb' lsb 64
      | .w32 =>
        (((s.readX rn).setWidth 32 ++ (s.readX rm).setWidth 32).extractLsb' lsb 32).setWidth 64
    some ((s.writeX rd result).next, [])
  | .bitfield signed w rd rn lsb width =>
    let result := match w with
      | .w64 =>
        let field := (s.readX rn >>> lsb).setWidth width
        if signed then field.signExtend 64 else field.setWidth 64
      | .w32 =>
        let field := ((s.readX rn).setWidth 32 >>> lsb).setWidth width
        (if signed then field.signExtend 32 else field.setWidth 32).setWidth 64
    some ((s.writeX rd result).next, [])
  | .load bytes signed w rt a =>
    if writebackOverlaps a rt then none else
    let e := s.effective a
    let raw := readBytes s.mem e.address bytes
    let value := w.trunc (if signed then signExtendBytes bytes raw else raw)
    let after := s.applyWriteback a e
    some ((after.writeX rt value).next, [access .read e.address bytes (accessSp s after)])
  | .store bytes rt a =>
    if writebackOverlaps a rt then none else
    let e := s.effective a
    let after := s.applyWriteback a e
    let mem := writeBytes s.mem e.address (s.readX rt) bytes
    some ({ after with mem }.next, [access .write e.address bytes (accessSp s after)])
  | .loadPair w rt rt2 a =>
    if writebackOverlaps a rt || writebackOverlaps a rt2 || rt == rt2 then none else
    let e := s.effective a
    let first := readBytes s.mem e.address w.bytes
    let second := readBytes s.mem (e.address + BitVec.ofNat 64 w.bytes) w.bytes
    let after := s.applyWriteback a e
    some (((after.writeX rt first).writeX rt2 second).next,
      [access .read e.address w.bytes (accessSp s after),
       access .read (e.address + BitVec.ofNat 64 w.bytes) w.bytes (accessSp s after)])
  | .storePair w rt rt2 a =>
    if writebackOverlaps a rt || writebackOverlaps a rt2 then none else
    let e := s.effective a
    let after := s.applyWriteback a e
    let mem := writeBytes s.mem e.address (s.readX rt) w.bytes
    let mem := writeBytes mem (e.address + BitVec.ofNat 64 w.bytes) (s.readX rt2) w.bytes
    some ({ after with mem }.next,
      [access .write e.address w.bytes (accessSp s after),
       access .write (e.address + BitVec.ofNat 64 w.bytes) w.bytes (accessSp s after)])
  | .vecLoad regs bytes a =>
    if !vecBytesOk bytes || regs.isEmpty then none else
    let e := s.effective a
    let after := s.applyWriteback a e
    some ({ after with v := loadVecs s.v s.mem e.address bytes regs.zipIdx }.next,
      chunkAccesses .read e.address (accessSp s after) (vecChunks regs bytes))
  | .vecStore regs bytes a =>
    if !vecBytesOk bytes || regs.isEmpty then none else
    let e := s.effective a
    let after := s.applyWriteback a e
    some ({ after with mem := storeChunks s.v e.address (vecChunks regs bytes) s.mem }.next,
      chunkAccesses .write e.address (accessSp s after) (vecChunks regs bytes))
  | .vecLoadElems zero cs a =>
    if !elemsOk cs then none else
    let e := s.effective a
    let after := s.applyWriteback a e
    some ({ after with v := loadElems s.v s.mem e.address zero cs }.next,
      chunkAccesses .read e.address (accessSp s after) cs)
  | .vecStoreElems cs a =>
    if !elemsOk cs then none else
    let e := s.effective a
    let after := s.applyWriteback a e
    some ({ after with mem := storeChunks s.v e.address cs s.mem }.next,
      chunkAccesses .write e.address (accessSp s after) cs)
  | .addSpReg rd rm amount =>
    some ((s.writeXorSp rd (s.readXorSp 31 + s.offsetValue (.reg rm amount))).next, [])
  | .subSpReg rd rm amount =>
    some ((s.writeXorSp rd (s.readXorSp 31 - s.offsetValue (.reg rm amount))).next, [])
  | .branch target => some ({ s with pc := target }, [])
  | .branchCond cond target =>
    some ({ s with pc := if conditionHolds s.flags cond then target else s.pc + 1 }, [])
  | .compareBranch nonzero w rt target =>
    let isZero := w.trunc (s.readX rt) = 0
    some ({ s with pc := if decide isZero != nonzero then target else s.pc + 1 }, [])
  | .testBranch nonzero rt bit target =>
    let set := (s.readX rt).getLsbD bit
    some ({ s with pc := if set == nonzero then target else s.pc + 1 }, [])
  | .call target =>
    some ({ s.writeX 30 (s.returnAddress (s.pc + 1)) with pc := target }, [])
  | .adrp rd dataOffset =>
    some ((s.writeX rd (pageOf (s.dataBase + BitVec.ofInt 64 dataOffset))).next, [])
  | .adr rd dataOffset =>
    some ((s.writeX rd (s.dataBase + BitVec.ofInt 64 dataOffset)).next, [])
  | .addPageOffset rd rn dataOffset =>
    let offset := pageOffsetOf (s.dataBase + BitVec.ofInt 64 dataOffset)
    some ((s.writeXorSp rd (s.readXorSp rn + offset)).next, [])
  | .ret =>
    match codeIndex s.codeBase (s.readX 30) with
    | some target => some ({ s with pc := target }, [])
    | none => none
  | .nop => some (s.next, [])
  | .unknown _ | .vecCompute _ | .vecToGpr _ _ | .sysRead _ _ => none

end ClamsArm
