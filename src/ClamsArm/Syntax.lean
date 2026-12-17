namespace ClamsArm

inductive Width where
  | w32 | w64
  deriving DecidableEq, Repr, Inhabited

def Width.bits : Width → Nat
  | .w32 => 32
  | .w64 => 64

def Width.bytes (w : Width) : Nat := w.bits / 8

inductive Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le | al | nv
  deriving DecidableEq, Repr, Inhabited

def Cond.invert : Cond → Cond
  | .eq => .ne | .ne => .eq | .cs => .cc | .cc => .cs | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt | .al => .nv | .nv => .al

inductive ShiftType where
  | lsl | lsr | asr | ror
  deriving DecidableEq, Repr, Inhabited

inductive Operand where
  | imm (value : Nat)
  | reg (index : Nat) (shift : ShiftType) (amount : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive AddSubOp where
  | add | sub
  deriving DecidableEq, Repr, Inhabited

inductive LogicalOp where
  | and | orr | eor | bic | orn | eon
  deriving DecidableEq, Repr, Inhabited

inductive CondSelOp where
  | csel | csinc | csinv | csneg
  deriving DecidableEq, Repr, Inhabited

inductive Index where
  | offset | pre | post
  deriving DecidableEq, Repr, Inhabited

inductive Offset where
  | imm (value : Int)
  | reg (index : Nat) (amount : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Address where
  base : Nat
  offset : Offset
  index : Index
  deriving DecidableEq, Repr, Inhabited

structure Chunk where
  register : Nat
  offset : Nat
  shift : Nat
  width : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Instr where
  | addSub (op : AddSubOp) (setFlags : Bool) (w : Width) (rd rn : Nat) (operand : Operand)
  | addSpReg (rd rm amount : Nat)
  | subSpReg (rd rm amount : Nat)
  | addSubCarry (op : AddSubOp) (setFlags : Bool) (w : Width) (rd rn rm : Nat)
  | logical (op : LogicalOp) (setFlags : Bool) (w : Width) (rd rn : Nat) (operand : Operand)
  | movz (w : Width) (rd : Nat) (value : Nat)
  | movk (w : Width) (rd : Nat) (value : Nat) (shift : Nat)
  | condSel (op : CondSelOp) (w : Width) (rd rn rm : Nat) (cond : Cond)
  | condCmp (negated : Bool) (w : Width) (rn : Nat) (operand : Operand) (nzcv : Nat) (cond : Cond)
  | mulAdd (subtract : Bool) (w : Width) (rd rn rm ra : Nat)
  | mulHigh (signed : Bool) (rd rn rm : Nat)
  | reverseBytes (container : Nat) (w : Width) (rd rn : Nat)
  | reverseBits (w : Width) (rd rn : Nat)
  | countLeadingZeros (w : Width) (rd rn : Nat)
  | shiftVar (shift : ShiftType) (w : Width) (rd rn rm : Nat)
  | extr (w : Width) (rd rn rm : Nat) (lsb : Nat)
  | bitfield (signed : Bool) (w : Width) (rd rn : Nat) (lsb width : Nat)
  | load (bytes : Nat) (signed : Bool) (w : Width) (rt : Nat) (address : Address)
  | store (bytes : Nat) (rt : Nat) (address : Address)
  | loadPair (w : Width) (rt rt2 : Nat) (address : Address)
  | storePair (w : Width) (rt rt2 : Nat) (address : Address)
  | vecLoad (regs : List Nat) (bytes : Nat) (address : Address)
  | vecStore (regs : List Nat) (bytes : Nat) (address : Address)
  | vecLoadElems (zero : List Nat) (elems : List Chunk) (address : Address)
  | vecStoreElems (elems : List Chunk) (address : Address)
  | vecCompute (text : String)
  | vecToGpr (rd : Nat) (text : String)
  | sysRead (rd : Nat) (text : String)
  | branch (target : Nat)
  | branchCond (cond : Cond) (target : Nat)
  | compareBranch (nonzero : Bool) (w : Width) (rt : Nat) (target : Nat)
  | testBranch (nonzero : Bool) (rt : Nat) (bit : Nat) (target : Nat)
  | call (target : Nat)
  | adrp (rd : Nat) (dataOffset : Int)
  | adr (rd : Nat) (dataOffset : Int)
  | addPageOffset (rd rn : Nat) (dataOffset : Int)
  | ret
  | nop
  | unknown (text : String)
  deriving DecidableEq, Repr, Inhabited

abbrev Program := Array Instr

end ClamsArm
