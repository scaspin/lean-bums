import ClamsArm.Semantics
import ClamsArm.Parse

namespace ClamsArm

def runToReturn (p : Program) : Nat → State → Option State
  | 0, _ => none
  | fuel + 1, s =>
    match p[s.pc]? with
    | none => none
    | some .ret => some s
    | some i =>
      match exec i s with
      | none => none
      | some (s', _) => runToReturn p fuel s'

def bufferBase (k : Nat) : BitVec 64 := BitVec.ofNat 64 ((k + 1) * 0x100000)

def entryStack : BitVec 64 := 0x7f0000

def loadBuffers (buffers : List (List UInt8)) : BitVec 64 → BitVec 8 := fun a =>
  let rec find (k : Nat) : List (List UInt8) → BitVec 8
    | [] => 0
    | b :: rest =>
      let base := bufferBase k
      if base ≤ a && a.toNat < base.toNat + b.length then
        BitVec.ofNat 8 (b[(a - base).toNat]!).toNat
      else find (k + 1) rest
  find 0 buffers

def initialState (entry : Nat) (buffers : List (List UInt8)) (scalars : List Nat) : State where
  x := fun k =>
    if k < buffers.length then bufferBase k
    else BitVec.ofNat 64 (scalars[k - buffers.length]?.getD 0)
  sp := entryStack
  flags := ⟨false, false, false, false⟩
  mem := loadBuffers buffers
  pc := entry

def readBuffer (s : State) (k length : Nat) : List UInt8 :=
  (List.range length).map fun i => (s.mem (bufferBase k + BitVec.ofNat 64 i)).toNat.toUInt8

end ClamsArm
