import ClamsArm.Semantics
import ClamsArm.Parse

namespace ClamsArm

def State.materializeV (s : State) : State :=
  let table := (Array.range 32).map s.v
  { s with v := fun k => table.getD k 0 }

def runToReturn (p : Program) : Nat → State → Option State
  | 0, _ => none
  | fuel + 1, s =>
    match p[s.pc]? with
    | none => none
    | some .ret =>
      match codeIndex s.codeBase (s.readX 30) with
      | some k =>
        if k < p.size then
          match exec .ret s with
          | some (s', _) => runToReturn p fuel s'.materializeV
          | none => none
        else some s
      | none => some s
    | some i =>
      match exec i s with
      | none => none
      | some (s', _) => runToReturn p fuel s'.materializeV

def bufferBase (k : Nat) : BitVec 64 := BitVec.ofNat 64 ((k + 1) * 0x100000)

def entryStack : BitVec 64 := 0x7f0000

def codeBaseAddress : BitVec 64 := 0x10000000

def dataBaseAddress : BitVec 64 := 0x20000a40

def loadBuffers (data : Array UInt8) (buffers : List (List UInt8)) : BitVec 64 → BitVec 8 := fun a =>
  if dataBaseAddress ≤ a && a.toNat < dataBaseAddress.toNat + data.size then
    BitVec.ofNat 8 (data[(a - dataBaseAddress).toNat]!).toNat
  else
  let rec find (k : Nat) : List (List UInt8) → BitVec 8
    | [] => 0
    | b :: rest =>
      let base := bufferBase k
      if base ≤ a && a.toNat < base.toNat + b.length then
        BitVec.ofNat 8 (b[(a - base).toNat]!).toNat
      else find (k + 1) rest
  find 0 buffers

def initialState (entry : Nat) (data : Array UInt8) (buffers : List (List UInt8)) (scalars : List Nat) : State where
  x := fun k =>
    if k < buffers.length then bufferBase k
    else BitVec.ofNat 64 (scalars[k - buffers.length]?.getD 0)
  sp := entryStack
  flags := ⟨false, false, false, false⟩
  mem := loadBuffers data buffers
  v := fun _ => 0
  pc := entry
  codeBase := codeBaseAddress
  dataBase := dataBaseAddress

def readBuffer (s : State) (k length : Nat) : List UInt8 :=
  (List.range length).map fun i => (s.mem (bufferBase k + BitVec.ofNat 64 i)).toNat.toUInt8

end ClamsArm
