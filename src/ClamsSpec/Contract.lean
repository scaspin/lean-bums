import ClamsSpec.Term

namespace Clams

inductive Isa where
  | aarch64 | x86_64
  deriving DecidableEq, Repr, Inhabited

inductive RegionKind where
  | read | write | rw
  deriving DecidableEq, Repr, Inhabited

inductive AccessKind where
  | read | write
  deriving DecidableEq, Repr, Inhabited

def RegionKind.permits : RegionKind → AccessKind → Bool
  | .read, .write => false
  | _, _ => true

inductive Location where
  | reg (name : String)
  | stack (offset : Int)
  deriving DecidableEq, Repr, Inhabited

def Isa.argumentRegisters : Isa → List String
  | .aarch64 => ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
  | .x86_64 => ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]

def Isa.argumentLocation (isa : Isa) (index : Nat) : Location :=
  let registers := isa.argumentRegisters
  match registers[index]? with
  | some name => .reg name
  | none =>
    match isa with
    | .aarch64 => .stack (8 * (index - registers.length : Nat))
    | .x86_64 => .stack (8 * (index - registers.length + 1 : Nat))

def Isa.returnRegister : Isa → String
  | .aarch64 => "x0"
  | .x86_64 => "rax"

def Isa.resultPointerRegister : Isa → String
  | .aarch64 => "x8"
  | .x86_64 => "rdi"

def Isa.resultPointerTakesAnArgument : Isa → Bool
  | .aarch64 => false
  | .x86_64 => true

def Isa.calleeSaved : Isa → List String
  | .aarch64 =>
    ["x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29",
     "d8", "d9", "d10", "d11", "d12", "d13", "d14", "d15"]
  | .x86_64 => ["rbx", "rbp", "r12", "r13", "r14", "r15"]

structure Region where
  kind : RegionKind
  name : String
  length : Term
  deriving DecidableEq, Repr, Inhabited

structure Cell where
  region : String
  offset : Int
  width : Nat
  value : Term
  deriving DecidableEq, Repr, Inhabited

structure ElementFact where
  region : String
  index : Int
  size : Nat
  symbol : String
  deriving DecidableEq, Repr, Inhabited

structure ElementRange where
  region : String
  width : Nat
  signed : Bool
  rel : Rel
  bound : Term
  field : Option (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

structure IndexedFact where
  region : String
  label : String
  base : Int
  stride : Int
  first : Term
  stop : Term
  width : Nat
  signed : Bool
  rel : Rel
  bound : Term
  deriving DecidableEq, Repr, Inhabited

inductive ReturnView where
  | whole
  | unsigned (bits : Nat)
  | signed (bits : Nat)
  deriving DecidableEq, Repr, Inhabited

structure ReturnCondition where
  description : String
  view : ReturnView
  allowed : List (Term × Term)
  deriving DecidableEq, Repr, Inhabited

structure PointerElements where
  array : String
  rows : String
  deriving DecidableEq, Repr, Inhabited

structure Contract where
  isa : Isa
  symbol : String
  rejects : Bool := false
  regions : List Region := []
  entry : List (Location × Term) := []
  argumentShift : Nat := 0
  cells : List Cell := []
  fields : List Cell := []
  elementFacts : List ElementFact := []
  elementRanges : List ElementRange := []
  indexedFacts : List IndexedFact := []
  pointerElements : List PointerElements := []
  invariants : List Cmp := []
  pins : List (String × Int) := []
  returnConditions : List ReturnCondition := []
  redZone : Nat := 0
  stackAlignment : Option Int := none
  deriving Repr, Inhabited

abbrev Lowering := StateM Contract

namespace Lowering

def addRegion (kind : RegionKind) (base : String) (length : Term) : Lowering Unit :=
  modify fun c => { c with regions := c.regions ++ [⟨kind, base, length⟩] }

def addAbstract (register : String) (value : Term) : Lowering Unit :=
  modify fun c => { c with entry := c.entry ++ [(.reg register, value)] }

def addImmediate (register : String) (value : Nat) : Lowering Unit :=
  addAbstract register (.imm value)

def addAbstractExpressionFrom (argument : Nat) (value : Term) : Lowering Unit :=
  modify fun c =>
    { c with entry := c.entry ++ [(c.isa.argumentLocation (argument + c.argumentShift), value)] }

def addAbstractFrom (argument : Nat) (symbol : String) : Lowering Unit :=
  addAbstractExpressionFrom argument (.sym symbol)

def addAbstractToMemorySized (region : String) (offset : Int) (value : Term) (width : Nat) :
    Lowering Unit :=
  modify fun c => { c with cells := c.cells ++ [⟨region, offset, width, value⟩] }

def addAbstractToMemory (region : String) (offset : Int) (value : Term) : Lowering Unit :=
  addAbstractToMemorySized region offset value 8

def addField (region : String) (offset : Int) (width : Nat) (value : Term) : Lowering Unit :=
  modify fun c => { c with fields := c.fields ++ [⟨region, offset, width, value⟩] }

def addElementFact (region : String) (index : Int) (size : Nat) (symbol : String) :
    Lowering Unit :=
  modify fun c => { c with elementFacts := c.elementFacts ++ [⟨region, index, size, symbol⟩] }

def addElementRange (region : String) (size : Nat) (signed : Bool) (rel : Rel) (bound : Term) :
    Lowering Unit :=
  modify fun c =>
    { c with elementRanges := c.elementRanges ++ [⟨region, size, signed, rel, bound, none⟩] }

def addElementFieldRange (region : String) (size : Nat) (rel : Rel) (bound : Term)
    (field : Nat × Nat) : Lowering Unit :=
  modify fun c =>
    { c with elementRanges := c.elementRanges ++ [⟨region, size, false, rel, bound, some field⟩] }

def addIndexedFact (fact : IndexedFact) : Lowering Unit :=
  modify fun c => { c with indexedFacts := c.indexedFacts ++ [fact] }

def addPointerElements (array rows : String) : Lowering Unit :=
  modify fun c => { c with pointerElements := c.pointerElements ++ [⟨array, rows⟩] }

def addInvariant (condition : Cmp) : Lowering Unit :=
  modify fun c => { c with invariants := c.invariants ++ [condition] }

def pin (symbol : String) (value : Int) : Lowering Unit :=
  modify fun c => { c with pins := c.pins ++ [(symbol, value)] }

def requireOfReturnValue (condition : ReturnCondition) : Lowering Unit :=
  modify fun c => { c with returnConditions := c.returnConditions ++ [condition] }

def returnThroughPointer (region : String) (bytes : Nat) : Lowering Unit := do
  let c ← get
  addAbstract c.isa.resultPointerRegister (.sym region)
  addRegion .write region (.imm bytes)
  if c.isa.resultPointerTakesAnArgument then
    modify fun c => { c with argumentShift := 1 }
    requireOfReturnValue ⟨"the address of the result it was passed", .whole, [(.sym region, .sym region)]⟩

def allowRedZone (bytes : Nat) : Lowering Unit :=
  modify fun c => { c with redZone := bytes }

def changeAlignment (value : Int) : Lowering Unit :=
  modify fun c => { c with stackAlignment := some value }

def rejects : Lowering Unit :=
  modify fun c => { c with rejects := true }

end Lowering

def Contract.lower (isa : Isa) (symbol : String) (steps : Lowering Unit) : Contract :=
  (steps.run { isa, symbol }).2

end Clams
