import ClamsSpec.Contract

namespace Clams

def wordModulus : Int := 2 ^ 64

def largestObjectBytes : Int := 2 ^ 63 - 1

def lowestMappedAddress : Int := 4096

structure MachineView where
  reg : String → Int
  load : Int → Nat → Int

def MachineView.sp (m : MachineView) (isa : Isa) : Int :=
  match isa with
  | .aarch64 => m.reg "sp"
  | .x86_64 => m.reg "rsp"

def MachineView.at (m : MachineView) (isa : Isa) : Location → Int
  | .reg name => m.reg name
  | .stack offset => m.load (m.sp isa + offset) 8

def lastBinding {α β : Type} [DecidableEq α] (bindings : List (α × β)) (key : α) : Option β :=
  (bindings.reverse.find? (·.1 = key)).map (·.2)

def view (signed : Bool) (width : Nat) (bits : Int) : Int :=
  if signed then Bits.sext (8 * width) bits else Bits.zext (8 * width) bits

namespace Contract

variable (c : Contract) (θ : Valuation) (m : MachineView)

def regionBase (name : String) : Int := θ name

def regionLength (name : String) : Option Int :=
  (c.regions.reverse.find? (·.name = name)).bind (·.length.eval θ)

def Region.WellPlaced (r : Region) : Prop :=
  (∀ s ∈ r.length.symbols, 0 ≤ θ s) ∧ 0 ≤ θ r.name ∧
  ∀ len, r.length.eval θ = some len →
    len ≤ largestObjectBytes ∧ θ r.name + len ≤ wordModulus - 1 ∧
    (0 < len → lowestMappedAddress ≤ θ r.name)

def CellHolds (cell : Cell) : Prop :=
  ∀ v, cell.value.eval θ = some v →
    m.load (θ cell.region + cell.offset) cell.width = Bits.zext (8 * cell.width) v

def cellKey (cell : Cell) : String × Int := (cell.region, cell.offset)

def EntryHolds : Prop :=
  ∀ loc t, lastBinding c.entry loc = some t →
    ∀ v, t.eval θ = some v → m.at c.isa loc = Bits.zext 64 v

def CellsHold : Prop :=
  ∀ cell ∈ c.cells, lastBinding (c.cells.map fun k => (cellKey k, k)) (cellKey cell) = some cell →
    CellHolds θ m cell

def ElementRange.Holds (r : ElementRange) : Prop :=
  ∀ len, regionLength c θ r.region = some len →
  ∀ k : Nat, ((k + 1) * r.width : Int) ≤ len →
    let bits := m.load (θ r.region + k * r.width) r.width
    let element := match r.field with
      | none => view r.signed r.width bits
      | some (shift, width) => Bits.zext width (Bits.zext (8 * r.width) bits / 2 ^ shift)
    ∀ bound, r.bound.eval θ = some bound → r.rel.holds element bound = true

def IndexedFact.Holds (f : IndexedFact) : Prop :=
  ∀ first stop bound, f.first.eval θ = some first → f.stop.eval θ = some stop →
    f.bound.eval θ = some bound →
    ∀ k : Int, first ≤ k → k < stop →
      f.rel.holds (view f.signed f.width (m.load (θ f.region + f.base + k * f.stride) f.width))
        bound = true

def rowPointers (p : PointerElements) : List Int :=
  match regionLength c θ p.array with
  | some len => (List.range (len / 8).toNat).map fun (k : Nat) => m.load (θ p.array + 8 * (k : Int)) 8
  | none => []

def RowsWellPlaced (p : PointerElements) : Prop :=
  ∀ rowLength, regionLength c θ p.rows = some rowLength →
    ∀ row ∈ rowPointers c θ m p, 0 ≤ row ∧ row + rowLength ≤ wordModulus - 1

def RegionsDisjoint : Prop :=
  ∀ r ∈ c.regions, ∀ s ∈ c.regions, r.name ≠ s.name → (r.kind ≠ .read ∨ s.kind ≠ .read) →
    ∀ lr ls, r.length.eval θ = some lr → s.length.eval θ = some ls → 0 < lr → 0 < ls →
      θ r.name + lr ≤ θ s.name ∨ θ s.name + ls ≤ θ r.name

def Describes : Prop :=
  (∀ r ∈ c.regions, Region.WellPlaced θ r) ∧
  (∀ i ∈ c.invariants, i.Assumed θ) ∧
  (∀ p ∈ c.pins, θ p.1 = p.2) ∧
  EntryHolds c θ m ∧
  CellsHold c θ m ∧
  (∀ f ∈ c.fields, CellHolds θ m f) ∧
  (∀ e ∈ c.elementFacts,
    m.load (θ e.region + e.index * e.size) e.size = Bits.zext (8 * e.size) (θ e.symbol)) ∧
  (∀ r ∈ c.elementRanges, ElementRange.Holds c θ m r) ∧
  (∀ f ∈ c.indexedFacts, IndexedFact.Holds θ m f) ∧
  (∀ p ∈ c.pointerElements, RowsWellPlaced c θ m p) ∧
  RegionsDisjoint c θ

structure Extent where
  kind : RegionKind
  base : Int
  length : Int
  deriving DecidableEq, Repr

def rowsRegions : List String := c.pointerElements.map (·.rows)

def declaredExtents : List Extent :=
  c.regions.filterMap fun r =>
    if rowsRegions c |>.contains r.name then none
    else (r.length.eval θ).map fun len => ⟨r.kind, θ r.name, len⟩

def rowExtents : List Extent :=
  c.pointerElements.flatMap fun p =>
    match c.regions.reverse.find? (·.name = p.rows), regionLength c θ p.rows with
    | some rows, some len => (rowPointers c θ m p).map fun row => ⟨rows.kind, row, len⟩
    | _, _ => []

def stackArgumentBytes : Int :=
  c.entry.foldl (fun top binding =>
    match binding.1 with
    | .stack offset => max top (offset + 8)
    | .reg _ => top) (match c.isa with | .aarch64 => 0 | .x86_64 => 8)

structure Access where
  kind : AccessKind
  address : Int
  width : Nat
  sp : Int

def Extent.Contains (e : Extent) (a : Access) : Prop :=
  e.kind.permits a.kind = true ∧ e.base ≤ a.address ∧ a.address + a.width ≤ e.base + e.length

instance (e : Extent) (a : Access) : Decidable (e.Contains a) := by
  unfold Extent.Contains; infer_instance

def InStackFrame (a : Access) : Prop :=
  a.address + a.width ≤ m.sp c.isa + stackArgumentBytes c ∧
  (c.isa = .aarch64 → min a.sp (m.sp c.isa) - c.redZone ≤ a.address)

instance (a : Access) : Decidable (InStackFrame c m a) := by
  unfold InStackFrame; infer_instance

def Allows (statics : List Extent) (a : Access) : Prop :=
  InStackFrame c m a ∨
  ∃ e ∈ declaredExtents c θ ++ rowExtents c θ m ++ statics, e.Contains a

instance (statics : List Extent) (a : Access) : Decidable (Allows c θ m statics a) := by
  unfold Allows; infer_instance

def ReturnCondition.Met (r : ReturnCondition) (returned : Int) : Prop :=
  let seen := match r.view with
    | .whole => returned
    | .unsigned bits => Bits.zext bits returned
    | .signed bits => Bits.sext bits returned
  ∃ bounds ∈ r.allowed, ∀ low high, bounds.1.eval θ = some low → bounds.2.eval θ = some high →
    low ≤ seen ∧ seen ≤ high

def Returns (exit : MachineView) : Prop :=
  (∀ r ∈ c.returnConditions, ReturnCondition.Met θ r (exit.reg c.isa.returnRegister)) ∧
  (∀ r ∈ c.isa.calleeSaved, exit.reg r = m.reg r)

def StackClear (reserve : Nat) : Prop :=
  (reserve : Int) ≤ m.sp c.isa ∧ m.sp c.isa + stackArgumentBytes c < wordModulus ∧
  ∀ e ∈ declaredExtents c θ, 0 < e.length →
    e.base + e.length ≤ m.sp c.isa - reserve ∨ m.sp c.isa ≤ e.base

end Contract

structure Behaviour where
  accesses : List Contract.Access
  exit : Option MachineView

def Contract.Safe (c : Contract) (statics : Valuation → MachineView → List Contract.Extent)
    (runs : MachineView → Behaviour → Prop) : Prop :=
  ∀ θ m, c.Describes θ m → ∀ b, runs m b →
    (∀ a ∈ b.accesses, c.Allows θ m (statics θ m) a) ∧
    ∀ exit, b.exit = some exit → c.Returns θ m exit

def Contract.SafeOnStack (c : Contract) (reserve : Nat)
    (statics : Valuation → MachineView → List Contract.Extent)
    (runs : MachineView → Behaviour → Prop) : Prop :=
  ∀ θ m, c.Describes θ m → c.StackClear θ m reserve → ∀ b, runs m b →
    (∀ a ∈ b.accesses, c.Allows θ m (statics θ m) a) ∧
    ∀ exit, b.exit = some exit → c.Returns θ m exit

end Clams
