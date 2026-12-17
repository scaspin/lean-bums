import ClamsSpec
import Anneal.AsmBridge.MemoryWindow

namespace ClamsAnneal

open Clams Trusted.MirAst Trusted.MirSemantics Anneal.ByteSubLens
open Anneal.AsmBridge.FlagsAndStack Anneal.AsmBridge.MemoryWindow

structure Placement where
  region : String
  exposed : ExposedMirAlloc

def exposedMap (placements : List Placement) : List ExposedMirAlloc :=
  placements.map (·.exposed)

def _root_.Clams.AccessKind.toAnneal : AccessKind → MemAccessKind
  | .read => .read
  | .write => .write

def _root_.Clams.AccessKind.isWrite : AccessKind → Bool
  | .read => false
  | .write => true

def Backs (mem : MemoryState) (e : Contract.Extent) (p : Placement) : Prop :=
  (p.exposed.baseAddr : Int) = e.base ∧
  ∃ a, lookupMirAlloc p.exposed.allocId mem = some a ∧ a.live = true ∧
    e.length ≤ (a.bytes.length : Int) ∧ (e.kind ≠ .read → a.mutability = .mut)

def Placed (c : Contract) (θ : Valuation) (mem : MemoryState) (placements : List Placement) :
    Prop :=
  ∀ e ∈ c.declaredExtents θ, 0 < e.length → ∃ p ∈ placements, Backs mem e p

theorem foldr_or_of_mem {α : Type} (f : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → f x = true →
      l.foldr (fun y acc => f y || acc) false = true := by
  intro l
  induction l with
  | nil => intro x h; cases h
  | cons y ys ih =>
    intro x hMem hx
    cases hMem with
    | head => simp [List.foldr_cons, hx]
    | tail _ h => simp [List.foldr_cons, ih x h hx]

theorem entriesWf_mem (m : MemoryState) (spec : AsmStackSpec) (prot : ByteInterval) :
    ∀ (map : List ExposedMirAlloc), exposedEntriesWf m spec prot map = true →
      ∀ exp ∈ map, ∃ a, lookupMirAlloc exp.allocId m = some a ∧
        exposedBaseValid spec exp.baseAddr a.alignLog2 = true ∧
        addrRangeFitsPointerBits spec exp.baseAddr a.bytes.length = true ∧
        byteIntervalsDisjoint ⟨exp.baseAddr, a.bytes.length⟩ prot = true := by
  intro map
  induction map with
  | nil => intro _ exp h; cases h
  | cons x xs ih =>
    intro hWf exp hMem
    unfold exposedEntriesWf at hWf ih
    simp only [List.foldr_cons] at hWf
    split at hWf
    · simp at hWf
    · rename_i a hLook
      split at hWf
      · simp at hWf
      · simp only [Bool.and_eq_true] at hWf
        cases hMem with
        | head => exact ⟨a, hLook, hWf.1.1.1.1, hWf.1.1.1.2, hWf.1.1.2⟩
        | tail _ h => exact ih hWf.2 exp h

theorem resolve_of_mem (m : MemoryState) (map : List ExposedMirAlloc) (addr len : Nat)
    (isWrite : Bool) (exp : ExposedMirAlloc) (hMem : exp ∈ map) (hAddr : 0 < addr)
    (hHere : (Nat.ble exp.baseAddr addr &&
      mirMemPermitsAccess m exp.allocId (addr - exp.baseAddr) len isWrite) = true) :
    resolveExposedMirAccess m map addr len isWrite = true := by
  unfold resolveExposedMirAccess
  simp only [Bool.and_eq_true, Nat.blt_eq]
  exact ⟨hAddr, foldr_or_of_mem
    (fun e => Nat.ble e.baseAddr addr &&
      mirMemPermitsAccess m e.allocId (addr - e.baseAddr) len isWrite) map exp hMem hHere⟩

theorem declared_access_valid (c : Contract) (θ : Valuation) (mem : MemoryState)
    (spec : AsmStackSpec) (opts : InlineAsmOptions) (entrySp curSp frame : Nat)
    (placements : List Placement) (access : Contract.Access) (addr : Nat)
    (e : Contract.Extent)
    (hWf : ExposedWindowMapWf mem spec entrySp frame (exposedMap placements) = true)
    (hOpts : validInlineAsmOptions opts = true) (hNomem : opts.nomem = false)
    (hReadonly : access.kind = .write → opts.readonly = false)
    (hCurLo : entrySp - spec.stackHeadroomBytes ≤ curSp) (hCurHi : curSp ≤ entrySp)
    (hPlaced : Placed c θ mem placements)
    (hExtent : e ∈ c.declaredExtents θ) (hContains : e.Contains access)
    (hWidth : 0 < access.width) (hAddr : (addr : Int) = access.address) :
    asmStackAccessValid spec opts mem entrySp curSp frame (exposedMap placements)
      ⟨addr, access.width, access.kind.toAnneal⟩ = true := by
  obtain ⟨hPermits, hLow, hHigh⟩ := hContains
  have hPositive : 0 < e.length := by omega
  obtain ⟨p, hP, hBase, a, hLook, hLive, hLength, hMut⟩ := hPlaced e hExtent hPositive
  simp only [ExposedWindowMapWf, Bool.and_eq_true] at hWf
  obtain ⟨⟨hRegFit, _⟩, hEntries⟩ := hWf
  have hExpMem : p.exposed ∈ exposedMap placements := List.mem_map_of_mem hP
  obtain ⟨a', hLook', hBaseValid, hFits, hDisjoint⟩ :=
    entriesWf_mem mem spec _ _ hEntries p.exposed hExpMem
  rw [hLook] at hLook'
  cases hLook'
  simp [exposedBaseValid] at hBaseValid
  simp only [addrRangeFitsPointerBits, Bool.and_eq_true, Nat.blt_eq] at hFits
  have hAddrPos : 0 < addr := by omega
  have hAccessFits : addrRangeFitsPointerBits spec addr access.width = true := by
    simp only [addrRangeFitsPointerBits, Bool.and_eq_true, Nat.blt_eq]
    omega
  have hAccessDisjoint : byteIntervalsDisjoint ⟨addr, access.width⟩
      (protectedStackRegion spec entrySp frame) = true := by
    simp only [byteIntervalsDisjoint, rangesDisjoint, Bool.or_eq_true, Nat.ble_eq] at hDisjoint ⊢
    omega
  have hResolve : resolveExposedMirAccess mem (exposedMap placements) addr access.width
      access.kind.isWrite = true := by
    apply resolve_of_mem mem _ addr access.width _ p.exposed hExpMem hAddrPos
    simp only [mirMemPermitsAccess, hLook, Bool.and_eq_true, Nat.ble_eq, hLive, true_and]
    refine ⟨by omega, ?_, by omega⟩
    cases hKind : access.kind with
    | read => rfl
    | write =>
      have hNotRead : e.kind ≠ .read := by
        intro hRead
        rw [hRead, hKind] at hPermits
        exact absurd hPermits (by decide)
      simp [AccessKind.isWrite, hMut hNotRead]
  have hStackLo : Nat.ble (entrySp - spec.stackHeadroomBytes) curSp = true := by
    simp only [Nat.ble_eq]; exact hCurLo
  have hStackHi : Nat.ble curSp entrySp = true := by
    simp only [Nat.ble_eq]; exact hCurHi
  unfold asmStackAccessValid
  cases hKind : access.kind with
  | read =>
    rw [hKind] at hResolve
    simp [AccessKind.toAnneal, hOpts, hRegFit, hAccessFits, hStackLo, hStackHi, hNomem,
      hAccessDisjoint]
    exact hResolve
  | write =>
    rw [hKind] at hResolve
    simp [AccessKind.toAnneal, hOpts, hRegFit, hAccessFits, hStackLo, hStackHi, hNomem,
      hReadonly hKind, hAccessDisjoint]
    exact hResolve

theorem frame_access_valid (c : Contract) (m : MachineView) (mem : MemoryState)
    (spec : AsmStackSpec) (opts : InlineAsmOptions) (entrySp frame : Nat)
    (placements : List Placement) (access : Contract.Access) (addr curSp : Nat)
    (hFrameFits : stackRegionFitsPointerBits spec entrySp frame = true)
    (hOpts : validInlineAsmOptions opts = true) (hNomem : opts.nomem = false)
    (hNostack : opts.nostack = false)
    (hReadonly : access.kind = .write → opts.readonly = false)
    (hIsa : c.isa = .aarch64) (hEntry : m.sp c.isa = entrySp)
    (hNoStackArguments : c.stackArgumentBytes = 0)
    (hRedZone : (c.redZone : Int) ≤ spec.redZoneBytes) (hRedZoneFits : spec.redZoneBytes ≤ curSp)
    (hCur : (curSp : Int) = access.sp) (hCurLo : entrySp - spec.stackHeadroomBytes ≤ curSp)
    (hCurHi : curSp ≤ entrySp) (hDepth : entrySp - spec.stackHeadroomBytes ≤ addr)
    (hFrame : c.InStackFrame m access)
    (hWidth : 0 < access.width) (hAddr : (addr : Int) = access.address) :
    asmStackAccessValid spec opts mem entrySp curSp frame (exposedMap placements)
      ⟨addr, access.width, access.kind.toAnneal⟩ = true := by
  obtain ⟨hTop, hBottom⟩ := hFrame
  have hBottom := hBottom hIsa
  rw [hEntry, hNoStackArguments] at hTop
  rw [hEntry] at hBottom
  simp only [stackRegionFitsPointerBits, Bool.and_eq_true, Nat.blt_eq] at hFrameFits
  have hMin : min access.sp (entrySp : Int) = access.sp := by omega
  rw [hMin] at hBottom
  have hAccessFits : addrRangeFitsPointerBits spec addr access.width = true := by
    simp only [addrRangeFitsPointerBits, Bool.and_eq_true, Nat.blt_eq]
    omega
  have hTouchesStack : byteIntervalsDisjoint ⟨addr, access.width⟩
      (protectedStackRegion spec entrySp frame) = false := by
    apply Bool.eq_false_iff.mpr
    intro hDisjoint
    simp only [byteIntervalsDisjoint, rangesDisjoint, protectedStackRegion, Bool.or_eq_true,
      Nat.ble_eq] at hDisjoint
    omega
  have hLoAddr : Nat.ble (entrySp - spec.stackHeadroomBytes) addr = true := by
    simp only [Nat.ble_eq]; exact hDepth
  have hEnd : Nat.ble (addr + access.width) entrySp = true := by
    simp only [Nat.ble_eq]; omega
  have hRedZoneCur : Nat.ble spec.redZoneBytes curSp = true := by
    simp only [Nat.ble_eq]; exact hRedZoneFits
  have hRedZoneAddr : Nat.ble (curSp - spec.redZoneBytes) addr = true := by
    simp only [Nat.ble_eq]; omega
  have hStackLo : Nat.ble (entrySp - spec.stackHeadroomBytes) curSp = true := by
    simp only [Nat.ble_eq]; exact hCurLo
  have hStackHi : Nat.ble curSp entrySp = true := by
    simp only [Nat.ble_eq]; exact hCurHi
  have hRegFit : stackRegionFitsPointerBits spec entrySp frame = true := by
    simp only [stackRegionFitsPointerBits, Bool.and_eq_true, Nat.blt_eq]; omega
  unfold asmStackAccessValid
  cases hKind : access.kind with
  | read =>
    simp [AccessKind.toAnneal, hOpts, hRegFit, hAccessFits, hStackLo, hStackHi, hNomem,
      hTouchesStack, hLoAddr, hEnd, hNostack, hRedZoneCur, hRedZoneAddr]
  | write =>
    simp [AccessKind.toAnneal, hOpts, hRegFit, hAccessFits, hStackLo, hStackHi, hNomem,
      hReadonly hKind, hTouchesStack, hLoAddr, hEnd, hNostack, hRedZoneCur, hRedZoneAddr]

theorem rowExtents_nil (c : Contract) (θ : Valuation) (m : MachineView)
    (hRows : c.pointerElements = []) : c.rowExtents θ m = [] := by
  simp [Contract.rowExtents, hRows]

theorem safe_run_is_anneal_valid (c : Contract) (runs : MachineView → Behaviour → Prop)
    (hSafe : c.Safe (fun _ _ => []) runs) (hRows : c.pointerElements = [])
    (θ : Valuation) (m : MachineView) (hDescribes : c.Describes θ m)
    (b : Behaviour) (hRun : runs m b)
    (mem : MemoryState) (spec : AsmStackSpec) (opts : InlineAsmOptions) (entrySp frame : Nat)
    (placements : List Placement)
    (hWf : ExposedWindowMapWf mem spec entrySp frame (exposedMap placements) = true)
    (hOpts : validInlineAsmOptions opts = true) (hNomem : opts.nomem = false)
    (hNostack : opts.nostack = false) (hReadonly : opts.readonly = false)
    (hIsa : c.isa = .aarch64) (hEntry : m.sp c.isa = entrySp)
    (hNoStackArguments : c.stackArgumentBytes = 0)
    (hRedZone : (c.redZone : Int) ≤ spec.redZoneBytes)
    (hPlaced : Placed c θ mem placements) :
    ∀ access ∈ b.accesses, ∀ addr curSp : Nat,
      (addr : Int) = access.address → (curSp : Int) = access.sp → 0 < access.width →
      entrySp - spec.stackHeadroomBytes ≤ curSp → curSp ≤ entrySp →
      spec.redZoneBytes ≤ curSp →
      (c.InStackFrame m access → entrySp - spec.stackHeadroomBytes ≤ addr) →
      asmStackAccessValid spec opts mem entrySp curSp frame (exposedMap placements)
        ⟨addr, access.width, access.kind.toAnneal⟩ = true := by
  intro access hAccess addr curSp hAddr hCur hWidth hCurLo hCurHi hRedZoneFits hDepth
  have hAllowed := (hSafe θ m hDescribes b hRun).1 access hAccess
  have hFrameFits : stackRegionFitsPointerBits spec entrySp frame = true := by
    simp only [ExposedWindowMapWf, Bool.and_eq_true] at hWf
    exact hWf.1.1
  rcases hAllowed with hFrame | ⟨e, hMem, hContains⟩
  · exact frame_access_valid c m mem spec opts entrySp frame placements access addr curSp
      hFrameFits hOpts hNomem hNostack (fun _ => hReadonly) hIsa hEntry hNoStackArguments
      hRedZone hRedZoneFits hCur hCurLo hCurHi (hDepth hFrame) hFrame hWidth hAddr
  · rw [rowExtents_nil c θ m hRows] at hMem
    simp only [List.append_nil] at hMem
    exact declared_access_valid c θ mem spec opts entrySp curSp frame placements access addr e
      hWf hOpts hNomem (fun _ => hReadonly) hCurLo hCurHi hPlaced hMem hContains hWidth hAddr

end ClamsAnneal
