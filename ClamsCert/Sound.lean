import ClamsCert.Check
import ClamsCert.Mem
import ClamsArm.Machine

namespace ClamsCert

open ClamsArm Clams

structure Rel (reserve : Nat) (env : Env) (σ : AState) (s : State) : Prop where
  regs : ∀ k l, k < 31 → σ.regs k = some l → Cg (s.x k).toNat (l.eval env)
  sp : ∀ l, σ.sp = some l → Cg s.sp.toNat (l.eval env)
  slots : ∀ o l, (o, l) ∈ σ.slots → -(reserve : Int) ≤ o ∧ o + 8 ≤ 0 ∧
    ∀ a : BitVec 64, (a.toNat : Int) = env.sp + o → Cg (readBytes s.mem a 8).toNat (l.eval env)

def Value (env : Env) (v : Option Lin) (x : BitVec 64) : Prop :=
  ∀ l, v = some l → Cg x.toNat (l.eval env)

theorem Value.ofNone {env : Env} {x : BitVec 64} : Value env none x := by
  intro l h; cases h

theorem Value.ofSome {env : Env} {l : Lin} {x : BitVec 64} (h : Cg x.toNat (l.eval env)) :
    Value env (some l) x := by
  intro l' e; cases e; exact h

variable {r : Nat} {env : Env} {σ : AState} {s : State}

theorem Rel.withPc (h : Rel r env σ s) (pc : Nat) : Rel r env σ { s with pc } :=
  ⟨h.regs, h.sp, h.slots⟩

theorem Rel.withFlags (h : Rel r env σ s) (flags : Flags) : Rel r env σ { s with flags } :=
  ⟨h.regs, h.sp, h.slots⟩

theorem Rel.next (h : Rel r env σ s) : Rel r env σ s.next := ⟨h.regs, h.sp, h.slots⟩

theorem readX_sound (h : Rel r env σ s) (n : Nat) : Value env (σ.readX n) (s.readX n) := by
  intro l hl
  unfold AState.readX at hl
  unfold State.readX
  by_cases h31 : n = 31
  · simp only [h31, ite_true, Option.some.injEq] at hl ⊢
    subst hl
    rw [Lin.eval_ofConst]
    exact Cg.refl 0
  · simp only [h31, ite_false] at hl ⊢
    by_cases hlt : n < 31
    · simp only [hlt, ite_true] at hl
      exact h.regs n l hlt hl
    · simp only [hlt, ite_false] at hl
      cases hl

theorem readXorSp_sound (h : Rel r env σ s) (n : Nat) :
    Value env (σ.readXorSp n) (s.readXorSp n) := by
  intro l hl
  unfold AState.readXorSp at hl
  unfold State.readXorSp
  by_cases h31 : n = 31
  · simp only [h31, ite_true] at hl ⊢
    exact h.sp l hl
  · simp only [h31, ite_false] at hl ⊢
    by_cases hlt : n < 31
    · simp only [hlt, ite_true] at hl
      exact h.regs n l hlt hl
    · simp only [hlt, ite_false] at hl
      cases hl

theorem writeX_sound (h : Rel r env σ s) (n : Nat) {v : Option Lin} {x : BitVec 64}
    (hv : Value env v x) : Rel r env (σ.writeX n v) (s.writeX n x) := by
  unfold AState.writeX State.writeX
  by_cases h31 : n = 31
  · simp only [h31, ite_true]; exact h
  · simp only [h31, ite_false]
    refine ⟨?_, h.sp, h.slots⟩
    intro k l hk hl
    by_cases hkn : k = n
    · simp only [hkn, ite_true] at hl ⊢; exact hv l hl
    · simp only [hkn, ite_false] at hl ⊢; exact h.regs k l hk hl

theorem writeXorSp_sound (h : Rel r env σ s) (n : Nat) {v : Option Lin} {x : BitVec 64}
    (hv : Value env v x) : Rel r env (σ.writeXorSp n v) (s.writeXorSp n x) := by
  unfold AState.writeXorSp State.writeXorSp
  by_cases h31 : n = 31
  · simp only [h31, ite_true]
    exact ⟨h.regs, hv, h.slots⟩
  · simp only [h31, ite_false]
    refine ⟨?_, h.sp, h.slots⟩
    intro k l hk hl
    by_cases hkn : k = n
    · simp only [hkn, ite_true] at hl ⊢; exact hv l hl
    · simp only [hkn, ite_false] at hl ⊢; exact h.regs k l hk hl

theorem Value.add {a b : Option Lin} {x y : BitVec 64} (ha : Value env a x) (hb : Value env b y) :
    Value env (addOpt a b) (x + y) := by
  intro l hl
  cases a with
  | none => cases hl
  | some p =>
    cases b with
    | none => cases hl
    | some q =>
      cases hl
      rw [Lin.eval_add]
      exact (toNat_add x y).trans ((ha p rfl).add (hb q rfl))

theorem offset_sound (s : State) (o : Offset) : Value env (offsetLin o) (s.offsetValue o) := by
  intro l hl
  cases o with
  | imm v =>
    simp only [offsetLin, Option.some.injEq] at hl
    subst hl
    rw [Lin.eval_ofConst]
    exact toNat_ofInt v
  | reg _ _ => cases hl

theorem effective_sound (h : Rel r env σ s) (a : Address) :
    Value env (σ.effective a).address (s.effective a).address ∧
    Rel r env (σ.applyWriteback a (σ.effective a)) (s.applyWriteback a (s.effective a)) := by
  have hb := readXorSp_sound h a.base
  have hsum := Value.add hb (offset_sound s a.offset)
  unfold AState.effective State.effective AState.applyWriteback State.applyWriteback
  cases a.index with
  | offset => exact ⟨hsum, h⟩
  | pre => exact ⟨hsum, writeXorSp_sound h a.base hsum⟩
  | post => exact ⟨hb, writeXorSp_sound h a.base hsum⟩

theorem applyWriteback_mem (s : State) (a : Address) :
    (s.applyWriteback a (s.effective a)).mem = s.mem := by
  unfold State.applyWriteback
  split
  · rfl
  · unfold State.writeXorSp; split <;> rfl

structure Ctx (setup : Setup) (θ : Valuation) (s₀ : State) : Prop where
  isa : setup.contract.isa = .aarch64
  rows : setup.contract.pointerElements = []
  describes : setup.contract.Describes θ (ClamsArm.view s₀)
  clear : setup.contract.StackClear θ (ClamsArm.view s₀) setup.reserve

def envOf (θ : Valuation) (s₀ : State) : Env := ⟨θ, fun k => (s₀.x k).toNat, s₀.sp.toNat⟩

theorem view_sp (s : State) : (ClamsArm.view s).sp .aarch64 = s.sp.toNat := by
  simp [MachineView.sp, ClamsArm.view]

theorem W_eq : W = wordModulus := rfl

theorem offsetFrom_unique {l : Lin} {a b : Atom} {o o' : Int} (ha : l.offsetFrom a = some o)
    (hb : l.offsetFrom b = some o') : a = b := by
  unfold Lin.offsetFrom at ha hb
  split at ha <;> split at hb <;> try cases ha <;> try cases hb
  rename_i h1 h2
  rw [h1] at h2
  simp at h2
  exact h2

def Foot (setup : Setup) (env : Env) (addr : Lin) (A : BitVec 64) (w : Nat) : Prop :=
  (A.toNat : Int) + w < W ∧
  match addr.offsetFrom .entrySp with
  | some o => (A.toNat : Int) = env.sp + o
  | none => w = 0 ∨ ∀ o, -(setup.reserve : Int) ≤ o → o + 8 ≤ 0 →
      (A.toNat : Int) + w ≤ env.sp + o ∨ env.sp + o + 8 ≤ A.toNat

theorem accessOk_cases {setup : Setup} {kind : AccessKind} {addr : Lin} {w : Nat}
    {bsp asp : Option Lin} (hok : setup.accessOk kind addr w bsp asp = true) :
    (∃ o b a lb la, addr.offsetFrom .entrySp = some o ∧ bsp = some lb ∧
      lb.offsetFrom .entrySp = some b ∧ asp = some la ∧ la.offsetFrom .entrySp = some a ∧
      -(setup.reserve : Int) ≤ o ∧ o + w ≤ setup.contract.stackArgumentBytes ∧ b ≤ 0 ∧ a ≤ 0 ∧
      -(setup.reserve : Int) ≤ b ∧ -(setup.reserve : Int) ≤ a ∧
      min b a - setup.contract.redZone ≤ o) ∨
    (∃ reg ∈ setup.contract.regions, reg.kind.permits kind = true ∧ ∃ len off,
      reg.length = .imm len ∧ addr.offsetFrom (.sym reg.name) = some off ∧ 0 ≤ off ∧
      off + w ≤ len) := by
  unfold Setup.accessOk at hok
  rcases Bool.or_eq_true_iff.mp hok with hs | hr
  · left
    unfold Setup.stackFits at hs
    split at hs
    · rename_i o b a ho hb ha
      rcases Option.bind_eq_some_iff.mp hb with ⟨lb, hlb, hb'⟩
      rcases Option.bind_eq_some_iff.mp ha with ⟨la, hla, ha'⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨o, b, a, lb, la, ho, hlb, hb', hla, ha', by omega, by omega, by omega, by omega,
        by omega, by omega, by omega⟩
    · cases hs
  · right
    rcases List.any_eq_true.mp hr with ⟨reg, hreg, hfit⟩
    unfold Setup.regionFits at hfit
    simp only [Bool.and_eq_true] at hfit
    obtain ⟨hperm, hfit⟩ := hfit
    refine ⟨reg, hreg, hperm, ?_⟩
    split at hfit
    · rename_i len off hlen hoff
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
      refine ⟨len, off, ?_, hoff, hfit.1, hfit.2⟩
      revert hlen
      cases reg.length <;> simp [regionLengthOf]
    · cases hfit

theorem declared_mem {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {reg : Region} (hreg : reg ∈ setup.contract.regions) {len : Int} (hlen : reg.length = .imm len) :
    (⟨reg.kind, θ reg.name, len⟩ : Contract.Extent) ∈ Contract.declaredExtents setup.contract θ := by
  unfold Contract.declaredExtents Contract.rowsRegions
  rw [List.mem_filterMap]
  refine ⟨reg, hreg, ?_⟩
  simp [ctx.rows, hlen, Term.eval]

theorem access_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {σ σ' : AState} {s s' : State} (h : Rel setup.reserve (envOf θ s₀) σ s)
    (h' : Rel setup.reserve (envOf θ s₀) σ' s') {kind : AccessKind} {addr : Lin} {w : Nat}
    {A : BitVec 64} (hA : Cg A.toNat (addr.eval (envOf θ s₀)))
    (hok : setup.accessOk kind addr w σ.sp σ'.sp = true) :
    setup.contract.Allows θ (ClamsArm.view s₀) [] (access kind A w (accessSp s s')) ∧
      Foot setup (envOf θ s₀) addr A w := by
  have hclear := ctx.clear
  unfold Contract.StackClear at hclear
  rw [ctx.isa, view_sp] at hclear
  obtain ⟨hres, harg, hdisj⟩ := hclear
  have hW : W = 18446744073709551616 := rfl
  have hWM : wordModulus = 18446744073709551616 := rfl
  have hsp0 := toNat_lt s₀.sp
  have hAlt := toNat_lt A
  rcases accessOk_cases hok with
    ⟨o, b, a, lb, la, ho, hlb, hb, hla, ha, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨reg, hreg, hperm, len, off, hlen, hoff, h1, h2⟩
  · have eo := Lin.eval_offsetFrom (envOf θ s₀) addr .entrySp o ho
    have eb := Lin.eval_offsetFrom (envOf θ s₀) lb .entrySp b hb
    have ea := Lin.eval_offsetFrom (envOf θ s₀) la .entrySp a ha
    simp only [Atom.eval] at eo eb ea
    have cb := h.sp lb hlb
    have ca := h'.sp la hla
    rw [eb] at cb
    rw [ea] at ca
    rw [eo] at hA
    simp only [envOf] at cb ca hA
    have hsb := toNat_lt s.sp
    have hsa := toNat_lt s'.sp
    have xb := Cg.eq cb (by omega) hsb (by omega) (by omega)
    have xa := Cg.eq ca (by omega) hsa (by omega) (by omega)
    have xA := Cg.eq hA (by omega) hAlt (by omega) (by omega)
    refine ⟨Or.inl ?_, ?_, ?_⟩
    · unfold Contract.InStackFrame
      rw [ctx.isa, view_sp]
      simp only [access, accessSp]
      constructor
      · omega
      · intro _; omega
    · omega
    · simp only [ho, envOf]; exact xA
  · have eo := Lin.eval_offsetFrom (envOf θ s₀) addr (.sym reg.name) off hoff
    simp only [Atom.eval] at eo
    rw [eo] at hA
    simp only [envOf] at hA
    obtain ⟨_, hbase, hplace⟩ := ctx.describes.1 reg hreg
    obtain ⟨hl1, hl2, hl3⟩ := hplace len (by rw [hlen]; rfl)
    rw [← W_eq] at hl2
    have xA := Cg.eq hA (by omega) hAlt (by omega) (by omega)
    have hmem := declared_mem ctx hreg hlen
    refine ⟨Or.inr ⟨⟨reg.kind, θ reg.name, len⟩, ?_, ?_⟩, ?_, ?_⟩
    · simp only [List.append_nil]; exact List.mem_append_left _ hmem
    · simp only [Contract.Extent.Contains, access]
      exact ⟨hperm, by omega, by omega⟩
    · omega
    · cases hs : addr.offsetFrom .entrySp with
      | some o' => cases offsetFrom_unique hoff hs
      | none =>
        simp only
        by_cases hw : w = 0
        · exact Or.inl hw
        · right
          intro o ho1 ho2
          rcases hdisj _ hmem (by simp only; omega) with hd | hd
          · simp only [envOf] at hd ⊢; left; omega
          · simp only [envOf] at hd ⊢; right; omega

theorem bv_ne {a b : BitVec 64} {i j : Nat} (ha : (a.toNat : Int) + i < W)
    (hb : (b.toNat : Int) + j < W) (h : (a.toNat : Int) + i ≠ b.toNat + j) :
    a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have hW : W = 18446744073709551616 := rfl
  omega

theorem read_untouched (mem : BitVec 64 → BitVec 8) (A x a : BitVec 64) (w : Nat)
    (hA : (A.toNat : Int) + w < W) (ha : (a.toNat : Int) + 8 ≤ W)
    (hdis : (A.toNat : Int) + w ≤ a.toNat ∨ (a.toNat : Int) + 8 ≤ A.toNat) :
    readBytes (writeBytes mem A x w) a 8 = readBytes mem a 8 := by
  apply readBytes_congr
  intro i hi
  apply writeBytes_other
  intro j hj
  apply bv_ne <;> omega

theorem afterStore_regs (σ : AState) (R : Nat) (addr : Lin) (w : Nat) (v : Option Lin) :
    (σ.afterStore R addr w v).regs = σ.regs ∧ (σ.afterStore R addr w v).sp = σ.sp := by
  unfold AState.afterStore
  split <;> exact ⟨rfl, rfl⟩

theorem store_sound {setup : Setup} (h : Rel setup.reserve env σ s) (hsp : env.sp < W)
    {addr : Lin} {A : BitVec 64} {w : Nat} (hfoot : Foot setup env addr A w)
    {v : Option Lin} {x : BitVec 64} (hv : Value env v x) :
    Rel setup.reserve env (σ.afterStore setup.reserve addr w v)
      { s with mem := writeBytes s.mem A x w } := by
  obtain ⟨hregs, hsps⟩ := afterStore_regs σ setup.reserve addr w v
  refine ⟨?_, ?_, ?_⟩
  · rw [hregs]; exact h.regs
  · rw [hsps]; exact h.sp
  · intro o l hmem
    obtain ⟨hAW, hcase⟩ := hfoot
    unfold AState.afterStore at hmem
    split at hmem
    · rename_i hnone
      rw [hnone] at hcase
      obtain ⟨h1, h2, h3⟩ := h.slots o l hmem
      refine ⟨h1, h2, fun a ha => ?_⟩
      rcases hcase with hw | hall
      · subst hw; exact h3 a ha
      · have ha8 : (a.toNat : Int) + 8 ≤ W := by omega
        rw [read_untouched s.mem A x a w hAW ha8 (by rcases hall o h1 h2 with e | e <;> omega)]
        exact h3 a ha
    · rename_i offset hsome
      rw [hsome] at hcase
      rcases List.mem_append.mp hmem with hfresh | hkept
      · unfold freshSlot at hfresh
        split at hfresh
        · rename_i v' 
          split at hfresh
          · rename_i hcond
            simp only [List.mem_singleton, Prod.mk.injEq] at hfresh
            obtain ⟨rfl, rfl⟩ := hfresh
            obtain ⟨hw8, hlo, hhi⟩ := hcond
            subst hw8
            refine ⟨hlo, hhi, fun a ha => ?_⟩
            have : a = A := by
              apply BitVec.eq_of_toNat_eq
              omega
            subst this
            rw [read_write_same]
            exact hv _ rfl
          · cases hfresh
        · cases hfresh
      · unfold forgetOverlapping at hkept
        rw [List.mem_filter] at hkept
        obtain ⟨hold, hfar⟩ := hkept
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hfar
        obtain ⟨h1, h2, h3⟩ := h.slots o l hold
        refine ⟨h1, h2, fun a ha => ?_⟩
        have ha8 : (a.toNat : Int) + 8 ≤ W := by omega
        rw [read_untouched s.mem A x a w hAW ha8 (by omega)]
        exact h3 a ha

theorem loaded_sound {setup : Setup} (h : Rel setup.reserve env σ s) {addr : Lin}
    {A : BitVec 64} {w : Nat} (hfoot : Foot setup env addr A w) :
    Value env (σ.loaded addr w) (readBytes s.mem A w) := by
  intro l hl
  unfold AState.loaded at hl
  split at hl
  · rename_i hw8
    subst hw8
    split at hl
    · rename_i o ho
      obtain ⟨_, hcase⟩ := hfoot
      rw [ho] at hcase
      rcases Option.map_eq_some_iff.mp hl with ⟨q, hq, rfl⟩
      have hqmem := List.mem_of_find?_eq_some hq
      have hq1 := List.find?_some hq
      simp only [decide_eq_true_eq] at hq1
      obtain ⟨_, _, h3⟩ := h.slots q.1 q.2 hqmem
      exact h3 A (by rw [hq1]; exact hcase)
    · cases hl
  · cases hl

theorem Rel.frame (h : Rel R env σ t) {u : State} (hx : u.x = t.x) (hsp : u.sp = t.sp)
    (hm : u.mem = t.mem) : Rel R env σ u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hx]; exact h.regs
  · rw [hsp]; exact h.sp
  · rw [hm]; exact h.slots

@[simp] theorem State.writeX_pc (s : State) (n : Nat) (v : BitVec 64) : (s.writeX n v).pc = s.pc := by
  unfold State.writeX; split <;> rfl

@[simp] theorem State.writeXorSp_pc (s : State) (n : Nat) (v : BitVec 64) :
    (s.writeXorSp n v).pc = s.pc := by
  unfold State.writeXorSp; split <;> rfl

@[simp] theorem State.applyWriteback_pc (s : State) (a : Address) (e : Effective) :
    (s.applyWriteback a e).pc = s.pc := by
  unfold State.applyWriteback; split <;> simp

theorem awc_add (x y : BitVec 64) : Cg (addWithCarry x y false).1.toNat (x.toNat + y.toNat) := by
  simp only [addWithCarry, Bool.toNat_false, Nat.add_zero]
  exact (toNat_ofNat _).trans (by simp [Cg])

theorem awc_sub (x y : BitVec 64) :
    Cg (addWithCarry x (~~~y) true).1.toNat ((x.toNat : Int) - y.toNat) := by
  simp only [addWithCarry, Bool.toNat_true]
  refine (toNat_ofNat _).trans ?_
  rw [BitVec.toNat_not]
  have := y.isLt
  unfold Cg W
  omega

theorem addSub_imm_value (h : Rel R env σ s) (op : AddSubOp) (rn v : Nat) :
    Value env (symAddSub σ op .w64 rn (.imm v))
      (match op with
        | .add => (addWithCarry (s.readXorSp rn) (BitVec.ofNat 64 v) false).1
        | .sub => (addWithCarry (s.readXorSp rn) (~~~(BitVec.ofNat 64 v)) true).1) := by
  intro l hl
  simp only [symAddSub] at hl
  rcases Option.map_eq_some_iff.mp hl with ⟨l0, hl0, rfl⟩
  have hb := readXorSp_sound h rn l0 hl0
  cases op with
  | add =>
    simp only [precise, Lin.eval_add, Lin.eval_ofConst]
    exact (awc_add _ _).trans (hb.add (toNat_ofNat v))
  | sub =>
    simp only [precise, Lin.eval_sub, Lin.eval_ofConst]
    exact (awc_sub _ _).trans (hb.sub (toNat_ofNat v))

theorem addSub_reg_value (h : Rel R env σ s) (op : AddSubOp) (rn m : Nat) (shift : ShiftType)
    (amount : Nat) :
    Value env (symAddSub σ op .w64 rn (.reg m shift amount))
      (match op with
        | .add => (addWithCarry (s.readX rn) (shiftReg .w64 (s.readX m) shift amount) false).1
        | .sub =>
          (addWithCarry (s.readX rn) (~~~(shiftReg .w64 (s.readX m) shift amount)) true).1) := by
  intro l hl
  simp only [symAddSub] at hl
  split at hl
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    split at hl
    · rename_i a b ha hb'
      cases hl
      have xa := readX_sound h rn a ha
      have xb := readX_sound h m b hb'
      have hz : shiftReg .w64 (s.readX m) .lsl 0 = s.readX m := by simp [shiftReg]
      rw [hz]
      cases op with
      | add =>
        simp only [precise, Lin.eval_add]
        exact (awc_add _ _).trans (xa.add xb)
      | sub =>
        simp only [precise, Lin.eval_sub]
        exact (awc_sub _ _).trans (xa.sub xb)
    · cases hl
  · cases hl

theorem logical_value (h : Rel R env σ s) (op : LogicalOp) (setFlags : Bool) (w : Width)
    (rn : Nat) (operand : Operand) (x : BitVec 64)
    (hx : ∀ m, symLogical σ op setFlags w rn operand = σ.readX m → op = .orr → w = .w64 →
      rn = 31 → operand = .reg m .lsl 0 → x = s.readX m) :
    Value env (symLogical σ op setFlags w rn operand) x := by
  intro l hl
  unfold symLogical at hl
  split at hl
  · rename_i m shift amount
    split at hl
    · rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      rw [hx m (by simp [symLogical]) rfl rfl rfl rfl]
      exact readX_sound h m l hl
    · cases hl
  · cases hl

theorem step_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {σ : AState} {s : State} (h : Rel setup.reserve (envOf θ s₀) σ s) {i : Instr} {σ' : AState}
    (hsym : symStep setup i σ = some σ') {s' : State} {acc : List Contract.Access}
    (hexec : exec i s = some (s', acc)) :
    (∀ a ∈ acc, setup.contract.Allows θ (ClamsArm.view s₀) [] a) ∧
      Rel setup.reserve (envOf θ s₀) σ' s' ∧ s'.pc = s.pc + 1 := by
  cases i with
  | addSub op setFlags w rd rn operand =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    cases w <;> cases operand <;> cases op <;> cases setFlags <;>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec <;>
      obtain ⟨rfl, rfl⟩ := hexec <;>
      refine ⟨by simp, ?_, by simp [State.next]⟩ <;>
      simp only [isImm, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false]
    all_goals first
      | exact (writeXorSp_sound h rd (addSub_imm_value h _ rn _)).frame rfl rfl rfl
      | exact (writeX_sound h rd (addSub_imm_value h _ rn _)).frame rfl rfl rfl
      | exact (writeX_sound h rd (addSub_reg_value h _ rn _ _ _)).frame rfl rfl rfl
      | exact (writeX_sound h rd Value.ofNone).frame rfl rfl rfl
      | exact (writeXorSp_sound h rd Value.ofNone).frame rfl rfl rfl
  | addSubCarry op setFlags w rd rn rm =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    cases setFlags <;> simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec <;>
      obtain ⟨rfl, rfl⟩ := hexec <;> refine ⟨by simp, ?_, by simp [State.next]⟩ <;>
      simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      exact (writeX_sound h rd Value.ofNone).frame rfl rfl rfl
  | logical op setFlags w rd rn operand =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    cases operand <;> cases setFlags <;>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec <;>
      obtain ⟨rfl, rfl⟩ := hexec <;> refine ⟨by simp, ?_, by simp [State.next]⟩ <;>
      simp only [isImm, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false]
    all_goals first
      | refine (writeXorSp_sound h rd (logical_value h _ _ _ rn _ _ ?_)).frame rfl rfl rfl
      | refine (writeX_sound h rd (logical_value h _ _ _ rn _ _ ?_)).frame rfl rfl rfl
    all_goals
      intro m _ hop hw hrn hopd
      subst hop hw hrn
      cases hopd
      try simp [Width.trunc, State.operand, shiftReg, State.readX]
  | movz w rd value =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, ?_, by simp [State.next]⟩
    cases w
    · exact (writeX_sound h rd Value.ofNone).frame rfl rfl rfl
    · refine (writeX_sound h rd (Value.ofSome ?_)).frame rfl rfl rfl
      rw [Lin.eval_ofConst]
      exact toNat_ofNat value
  | movk w rd value shift =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | condSel op w rd rn rm cond =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | condCmp negated w rn operand nzcv cond =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, h.frame rfl rfl rfl, rfl⟩
  | mulAdd subtract w rd rn rm ra =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | mulHigh signed rd rn rm =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | shiftVar shift w rd rn rm =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | extr w rd rn rm lsb =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | bitfield signed w rd rn lsb width =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | nop =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, h.frame rfl rfl rfl, rfl⟩
  | branch _ => simp [symStep] at hsym
  | branchCond _ _ => simp [symStep] at hsym
  | compareBranch _ _ _ _ => simp [symStep] at hsym
  | testBranch _ _ _ _ => simp [symStep] at hsym
  | ret => simp [symStep] at hsym
  | load bytes signed w rt a =>
    simp only [symStep] at hsym
    split at hsym
    · rename_i hc
      simp only [Option.some.injEq] at hsym
      subst hsym
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hwb, hok⟩ := hc
      obtain ⟨hval, hrel⟩ := effective_sound h a
      cases haddr : (σ.effective a).address with
      | none => simp [Setup.accessOk?, haddr] at hok
      | some addr =>
        simp only [Setup.accessOk?, haddr] at hok
        obtain ⟨hallow, hfoot⟩ := access_sound ctx h hrel (hval addr haddr) hok
        simp only [exec, hwb, Bool.false_eq_true, ite_false, Option.some.injEq,
          Prod.mk.injEq] at hexec
        obtain ⟨rfl, rfl⟩ := hexec
        refine ⟨?_, ?_, by simp [State.next]⟩
        · intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          exact hallow
        · refine (writeX_sound hrel rt ?_).next
          cases signed <;> cases w
          · exact Value.ofNone
          · exact loaded_sound h hfoot
          · exact Value.ofNone
          · exact Value.ofNone
    · cases hsym
  | store bytes rt a =>
    simp only [symStep] at hsym
    obtain ⟨hval, hrel⟩ := effective_sound h a
    cases haddr : (σ.effective a).address with
    | none => simp [haddr] at hsym
    | some addr =>
      simp only [haddr] at hsym
      split at hsym
      · rename_i hc
        simp only [Option.some.injEq] at hsym
        subst hsym
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨hwb, hok⟩ := hc
        obtain ⟨hallow, hfoot⟩ := access_sound ctx h hrel (hval addr haddr) hok
        simp only [exec, hwb, Bool.false_eq_true, ite_false, Option.some.injEq,
          Prod.mk.injEq] at hexec
        obtain ⟨rfl, rfl⟩ := hexec
        refine ⟨?_, ?_, by simp [State.next]⟩
        · intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          exact hallow
        · have hs := store_sound hrel (toNat_lt s₀.sp) hfoot (readX_sound h rt)
          rw [applyWriteback_mem] at hs
          exact hs.next
      · cases hsym
  | loadPair w rt rt2 a =>
    simp only [symStep] at hsym
    obtain ⟨hval, hrel⟩ := effective_sound h a
    cases haddr : (σ.effective a).address with
    | none => simp [haddr] at hsym
    | some addr =>
      simp only [haddr] at hsym
      split at hsym
      · rename_i hc
        simp only [Option.some.injEq] at hsym
        subst hsym
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨⟨⟨hwb1, hwb2⟩, hne⟩, hok1⟩, hok2⟩ := hc
        have hbeq : (rt == rt2) = false := by simpa using hne
        have hA := hval addr haddr
        have hA2 : Cg ((s.effective a).address + BitVec.ofNat 64 w.bytes).toNat
            ((addr.addConst w.bytes).eval (envOf θ s₀)) := by
          rw [Lin.eval_addConst]
          exact (toNat_add _ _).trans (hA.add (toNat_ofNat _))
        obtain ⟨hallow1, hfoot1⟩ := access_sound ctx h hrel hA hok1
        obtain ⟨hallow2, hfoot2⟩ := access_sound ctx h hrel hA2 hok2
        simp only [exec, hwb1, hwb2, hbeq, Bool.or_false, Bool.false_eq_true, ite_false,
          Option.some.injEq, Prod.mk.injEq] at hexec
        obtain ⟨rfl, rfl⟩ := hexec
        refine ⟨?_, ?_, by simp [State.next]⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hallow1
          · exact hallow2
        · cases w
          · exact (writeX_sound (writeX_sound hrel rt Value.ofNone) rt2 Value.ofNone).next
          · exact (writeX_sound (writeX_sound hrel rt (loaded_sound h hfoot1)) rt2
              (loaded_sound h hfoot2)).next
      · cases hsym
  | storePair w rt rt2 a =>
    simp only [symStep] at hsym
    obtain ⟨hval, hrel⟩ := effective_sound h a
    cases haddr : (σ.effective a).address with
    | none => simp [haddr] at hsym
    | some addr =>
      simp only [haddr] at hsym
      split at hsym
      · rename_i hc
        simp only [Option.some.injEq] at hsym
        subst hsym
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨hwb1, hwb2⟩, hok1⟩, hok2⟩ := hc
        have hA := hval addr haddr
        have hA2 : Cg ((s.effective a).address + BitVec.ofNat 64 w.bytes).toNat
            ((addr.addConst w.bytes).eval (envOf θ s₀)) := by
          rw [Lin.eval_addConst]
          exact (toNat_add _ _).trans (hA.add (toNat_ofNat _))
        obtain ⟨hallow1, hfoot1⟩ := access_sound ctx h hrel hA hok1
        obtain ⟨hallow2, hfoot2⟩ := access_sound ctx h hrel hA2 hok2
        simp only [exec, hwb1, hwb2, Bool.or_false, Bool.false_eq_true, ite_false,
          Option.some.injEq, Prod.mk.injEq] at hexec
        obtain ⟨rfl, rfl⟩ := hexec
        refine ⟨?_, ?_, by simp [State.next]⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hallow1
          · exact hallow2
        · have hs1 := store_sound hrel (toNat_lt s₀.sp) hfoot1 (readX_sound h rt)
          have hs2 := store_sound hs1 (toNat_lt s₀.sp) hfoot2 (readX_sound h rt2)
          rw [applyWriteback_mem] at hs2
          exact hs2.next
      · cases hsym

theorem astep_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {σ : AState} {s : State} (h : Rel setup.reserve (envOf θ s₀) σ s) {i : Instr}
    {next : List (AState × Nat)} (hast : astep setup i σ s.pc = some next) {s' : State}
    {acc : List Contract.Access} (hexec : exec i s = some (s', acc)) :
    (∀ a ∈ acc, setup.contract.Allows θ (ClamsArm.view s₀) [] a) ∧
      ∃ q ∈ next, q.2 = s'.pc ∧ Rel setup.reserve (envOf θ s₀) q.1 s' := by
  cases i with
  | branch t =>
    simp only [astep, Option.some.injEq] at hast
    subst hast
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (σ, t), by simp, rfl, h.frame rfl rfl rfl⟩
  | branchCond c t =>
    simp only [astep, Option.some.injEq] at hast
    subst hast
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, ?_⟩
    split
    · exact ⟨(σ, t), by simp, rfl, h.frame rfl rfl rfl⟩
    · exact ⟨(σ, s.pc + 1), by simp, rfl, h.frame rfl rfl rfl⟩
  | compareBranch nz w rt t =>
    simp only [astep, Option.some.injEq] at hast
    subst hast
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, ?_⟩
    split
    · exact ⟨(σ, t), by simp, rfl, h.frame rfl rfl rfl⟩
    · exact ⟨(σ, s.pc + 1), by simp, rfl, h.frame rfl rfl rfl⟩
  | testBranch nz rt bit t =>
    simp only [astep, Option.some.injEq] at hast
    subst hast
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, ?_⟩
    split
    · exact ⟨(σ, t), by simp, rfl, h.frame rfl rfl rfl⟩
    · exact ⟨(σ, s.pc + 1), by simp, rfl, h.frame rfl rfl rfl⟩
  | ret => simp [exec] at hexec
  | _ =>
    simp only [astep] at hast
    rcases Option.map_eq_some_iff.mp hast with ⟨σ', hsym, rfl⟩
    obtain ⟨hal, hrel, hpc⟩ := step_sound ctx h hsym hexec
    exact ⟨hal, (σ', s.pc + 1), by simp, hpc.symm, hrel⟩

theorem subsumes_sound {R : Nat} (h : Rel R env σ s) {inv : AState}
    (hsub : subsumes σ inv = true) : Rel R env inv s := by
  unfold subsumes at hsub
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hsub
  obtain ⟨⟨hregs, hsp⟩, hslots⟩ := hsub
  refine ⟨?_, ?_, ?_⟩
  · intro k l hk hl
    have := hregs k hk
    rw [hl] at this
    simp only [beq_iff_eq] at this
    exact h.regs k l hk this
  · intro l hl
    rw [hl] at hsp
    simp only [beq_iff_eq] at hsp
    exact h.sp l hsp
  · intro o l hmem
    have := hslots (o, l) hmem
    simp only [decide_eq_true_eq] at this
    exact h.slots o l this

def Good (setup : Setup) (p : Program) (cuts : List (Nat × Inv)) (env : Env) (s : State) : Prop :=
  ∃ f b σ, walk setup p cuts f b σ s.pc = true ∧ Rel setup.reserve env σ s

def CutsOk (setup : Setup) (p : Program) (cuts : List (Nat × Inv)) : Prop :=
  ∀ q ∈ cuts, walk setup p cuts (p.size + 1) true q.2.toState q.1 = true

theorem good_start {setup : Setup} {p : Program} {cuts : List (Nat × Inv)}
    (hcuts : CutsOk setup p cuts) (hg : Good setup p cuts env s) :
    ∃ f σ, walk setup p cuts (f + 1) true σ s.pc = true ∧ Rel setup.reserve env σ s := by
  obtain ⟨f, b, σ, hw, hrel⟩ := hg
  cases f with
  | zero => simp [walk] at hw
  | succ f =>
    cases b with
    | true => exact ⟨f, σ, hw, hrel⟩
    | false =>
      cases hc : cutAt cuts s.pc with
      | some inv =>
        simp only [walk, Bool.false_eq_true, ite_false, hc] at hw
        unfold cutAt at hc
        rcases Option.map_eq_some_iff.mp hc with ⟨q, hq, rfl⟩
        have hq1 := List.find?_some hq
        simp only [decide_eq_true_eq] at hq1
        have := hcuts q (List.mem_of_find?_eq_some hq)
        rw [hq1] at this
        exact ⟨p.size, q.2.toState, this, subsumes_sound hrel hw⟩
      | none =>
        refine ⟨f, σ, ?_, hrel⟩
        have e : walk setup p cuts (f + 1) true σ s.pc = walk setup p cuts (f + 1) false σ s.pc := by
          simp only [walk, Bool.false_eq_true, ite_true, ite_false, hc]
        rw [e]
        exact hw

theorem walk_unfold {setup : Setup} {p : Program} {cuts : List (Nat × Inv)} {f : Nat} {σ : AState}
    {pc : Nat} {i : Instr} (hi : p[pc]? = some i) (hw : walk setup p cuts (f + 1) true σ pc = true) :
    (i = .ret ∧ returnsOk setup σ = true) ∨
      (i ≠ .ret ∧ ∃ next, astep setup i σ pc = some next ∧
        ∀ q ∈ next, walk setup p cuts f false q.1 q.2 = true) := by
  simp only [walk, ite_true, hi] at hw
  by_cases hr : i = .ret
  · exact Or.inl ⟨hr, by simpa [hr] using hw⟩
  · right
    simp only [hr, ite_false] at hw
    refine ⟨hr, ?_⟩
    split at hw
    · cases hw
    · rename_i next hnext
      exact ⟨next, hnext, fun q hq => (List.all_eq_true.mp hw) q hq⟩

theorem good_step {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {p : Program} {cuts : List (Nat × Inv)} (hcuts : CutsOk setup p cuts) {s : State}
    (hg : Good setup p cuts (envOf θ s₀) s) {i : Instr} (hi : p[s.pc]? = some i) {s' : State}
    {acc : List Contract.Access} (hexec : exec i s = some (s', acc)) :
    (∀ a ∈ acc, setup.contract.Allows θ (ClamsArm.view s₀) [] a) ∧
      Good setup p cuts (envOf θ s₀) s' := by
  obtain ⟨f, σ, hw, hrel⟩ := good_start hcuts hg
  rcases walk_unfold hi hw with ⟨hr, _⟩ | ⟨_, next, hnext, hall⟩
  · subst hr; simp [exec] at hexec
  · obtain ⟨hal, q, hq, hpc, hrel'⟩ := astep_sound ctx hrel hnext hexec
    exact ⟨hal, f, false, q.1, by rw [← hpc]; exact hall q hq, hrel'⟩

theorem x_names : ∀ k, k < 31 → s!"x{k}" ≠ "sp" ∧ regOfName s!"x{k}" = some k := by
  decide

theorem callee_names : ∀ r ∈ Isa.aarch64.calleeSaved,
    r ≠ "sp" ∧ (regOfName r = none ∨ ∃ j, j < 11 ∧ regOfName r = some (19 + j)) := by
  decide

theorem good_ret {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {p : Program} {cuts : List (Nat × Inv)} (hcuts : CutsOk setup p cuts) {s : State}
    (hg : Good setup p cuts (envOf θ s₀) s) (hi : p[s.pc]? = some .ret) :
    setup.contract.Returns θ (ClamsArm.view s₀) (ClamsArm.view s) := by
  obtain ⟨f, σ, hw, hrel⟩ := good_start hcuts hg
  rcases walk_unfold hi hw with ⟨_, hok⟩ | ⟨hr, _⟩
  · unfold returnsOk at hok
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hok
    obtain ⟨hnone, hsaved⟩ := hok
    refine ⟨by simp [hnone], ?_⟩
    intro r hr
    rw [ctx.isa] at hr
    obtain ⟨hsp, hname⟩ := callee_names r hr
    simp only [ClamsArm.view, hsp, ite_false]
    rcases hname with hn | ⟨j, hj, hn⟩
    · rw [hn]
    · rw [hn]
      have hc := hrel.regs (19 + j) _ (by omega) (hsaved j hj)
      rw [Lin.eval_atom] at hc
      simp only [Atom.eval, envOf] at hc
      have := Cg.eq hc (by omega) (toNat_lt _) (by omega) (toNat_lt _)
      show ((s.x (19 + j)).toNat : Int) = (s₀.x (19 + j)).toNat
      exact this
  · exact absurd rfl hr

theorem initial_rel {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀) :
    Rel setup.reserve (envOf θ s₀) (initial setup.contract) s₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro k l hk hl
    simp only [initial, hk, ite_true, Option.some.injEq] at hl
    subst hl
    unfold entryValue
    split
    · rename_i name hb
      rw [Lin.eval_atom]
      simp only [Atom.eval, envOf]
      have hentry := ctx.describes.2.2.2.1 _ _ hb (θ name) rfl
      obtain ⟨hsp, hreg⟩ := x_names k hk
      simp only [MachineView.at, ClamsArm.view, hsp, ite_false, hreg, Bits.zext] at hentry
      rw [hentry]
      show θ name % W % W = θ name % W
      exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
    · rw [Lin.eval_atom]
      exact Cg.refl _
  · intro l hl
    simp only [initial, Option.some.injEq] at hl
    subst hl
    rw [Lin.eval_atom]
    exact Cg.refl _
  · intro o l hmem
    simp [initial] at hmem

theorem steps_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {p : Program} {cuts : List (Nat × Inv)} (hcuts : CutsOk setup p cuts) {s s'' : State}
    {acc : List Contract.Access} (hsteps : Steps p s acc s'')
    (hg : Good setup p cuts (envOf θ s₀) s) :
    (∀ a ∈ acc, setup.contract.Allows θ (ClamsArm.view s₀) [] a) ∧
      Good setup p cuts (envOf θ s₀) s'' := by
  induction hsteps with
  | refl => exact ⟨by simp, hg⟩
  | step hi hexec _ ih =>
    obtain ⟨hal, hg'⟩ := good_step ctx hcuts hg hi hexec
    obtain ⟨hal', hg''⟩ := ih hg'
    refine ⟨fun a ha => ?_, hg''⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hal a ha
    · exact hal' a ha

theorem check_sound {setup : Setup} {p : Program} {entry : Nat} {cuts : List (Nat × Inv)}
    (hcheck : check setup p entry cuts = true) :
    setup.contract.SafeOnStack setup.reserve (fun _ _ => []) (Runs p entry) := by
  intro θ m hdesc hclear b hrun
  obtain ⟨s₀, s, hview, hpc, hsteps, hexit⟩ := hrun
  subst hview
  unfold check at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨hisa, hrows⟩, hwalk⟩, hcuts⟩ := hcheck
  have ctx : Ctx setup θ s₀ := ⟨hisa, hrows, hdesc, hclear⟩
  have hg0 : Good setup p cuts (envOf θ s₀) s₀ :=
    ⟨p.size + 1, false, initial setup.contract, by rw [hpc]; exact hwalk, initial_rel ctx⟩
  obtain ⟨hacc, hg⟩ := steps_sound ctx hcuts hsteps hg0
  refine ⟨hacc, ?_⟩
  intro exit hex
  rcases hexit with hnone | ⟨hret, hsome⟩
  · rw [hnone] at hex; cases hex
  · rw [hsome] at hex
    cases hex
    exact good_ret ctx hcuts hg hret

theorem all_append_of {α : Type} {l₁ l₂ : List α} {f : α → Bool} (h₁ : l₁.all f = true)
    (h₂ : l₂.all f = true) : (l₁ ++ l₂).all f = true := by
  rw [List.all_append, h₁, h₂]; rfl

theorem check_of_parts {setup : Setup} {p : Program} {entry : Nat} {cuts : List (Nat × Inv)}
    (hshape : (decide (setup.contract.isa = .aarch64) && setup.contract.pointerElements.isEmpty) = true)
    (hentry : walk setup p cuts (p.size + 1) false (initial setup.contract) entry = true)
    (hcuts : cuts.all (fun q => walk setup p cuts (p.size + 1) true q.2.toState q.1) = true) :
    check setup p entry cuts = true := by
  unfold check
  rw [hshape, hentry, hcuts]; rfl

end ClamsCert
