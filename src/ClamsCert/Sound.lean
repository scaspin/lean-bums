import ClamsCert.Check
import ClamsCert.Mem
import ClamsArm.Machine

namespace ClamsCert

open ClamsArm Clams

def CmpOk (env : Env) : Option Tracked → Flags → Prop
  | none, _ => True
  | some (Tracked.sub Width.w64 a b), f => ∃ A B : BitVec 64, Cg A.toNat (a.eval env) ∧ Cg B.toNat (b.eval env) ∧
    f = (addWithCarry A (~~~B) true).2
  | some (Tracked.sub Width.w32 a b), f => ∃ A B : BitVec 32, (A.toNat : Int) = a.eval env % 2 ^ 32 ∧
    (B.toNat : Int) = b.eval env % 2 ^ 32 ∧ f = (addWithCarry A (~~~B) true).2
  | some (Tracked.test Width.w64 r), f => ∃ R : BitVec 64, Cg R.toNat (r.eval env) ∧ (f.z = true ↔ R = 0)
  | some (Tracked.test Width.w32 r), f => ∃ R : BitVec 32, (R.toNat : Int) = r.eval env % 2 ^ 32 ∧
    (f.z = true ↔ R = 0)

theorem cmpOk_none (env : Env) (f : Flags) : CmpOk env none f := by simp [CmpOk]

def CellOk (reserve : Nat) (env : Env) (mem : BitVec 64 → BitVec 8) (c : MemCell) : Prop :=
  0 ≤ c.addr.eval env ∧ c.addr.eval env + c.width < W ∧
  (c.addr.eval env + c.width ≤ env.sp - reserve ∨ env.sp ≤ c.addr.eval env) ∧
  ∀ A : BitVec 64, (A.toNat : Int) = c.addr.eval env →
    ((readBytes mem A c.width).toNat : Int) = c.value.eval env % 2 ^ (8 * c.width)

structure Rel (reserve : Nat) (env : Env) (σ : AState) (s : State) : Prop where
  regs : ∀ k l, k < 31 → σ.regs k = some l → Cg (s.x k).toNat (l.eval env)
  sp : ∀ l, σ.sp = some l → Cg s.sp.toNat (l.eval env)
  slots : ∀ o l, (o, l) ∈ σ.slots → -(reserve : Int) ≤ o ∧ o + 8 ≤ 0 ∧
    ∀ a : BitVec 64, (a.toNat : Int) = env.sp + o → Cg (readBytes s.mem a 8).toNat (l.eval env)
  code : s.codeBase = env.code
  data : s.dataBase = env.data
  facts : AllNonneg env σ.facts
  cmp : CmpOk env σ.cmp s.flags
  bound : ∀ k c, k < 31 → σ.bound k = some c → (s.x k).toNat ≤ c
  low : ∀ k l, k < 31 → σ.low k = some l → ((s.x k).toNat : Int) % 2 ^ 32 = l.eval env % 2 ^ 32
  cells : ∀ c ∈ σ.cells, CellOk reserve env s.mem c
  image : ∀ i < env.image.length, s.mem (env.data + BitVec.ofNat 64 i) = (env.image.getD i 0).toBitVec

def Value (env : Env) (v : Option Lin) (x : BitVec 64) : Prop :=
  ∀ l, v = some l → Cg x.toNat (l.eval env)

theorem Value.ofNone {env : Env} {x : BitVec 64} : Value env none x := by
  intro l h; cases h

theorem Value.ofSome {env : Env} {l : Lin} {x : BitVec 64} (h : Cg x.toNat (l.eval env)) :
    Value env (some l) x := by
  intro l' e; cases e; exact h

variable {r : Nat} {env : Env} {σ : AState} {s : State} {vs : Nat → Int}

theorem Rel.withPc (h : Rel r env σ s) (pc : Nat) : Rel r env σ { s with pc } :=
  ⟨h.regs, h.sp, h.slots, h.code, h.data, h.facts, h.cmp, h.bound, h.low, h.cells, h.image⟩

theorem Rel.next (h : Rel r env σ s) : Rel r env σ s.next :=
  ⟨h.regs, h.sp, h.slots, h.code, h.data, h.facts, h.cmp, h.bound, h.low, h.cells, h.image⟩

theorem Rel.assume (h : Rel r env σ s) {fs : List Lin} (hfs : AllNonneg env fs) :
    Rel r env (σ.assume fs) s := by
  refine ⟨h.regs, h.sp, h.slots, h.code, h.data, ?_, h.cmp, h.bound, h.low, h.cells, h.image⟩
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hfs f hf
  · exact h.facts f hf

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

theorem wrap_value {v : Option Lin} {x : BitVec 64} (hv : Value env v x) :
    Value env (v.map Lin.wrap) x := by
  intro l hl
  cases v with
  | none => cases hl
  | some l0 =>
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    have h0 := hv l0 rfl
    unfold Cg W at h0 ⊢
    simp only [Lin.eval, Lin.wrap, wrapConst, wordModulus] at h0 ⊢
    by_cases hc : (2 : Int) ^ 63 ≤ l0.const % 2 ^ 64
    · simp only [hc, if_true]; omega
    · simp only [hc, if_false]; omega

theorem writeX_sound (h : Rel r env σ s) (n : Nat) {v : Option Lin} {x : BitVec 64}
    (hv0 : Value env v x) : Rel r env (σ.writeX n v) (s.writeX n x) := by
  have hv := wrap_value hv0
  unfold AState.writeX State.writeX
  by_cases h31 : n = 31
  · simp only [h31, ite_true]; exact h
  · simp only [h31, ite_false]
    refine ⟨?_, h.sp, h.slots, h.code, h.data, h.facts, h.cmp, ?_, ?_, h.cells, h.image⟩
    · intro k l hk hl
      by_cases hkn : k = n
      · simp only [hkn, ite_true] at hl ⊢; exact hv l hl
      · simp only [hkn, ite_false] at hl ⊢; exact h.regs k l hk hl
    · intro k c hk hc
      by_cases hkn : k = n
      · simp only [hkn, ite_true] at hc; cases hc
      · simp only [hkn, ite_false] at hc ⊢; exact h.bound k c hk hc
    · intro k c hk hc
      by_cases hkn : k = n
      · simp only [hkn, ite_true] at hc; cases hc
      · simp only [hkn, ite_false] at hc ⊢; exact h.low k c hk hc

theorem writeXorSp_sound (h : Rel r env σ s) (n : Nat) {v : Option Lin} {x : BitVec 64}
    (hv0 : Value env v x) : Rel r env (σ.writeXorSp n v) (s.writeXorSp n x) := by
  have hv := wrap_value hv0
  unfold AState.writeXorSp State.writeXorSp
  by_cases h31 : n = 31
  · simp only [h31, ite_true]
    exact ⟨h.regs, hv, h.slots, h.code, h.data, h.facts, h.cmp, h.bound, h.low, h.cells, h.image⟩
  · simp only [h31, ite_false]
    refine ⟨?_, h.sp, h.slots, h.code, h.data, h.facts, h.cmp, ?_, ?_, h.cells, h.image⟩
    · intro k l hk hl
      by_cases hkn : k = n
      · simp only [hkn, ite_true] at hl ⊢; exact hv l hl
      · simp only [hkn, ite_false] at hl ⊢; exact h.regs k l hk hl
    · intro k c hk hc
      by_cases hkn : k = n
      · simp only [hkn, ite_true] at hc; cases hc
      · simp only [hkn, ite_false] at hc ⊢; exact h.bound k c hk hc
    · intro k c hk hc
      by_cases hkn : k = n
      · simp only [hkn, ite_true] at hc; cases hc
      · simp only [hkn, ite_false] at hc ⊢; exact h.low k c hk hc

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

theorem Value.sub {a b : Option Lin} {x y : BitVec 64} (ha : Value env a x) (hb : Value env b y) :
    Value env (subOpt a b) (x - y) := by
  intro l hl
  cases a with
  | none => cases hl
  | some p =>
    cases b with
    | none => cases hl
    | some q =>
      cases hl
      rw [Lin.eval_sub]
      exact (toNat_sub x y).trans ((ha p rfl).sub (hb q rfl))

theorem offset_sound (h : Rel r env σ s) (o : Offset) :
    Value env (σ.offsetLin o) (s.offsetValue o) := by
  intro l hl
  cases o with
  | imm v =>
    simp only [AState.offsetLin, Option.some.injEq] at hl
    subst hl
    rw [Lin.eval_ofConst]
    exact toNat_ofInt v
  | reg index amount =>
    simp only [AState.offsetLin, Option.map_eq_some_iff] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    simp only [State.offsetValue]
    rw [Lin.eval_scale]
    exact (toNat_shiftLeft _ _).trans (((readX_sound h index) l' hl').mul_const _)

theorem effective_sound (h : Rel r env σ s) (a : Address) :
    Value env (σ.effective a).address (s.effective a).address ∧
    Rel r env (σ.applyWriteback a (σ.effective a)) (s.applyWriteback a (s.effective a)) := by
  have hb := readXorSp_sound h a.base
  have hsum := Value.add hb (offset_sound h a.offset)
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
  dataFits : (s₀.dataBase.toNat : Int) + setup.dataSize < W
  aligned : s₀.dataBase.toNat % 2 ^ setup.dataAlign = 0
  spAligned : s₀.sp.toNat % 16 = 0
  isa : setup.contract.isa = .aarch64
  rows : setup.contract.pointerElements = []
  describes : setup.contract.Describes θ (ClamsArm.view s₀)
  clear : setup.contract.StackClear θ (ClamsArm.view s₀) setup.reserve
  imageClear : ImageClear setup.contract θ (ClamsArm.view s₀) setup.reserve setup.image.length
  loaded : ImageLoaded setup.image s₀

def envOf (image : List UInt8) (θ : Valuation) (s₀ : State) (vs : Nat → Int) : Env :=
  ⟨θ, fun k => (s₀.x k).toNat, s₀.sp.toNat, s₀.codeBase, s₀.dataBase, vs, image⟩

theorem termLin_sound (env : Env) :
    ∀ (t : Term) {L : Lin}, termLin t = some L → t.eval env.θ = some (L.eval env) := by
  intro t
  induction t with
  | empty => intro L h; simp [termLin] at h
  | imm n => intro L h; simp only [termLin, Option.some.injEq] at h; subst h; simp [Term.eval, Lin.eval_ofConst]
  | sym name => intro L h; simp only [termLin, Option.some.injEq] at h; subst h; simp [Term.eval, Lin.eval_atom, Atom.eval]
  | bin op l r ihl ihr =>
    intro L h
    cases op <;> try (simp [termLin] at h; done)
    · simp only [termLin, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [Term.eval, ihl ha, ihr hb, Op.apply, Lin.eval_add]
    · simp only [termLin, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [Term.eval, ihl ha, ihr hb, Op.apply, Lin.eval_sub]
    · simp only [termLin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, h⟩ := h
      split at h
      · rename_i c hc
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        have := Lin.eval_constant env b c hc
        simp [Term.eval, ihl ha, ihr hb, Op.apply, Lin.eval_scale, this]
      · split at h
        · rename_i c hc
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          have := Lin.eval_constant env a c hc
          simp [Term.eval, ihl ha, ihr hb, Op.apply, Lin.eval_scale, this, Int.mul_comm]
        · cases h
    · cases r with
      | imm d =>
        simp only [termLin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨a, ha, x, hx, h⟩ := h
        split at h
        · rename_i hd
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          have e := Lin.eval_asAtom env hx
          have hd' : ((d.toNat : Nat) : Int) = d := Int.toNat_of_nonneg (by omega)
          simp [Term.eval, ihl ha, Op.apply, Lin.eval_atom, Atom.eval, ← e, hd']
        · cases h
      | _ => simp [termLin] at h
    · cases r with
      | imm d =>
        simp only [termLin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨a, ha, x, hx, h⟩ := h
        split at h
        · rename_i hd
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          have e := Lin.eval_asAtom env hx
          have hd' : ((d.toNat : Nat) : Int) = d := Int.toNat_of_nonneg (by omega)
          simp only [Term.eval, ihl ha, Op.apply, Lin.eval_sub, Lin.eval_scale, Lin.eval_atom,
            Atom.eval, ← e, hd', Option.bind_some, Option.some.injEq]
          simp only [Term.eval, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at *
          have := Int.emod_def (a.eval env) d
          rw [Int.mul_comm] at this
          exact this
        · cases h
      | _ => simp [termLin] at h

abbrev staticsOf (setup : Setup) (θ : Valuation) (s₀ : State) : List Contract.Extent :=
  programData setup.dataSize θ (ClamsArm.view s₀)

theorem view_data (s : State) : (ClamsArm.view s).reg dataRegister = s.dataBase.toNat := by
  simp [ClamsArm.view, dataRegister]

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

def ImageApart (env : Env) (A : BitVec 64) (w : Nat) : Prop :=
  ∀ i < env.image.length, ∀ j < w, env.data + BitVec.ofNat 64 i ≠ A + BitVec.ofNat 64 j

def CellsApart (setup : Setup) (env : Env) (addr : Lin) (A : BitVec 64) (w : Nat) : Prop :=
  ∀ fs, AllNonneg env fs → ∀ c : MemCell,
    setup.keepsCell fs addr w (setup.storeHosts fs addr w) c = true →
    (A.toNat : Int) + w ≤ c.addr.eval env ∨ c.addr.eval env + c.width ≤ A.toNat

def Foot (setup : Setup) (env : Env) (addr : Lin) (A : BitVec 64) (w : Nat) : Prop :=
  (A.toNat : Int) + w < W ∧
  (match addr.offsetFrom .entrySp with
  | some o => (A.toNat : Int) = env.sp + o
  | none => addr.norm.coeff .entrySp ≠ 0 ∨ w = 0 ∨ ∀ o, -(setup.reserve : Int) ≤ o → o + 8 ≤ 0 →
      (A.toNat : Int) + w ≤ env.sp + o ∨ env.sp + o + 8 ≤ A.toNat) ∧
  ImageApart env A w ∧ CellsApart setup env addr A w

def SlotAt (env : Env) (addr : Lin) (A : BitVec 64) : Prop :=
  ∀ o, addr.offsetFrom .entrySp = some o → (A.toNat : Int) = env.sp + o

theorem accessOk_cases {setup : Setup} {facts : List Lin} {env : Env} (hfacts : AllNonneg env facts)
    {kind : AccessKind} {addr : Lin} {w : Nat}
    {bsp asp : Option Lin} (hok : setup.accessOk facts kind addr w bsp asp = true) :
    (∃ o b a lb la, addr.eval env = Atom.eval env .entrySp + o ∧
      (addr.offsetFrom .entrySp = none → addr.norm.coeff .entrySp ≠ 0) ∧ bsp = some lb ∧
      lb.eval env = Atom.eval env .entrySp + b ∧ asp = some la ∧
      la.eval env = Atom.eval env .entrySp + a ∧
      -(setup.reserve : Int) ≤ o ∧ o + w ≤ setup.contract.stackArgumentBytes ∧ b ≤ 0 ∧ a ≤ 0 ∧
      -(setup.reserve : Int) ≤ b ∧ -(setup.reserve : Int) ≤ a ∧
      min b a - setup.contract.redZone ≤ o) ∨
    (∃ reg ∈ setup.contract.regions, reg.kind.permits kind = true ∧ ∃ len,
      termLin reg.length = some len ∧ 0 ≤ addr.eval env - env.θ reg.name ∧
      addr.eval env - env.θ reg.name + w ≤ len.eval env) ∨
    (∃ off, kind = .read ∧ addr.offsetFrom .dataBase = some off ∧ 0 ≤ off ∧
      off + w ≤ setup.dataSize) := by
  unfold Setup.accessOk at hok
  rcases Bool.or_eq_true_iff.mp hok with hok | hd
  rotate_left
  · right; right
    unfold Setup.dataFits at hd
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hk, hd⟩ := hd
    split at hd
    · rename_i off hoff
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      refine ⟨off, ?_, hoff, hd.1, hd.2⟩
      cases kind <;> simp_all [RegionKind.permits]
    · cases hd
  rcases Bool.or_eq_true_iff.mp hok with hs | hr
  · left
    rcases Bool.or_eq_true_iff.mp hs with hs | hs
    · unfold Setup.stackFits at hs
      split at hs
      · rename_i o b a ho hb ha
        rcases Option.bind_eq_some_iff.mp hb with ⟨lb, hlb, hb'⟩
        rcases Option.bind_eq_some_iff.mp ha with ⟨la, hla, ha'⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        exact ⟨o, b, a, lb, la, Lin.eval_offsetFrom env addr _ o ho, fun hn => by simp [ho] at hn,
          hlb, Lin.eval_offsetFrom env lb _ b hb', hla, Lin.eval_offsetFrom env la _ a ha',
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · cases hs
    · rcases Bool.or_eq_true_iff.mp hs with hs | hs
      · unfold Setup.stackRangeFits at hs
        split at hs
        · rename_i b a hb ha
          rcases Option.bind_eq_some_iff.mp hb with ⟨lb, hlb, hb'⟩
          rcases Option.bind_eq_some_iff.mp ha with ⟨la, hla, ha'⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨⟨⟨⟨⟨⟨⟨hc, g1⟩, g2⟩, h3⟩, h4⟩, h5⟩, h6⟩, g7⟩ := hs
          have e1 := entails_sound env g1 hfacts
          have e2 := entails_sound env g2 hfacts
          have e7 := entails_sound env g7 hfacts
          simp only [Lin.eval_addConst, Lin.eval_sub, Lin.eval_ofConst, Lin.eval_norm,
            Lin.eval_atom] at e1 e2 e7
          refine ⟨addr.eval env - Atom.eval env .entrySp, b, a, lb, la, by omega,
            fun _ => by omega, hlb, Lin.eval_offsetFrom env lb _ b hb', hla,
            Lin.eval_offsetFrom env la _ a ha', by omega, by omega, h3, h4, h5, h6, by omega⟩
        · cases hs
      · unfold Setup.stackSymFits at hs
        split at hs
        · rename_i lb la _ _ _
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := hs
          have e1 := entails_sound env g1 hfacts
          have e2 := entails_sound env g2 hfacts
          have e3 := entails_sound env g3 hfacts
          have e5 := entails_sound env g5 hfacts
          have e7 := entails_sound env g7 hfacts
          have e4 : 0 ≤ ((la.sub (Lin.atom .entrySp)).norm.scale (-1)).eval env := by
            rcases g4 with hq | g4
            · rw [eq_of_beq hq]; exact e3
            · exact entails_sound env g4 hfacts
          have e6 : 0 ≤ ((la.sub (Lin.atom .entrySp)).norm.addConst setup.reserve).eval env := by
            rcases g6 with hq | g6
            · rw [eq_of_beq hq]; exact e5
            · exact entails_sound env g6 hfacts
          have e8 : 0 ≤ (((addr.sub (Lin.atom .entrySp)).norm.sub (la.sub (Lin.atom .entrySp)).norm).addConst
              setup.contract.redZone).eval env := by
            rcases g8 with hq | g8
            · rw [eq_of_beq hq]; exact e7
            · exact entails_sound env g8 hfacts
          simp only [Lin.eval_addConst, Lin.eval_sub, Lin.eval_ofConst, Lin.eval_norm,
            Lin.eval_atom, Lin.eval_scale] at e1 e2 e3 e4 e5 e6 e7 e8
          refine ⟨addr.eval env - Atom.eval env .entrySp, lb.eval env - Atom.eval env .entrySp,
            la.eval env - Atom.eval env .entrySp, lb, la, by omega, fun _ => by omega, rfl, by omega,
            rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · cases hs
  · right; left
    rcases List.any_eq_true.mp hr with ⟨reg, hreg, hfit⟩
    replace hreg : reg ∈ setup.contract.regions := by
      rcases List.mem_append.mp hreg with h | h <;> exact (List.mem_filter.mp h).1
    unfold regionFits at hfit
    simp only [Bool.and_eq_true] at hfit
    obtain ⟨hperm, hfit⟩ := hfit
    refine ⟨reg, hreg, hperm, ?_⟩
    split at hfit
    · cases hfit
    · rename_i len hlen
      refine ⟨len, hlen, ?_⟩
      split at hfit
      · rename_i n off hn hoff
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
        have e1 := Lin.eval_constant env len n hn
        have e2 := Lin.eval_offsetFrom env addr _ off hoff
        simp only [Atom.eval] at e2
        omega
      · simp only [Bool.and_eq_true] at hfit
        have g1 := entails_sound env hfit.1 hfacts
        have g2 := entails_sound env hfit.2 hfacts
        simp only [Lin.eval_sub, Lin.eval_addConst, Lin.eval_atom, Atom.eval] at g1 g2
        omega

theorem declared_mem {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {reg : Region} (hreg : reg ∈ setup.contract.regions) {len : Int}
    (hlen : reg.length.eval θ = some len) :
    (⟨reg.kind, θ reg.name, len⟩ : Contract.Extent) ∈ Contract.declaredExtents setup.contract θ := by
  unfold Contract.declaredExtents Contract.rowsRegions
  rw [List.mem_filterMap]
  refine ⟨reg, hreg, ?_⟩
  simp [ctx.rows, hlen]

theorem bv_ne' {a b : BitVec 64} {i j : Nat} (ha : (a.toNat : Int) + i < W)
    (hb : (b.toNat : Int) + j < W) (h : (a.toNat : Int) + i ≠ b.toNat + j) :
    a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have hW : W = 18446744073709551616 := rfl
  omega

theorem apart_of {env : Env} {A : BitVec 64} {w : Nat} (hAW : (A.toNat : Int) + w < W)
    (h : env.image.length = 0 ∨ w = 0 ∨ ((env.data.toNat : Int) + env.image.length < W ∧
      ((A.toNat : Int) + w ≤ env.data.toNat ∨ (env.data.toNat : Int) + env.image.length ≤ A.toNat))) :
    ImageApart env A w := by
  intro i hi j hj
  rcases h with h | h | ⟨hd, hdis⟩
  · omega
  · omega
  · apply bv_ne' <;> omega

theorem imageClear_parts {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀) :
    setup.image.length = 0 ∨ ((s₀.dataBase.toNat : Int) + setup.image.length < W ∧
      ((s₀.sp.toNat : Int) + setup.contract.stackArgumentBytes ≤ s₀.dataBase.toNat ∨
        (s₀.dataBase.toNat : Int) + setup.image.length ≤ s₀.sp.toNat - setup.reserve) ∧
      ∀ e ∈ setup.contract.declaredExtents θ, e.kind.permits .write = true → 0 < e.length →
        e.base + e.length ≤ s₀.dataBase.toNat ∨ (s₀.dataBase.toNat : Int) + setup.image.length ≤ e.base) := by
  have h := ctx.imageClear
  unfold ImageClear at h
  rw [view_data, ctx.isa, view_sp] at h
  exact h

theorem inRegion_sound {env : Env} {fs : List Lin} (hfs : AllNonneg env fs) {r : Region} {addr : Lin}
    {w : Nat} (h : inRegion fs r addr w = true) :
    ∃ len, termLin r.length = some len ∧ 0 ≤ addr.eval env - env.θ r.name ∧
      addr.eval env - env.θ r.name + w ≤ len.eval env := by
  unfold inRegion at h
  split at h
  · rename_i len hlen
    simp only [Bool.and_eq_true] at h
    have g1 := entails_sound env h.1 hfs
    have g2 := entails_sound env h.2 hfs
    simp only [Lin.eval_sub, Lin.eval_addConst, Lin.eval_atom, Atom.eval] at g1 g2
    exact ⟨len, hlen, by omega, by omega⟩
  · cases h

theorem cellsApart_of {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {addr : Lin} {A : BitVec 64} {w : Nat}
    (hA : Cg A.toNat (addr.eval (envOf setup.image θ s₀ vs))) :
    CellsApart setup (envOf setup.image θ s₀ vs) addr A w := by
  intro fs hfs c hk
  unfold Setup.keepsCell Setup.storeHosts at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.mem_filter] at hk
  obtain ⟨⟨hw, hcw⟩, hk⟩ := hk
  obtain ⟨R, ⟨hR, hRw, hin⟩, hsep⟩ : ∃ R, (R ∈ setup.contract.regions ∧ ¬R.kind = .read ∧
      inRegion fs R addr w = true) ∧
      ((entails fs ((c.addr.sub addr).addConst (-(w : Int))) = true ∨
        entails fs ((addr.sub c.addr).addConst (-(c.width : Int))) = true) ∨
       ∃ S ∈ setup.contract.regions, ¬S.name = R.name ∧ inRegion fs S c.addr c.width = true) := by
    rcases hk with (⟨-, ⟨R, hR, -⟩, hap⟩ | ⟨R, hR, S, hS, hsep⟩) | ⟨⟨R, hR, -⟩, hap⟩
    · exact ⟨R, hR, Or.inl hap⟩
    · refine ⟨R, hR, Or.inr ⟨S, ?_, hsep⟩⟩
      rcases List.mem_append.mp hS with h | h <;> exact (List.mem_filter.mp h).1
    · exact ⟨R, hR, Or.inl hap⟩
  obtain ⟨LR, hLR, r1, r2⟩ := inRegion_sound hfs hin
  have hlenR : R.length.eval θ = some (LR.eval (envOf setup.image θ s₀ vs)) :=
    termLin_sound (envOf setup.image θ s₀ vs) R.length hLR
  obtain ⟨_, hbase, hplace⟩ := ctx.describes.1 R hR
  obtain ⟨-, hl2, -⟩ := hplace _ hlenR
  rw [← W_eq] at hl2
  have hθ : (envOf setup.image θ s₀ vs).θ = θ := rfl
  rw [hθ] at r1 r2
  have hAlt := toNat_lt A
  have xA := Cg.eq hA (by omega) hAlt (by omega) (by omega)
  rcases hsep with (h1 | h2) | ⟨S, hS, hne, hinS⟩
  · have g := entails_sound _ h1 hfs
    simp only [Lin.eval_sub, Lin.eval_addConst] at g
    left; omega
  · have g := entails_sound _ h2 hfs
    simp only [Lin.eval_sub, Lin.eval_addConst] at g
    right; omega
  · obtain ⟨LS, hLS, s1, s2⟩ := inRegion_sound hfs hinS
    rw [hθ] at s1 s2
    have hlenS : S.length.eval θ = some (LS.eval (envOf setup.image θ s₀ vs)) :=
      termLin_sound (envOf setup.image θ s₀ vs) S.length hLS
    rcases ctx.describes.2.2.2.2.2.2.2.2.2.2 R hR S hS (fun e => hne e.symm) (Or.inl hRw) _ _
      hlenR hlenS (by omega) (by omega) with d | d
    · left; omega
    · right; omega

theorem access_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {σ σ' : AState} {s s' : State} (h : Rel setup.reserve (envOf setup.image θ s₀ vs) σ s)
    (h' : Rel setup.reserve (envOf setup.image θ s₀ vs) σ' s') {kind : AccessKind} {addr : Lin} {w : Nat}
    {A : BitVec 64} (hA : Cg A.toNat (addr.eval (envOf setup.image θ s₀ vs)))
    (hok : setup.accessOk σ.facts kind addr w σ.sp σ'.sp = true) :
    setup.contract.Allows θ (ClamsArm.view s₀) (staticsOf setup θ s₀) (access kind A w (accessSp s s')) ∧
      SlotAt (envOf setup.image θ s₀ vs) addr A ∧ (kind = .write → Foot setup (envOf setup.image θ s₀ vs) addr A w) := by
  have hapart := cellsApart_of (w := w) ctx hA
  have hclear := ctx.clear
  unfold Contract.StackClear at hclear
  rw [ctx.isa, view_sp] at hclear
  obtain ⟨hres, harg, hdisj⟩ := hclear
  have hW : W = 18446744073709551616 := rfl
  have hWM : wordModulus = 18446744073709551616 := rfl
  have hsp0 := toNat_lt s₀.sp
  have hAlt := toNat_lt A
  rcases accessOk_cases h.facts hok with
    ⟨o, b, a, lb, la, ho, hcoef, hlb, hb, hla, ha, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨reg, hreg, hperm, L, hL, h1, h2⟩ | ⟨off, hkind, hoff, h1, h2⟩
  · have eo := ho
    have eb := hb
    have ea := ha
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
    refine ⟨Or.inl ?_, ?_, fun _ => ⟨?_, ?_, ?_, hapart⟩⟩
    · unfold Contract.InStackFrame
      rw [ctx.isa, view_sp]
      simp only [access, accessSp]
      constructor
      · omega
      · intro _; omega
    · intro o' ho'
      have := Lin.eval_offsetFrom (envOf setup.image θ s₀ vs) addr _ o' ho'
      simp only [Atom.eval] at this
      simp only [envOf] at this eo ⊢
      omega
    · omega
    · cases hs : addr.offsetFrom .entrySp with
      | some o' =>
        have := Lin.eval_offsetFrom (envOf setup.image θ s₀ vs) addr _ o' hs
        simp only [Atom.eval] at this
        simp only [envOf] at this eo ⊢
        omega
      | none => exact Or.inl (hcoef hs)
    · apply apart_of (by omega)
      simp only [envOf]
      rcases imageClear_parts ctx with h0 | ⟨hd, hst, -⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨hd, by omega⟩)
  · have hlen : reg.length.eval θ = some (L.eval (envOf setup.image θ s₀ vs)) :=
      termLin_sound (envOf setup.image θ s₀ vs) reg.length hL
    have h1' : 0 ≤ addr.eval (envOf setup.image θ s₀ vs) - θ reg.name := h1
    have h2' : addr.eval (envOf setup.image θ s₀ vs) - θ reg.name + w ≤ L.eval (envOf setup.image θ s₀ vs) := h2
    clear h1 h2
    obtain ⟨_, hbase, hplace⟩ := ctx.describes.1 reg hreg
    obtain ⟨hl1, hl2, hl3⟩ := hplace _ hlen
    rw [← W_eq] at hl2
    have xA := Cg.eq hA (by omega) hAlt (by omega) (by omega)
    have hspE : (envOf setup.image θ s₀ vs).sp = (s₀.sp.toNat : Int) := rfl
    have hmem := declared_mem ctx hreg hlen
    refine ⟨Or.inr ⟨⟨reg.kind, θ reg.name, L.eval (envOf setup.image θ s₀ vs)⟩, ?_, ?_⟩, ?_,
      fun hk => ⟨?_, ?_, ?_, hapart⟩⟩
    · exact List.mem_append_left _ (List.mem_append_left _ hmem)
    · simp only [Contract.Extent.Contains, access]
      exact ⟨hperm, by omega, by omega⟩
    · intro o' ho'
      have eo := Lin.eval_offsetFrom (envOf setup.image θ s₀ vs) addr _ o' ho'
      rw [xA, eo]; rfl
    · omega
    · cases hs : addr.offsetFrom .entrySp with
      | some o' =>
        have eo := Lin.eval_offsetFrom (envOf setup.image θ s₀ vs) addr _ o' hs
        simp only; rw [xA, eo]; rfl
      | none =>
        simp only
        right
        by_cases hw : w = 0
        · exact Or.inl hw
        · right
          intro o ho1 ho2
          rcases hdisj _ hmem (by simp only; omega) with hd | hd
          · simp only at hd; left; omega
          · simp only at hd; right; omega
    · subst hk
      apply apart_of (by omega)
      simp only [envOf]
      by_cases hw0 : w = 0
      · exact Or.inr (Or.inl hw0)
      rcases imageClear_parts ctx with h0 | ⟨hd, -, hregs⟩
      · exact Or.inl h0
      · rcases hregs _ hmem hperm (by simp only; omega) with hd' | hd'
        · simp only at hd'; exact Or.inr (Or.inr ⟨hd, by omega⟩)
        · simp only at hd'; exact Or.inr (Or.inr ⟨hd, by omega⟩)
  · subst hkind
    have eo := Lin.eval_offsetFrom (envOf setup.image θ s₀ vs) addr .dataBase off hoff
    simp only [Atom.eval] at eo
    rw [eo] at hA
    simp only [envOf] at hA
    have hdat := ctx.dataFits
    have hdl := toNat_lt s₀.dataBase
    have xA := Cg.eq hA (by omega) hAlt (by omega) (by omega)
    refine ⟨Or.inr ⟨⟨.read, (ClamsArm.view s₀).reg dataRegister, setup.dataSize⟩, ?_, ?_⟩, ?_,
      fun hk => by cases hk⟩
    · exact List.mem_append_right _ (by simp [programData])
    · simp only [Contract.Extent.Contains, access, view_data]
      exact ⟨rfl, by omega, by omega⟩
    · intro o' ho'
      cases offsetFrom_unique hoff ho'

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

theorem read_untouched_n (mem : BitVec 64 → BitVec 8) (A x a : BitVec 64) (w n : Nat)
    (hA : (A.toNat : Int) + w < W) (ha : (a.toNat : Int) + n ≤ W)
    (hdis : (A.toNat : Int) + w ≤ a.toNat ∨ (a.toNat : Int) + n ≤ A.toNat) :
    readBytes (writeBytes mem A x w) a n = readBytes mem a n := by
  apply readBytes_congr
  intro i hi
  apply writeBytes_other
  intro j hj
  apply bv_ne <;> omega

theorem afterStore_regs (σ : AState) (R : Setup) (addr : Lin) (w : Nat) (v : Option Lin) :
    (σ.afterStore R addr w v).regs = σ.regs ∧ (σ.afterStore R addr w v).sp = σ.sp := by
  unfold AState.afterStore
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem store_sound {setup : Setup} (h : Rel setup.reserve env σ s) (hsp : env.sp < W)
    {addr : Lin} {A : BitVec 64} {w : Nat} (hfoot : Foot setup env addr A w)
    {v : Option Lin} {x : BitVec 64} (hv : Value env v x) :
    Rel setup.reserve env (σ.afterStore setup addr w v)
      { s with mem := writeBytes s.mem A x w } := by
  obtain ⟨hregs, hsps⟩ := afterStore_regs σ setup addr w v
  refine ⟨?_, ?_, ?_, h.code, h.data, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · unfold AState.afterStore; split <;> (try split) <;> exact h.facts
  · unfold AState.afterStore; split <;> (try split) <;> exact h.cmp
  · unfold AState.afterStore; split <;> (try split) <;> exact h.bound
  · unfold AState.afterStore; split <;> (try split) <;> exact h.low
  · intro c hc
    obtain ⟨hAW, hcase, -, happ⟩ := hfoot
    have keep : ∀ c ∈ σ.keptCells setup addr w,
        CellOk setup.reserve env (writeBytes s.mem A x w) c := by
      intro c hc
      unfold AState.keptCells at hc
      split at hc
      · simp at hc
      obtain ⟨hmem, hk⟩ := List.mem_filter.mp hc
      obtain ⟨h0, hW, hside, hm⟩ := h.cells c hmem
      have hfar := happ σ.facts h.facts c hk
      refine ⟨h0, hW, hside, fun B hB => ?_⟩
      have hBn : (B.toNat : Int) + c.width ≤ W := by omega
      rw [read_untouched_n s.mem A x B w c.width hAW hBn (by omega)]
      exact hm B hB
    unfold AState.afterStore at hc
    split at hc
    · split at hc <;> exact keep c hc
    · rename_i offset hsome
      rw [hsome] at hcase
      simp only at hc
      split at hc
      · rename_i hcond
        obtain ⟨h0, hW, hside, hm⟩ := h.cells c hc
        refine ⟨h0, hW, hside, fun B hB => ?_⟩
        have hBn : (B.toNat : Int) + c.width ≤ W := by omega
        rw [read_untouched_n s.mem A x B w c.width hAW hBn (by omega)]
        exact hm B hB
      · simp at hc
  · intro i hi
    show writeBytes s.mem A x w _ = _
    rw [writeBytes_other s.mem x w A _ (hfoot.2.2.1 i hi)]
    exact h.image i hi
  · rw [hregs]; exact h.regs
  · rw [hsps]; exact h.sp
  · intro o l hmem
    obtain ⟨hAW, hcase, -⟩ := hfoot
    unfold AState.afterStore at hmem
    split at hmem
    · rename_i hnone
      rw [hnone] at hcase
      split at hmem
      rotate_left
      · simp at hmem
      rename_i hcz
      obtain ⟨h1, h2, h3⟩ := h.slots o l hmem
      refine ⟨h1, h2, fun a ha => ?_⟩
      rcases hcase with hcz' | hw | hall
      · exact absurd hcz hcz'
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
    {A : BitVec 64} {w : Nat} (hslot : SlotAt env addr A) :
    Value env (σ.loaded addr w) (readBytes s.mem A w) := by
  intro l hl
  unfold AState.loaded at hl
  split at hl
  · rename_i hw8
    subst hw8
    split at hl
    · rename_i o ho
      have hcase := hslot o ho
      rcases Option.map_eq_some_iff.mp hl with ⟨q, hq, rfl⟩
      have hqmem := List.mem_of_find?_eq_some hq
      have hq1 := List.find?_some hq
      simp only [decide_eq_true_eq] at hq1
      obtain ⟨_, _, h3⟩ := h.slots q.1 q.2 hqmem
      exact h3 A (by rw [hq1]; exact hcase)
    · cases hl
  · cases hl

theorem State.writeXorSp_ne (s : State) {n : Nat} (hn : n ≠ 31) (x : BitVec 64) :
    s.writeXorSp n x = s.writeX n x := by
  simp [State.writeXorSp, State.writeX, hn]

theorem Rel.frame (h : Rel R env σ t) {u : State} (hx : u.x = t.x) (hsp : u.sp = t.sp)
    (hm : u.mem = t.mem) (hc : u.codeBase = t.codeBase := by rfl)
    (hd : u.dataBase = t.dataBase := by rfl) (hf : u.flags = t.flags := by rfl) :
    Rel R env σ u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h.facts, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]; exact h.regs
  · rw [hsp]; exact h.sp
  · rw [hm]; exact h.slots
  · rw [hc]; exact h.code
  · rw [hd]; exact h.data
  · rw [hf]; exact h.cmp
  · rw [hx]; exact h.bound
  · rw [hx]; exact h.low
  · rw [hm]; exact h.cells
  · rw [hm]; exact h.image

theorem Rel.reflag (h : Rel R env σ t) {u : State} (hx : u.x = t.x) (hsp : u.sp = t.sp)
    (hm : u.mem = t.mem) {c : Option Tracked} (hcmp : CmpOk env c u.flags)
    (hc : u.codeBase = t.codeBase := by rfl) (hd : u.dataBase = t.dataBase := by rfl) :
    Rel R env (σ.withCmp c) u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h.facts, hcmp, ?_, ?_, ?_, ?_⟩
  · rw [hx]; exact h.regs
  · rw [hsp]; exact h.sp
  · rw [hm]; exact h.slots
  · rw [hc]; exact h.code
  · rw [hd]; exact h.data
  · rw [hx]; exact h.bound
  · rw [hx]; exact h.low
  · rw [hm]; exact h.cells
  · rw [hm]; exact h.image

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

theorem inRange_sound (h : Rel R env σ s) {l : Lin} (hr : σ.inRange l = true) :
    0 ≤ l.eval env ∧ l.eval env < W := by
  unfold AState.inRange at hr
  simp only [Bool.and_eq_true] at hr
  have g1 := entails_sound env hr.1 h.facts
  have g2 := entails_sound env hr.2 h.facts
  simp only [Lin.eval_sub, Lin.eval_ofConst] at g2
  have hWM : wordModulus = W := rfl
  omega

theorem exact_of_range {x : BitVec 64} {v : Int} (hc : Cg x.toNat v) (h0 : 0 ≤ v) (h1 : v < W) :
    (x.toNat : Int) = v :=
  Cg.eq hc (by omega) (toNat_lt x) h0 h1


theorem sumTerms_divExact (env : Env) (c : Int) :
    ∀ ts : List (Atom × Int), ts.all (fun q => q.2 % c == 0) = true →
      sumTerms env (ts.map fun q => (q.1, q.2 / c)) * c = sumTerms env ts := by
  intro ts
  induction ts with
  | nil => intro _; simp [sumTerms]
  | cons q rest ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    obtain ⟨hq, hrest⟩ := hall
    simp only [List.map_cons, sumTerms]
    rw [Int.add_mul, ih hrest]
    have : q.2 / c * c = q.2 := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hq)
    rw [show q.2 / c * q.1.eval env * c = (q.2 / c * c) * q.1.eval env by
      rw [Int.mul_assoc, Int.mul_comm (q.1.eval env) c, ← Int.mul_assoc], this]

theorem Lin.eval_divExact (env : Env) {l q : Lin} {c : Int} (h : l.divExact c = some q) :
    q.eval env * c = l.eval env := by
  unfold Lin.divExact at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨_, hk⟩, hall⟩ := hc
    simp only [Lin.eval]
    rw [Int.add_mul, sumTerms_divExact env c _ hall, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hk)]
  · cases h

theorem lsrValue_sound (h : Rel R env σ s) {m amount : Nat} {l : Lin}
    (hl : lsrValue σ m amount = some l) :
    ((s.readX m).toNat : Int) / 2 ^ amount = l.eval env := by
  unfold lsrValue at hl
  rcases hx : σ.readX m with _ | x
  · simp [hx] at hl
  · simp only [hx] at hl
    split at hl
    · rename_i hr
      have e := exact_of_range (readX_sound h m x hx) (inRange_sound h hr).1 (inRange_sound h hr).2
      split at hl
      · rename_i c hc
        cases hl
        have := Lin.eval_constant env _ c hc
        rw [Lin.eval_norm] at this
        rw [e, this, Lin.eval_ofConst]
      · split at hl
        · rename_i q hq
          cases hl
          have hd := Lin.eval_divExact env hq
          rw [Lin.eval_norm] at hd
          rw [e, ← hd]
          have : (0 : Int) < 2 ^ amount := Int.pow_pos (by decide)
          exact Int.mul_ediv_cancel _ (by omega)
        rcases Option.map_eq_some_iff.mp hl with ⟨a, ha, rfl⟩
        rw [e, Lin.eval_asAtom env ha, Lin.eval_atom]
        simp only [Atom.eval]
        push_cast
        rfl
    · cases hl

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
    obtain ⟨rfl, _⟩ := hc
    split at hl
    · rename_i a b ha hb'
      cases hl
      have xa := readX_sound h rn a ha
      have xb := readX_sound h m b hb'
      have hs : Cg (shiftReg .w64 (s.readX m) .lsl amount).toNat ((b.scale (2 ^ amount)).eval env) := by
        simp only [shiftReg]
        rw [Lin.eval_scale]
        exact (toNat_shiftLeft _ _).trans (xb.mul_const _)
      cases op with
      | add =>
        simp only [precise, Lin.eval_add]
        exact (awc_add _ _).trans (xa.add hs)
      | sub =>
        simp only [precise, Lin.eval_sub]
        exact (awc_sub _ _).trans (xa.sub hs)
    · cases hl
  · split at hl
    · rename_i hc
      obtain ⟨rfl, _, _⟩ := hc
      split at hl
      · rename_i a b ha hb'
        cases hl
        have xa := readX_sound h rn a ha
        have hv := lsrValue_sound h hb'
        have hs : Cg (shiftReg .w64 (s.readX m) .lsr amount).toNat (b.eval env) := by
          simp only [shiftReg]
          rw [← hv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          push_cast
          exact Cg.refl _
        cases op with
        | add =>
          simp only [precise, Lin.eval_add]
          exact (awc_add _ _).trans (xa.add hs)
        | sub =>
          simp only [precise, Lin.eval_sub]
          exact (awc_sub _ _).trans (xa.sub hs)
      · cases hl
    · cases hl

theorem rangedAtom_sound (h : Rel R env σ s) {n : Nat} {a : Atom} (ha : rangedAtom σ n = some a) :
    ((s.readX n).toNat : Int) = a.eval env := by
  unfold rangedAtom at ha
  split at ha
  · rename_i l hl
    split at ha
    · rename_i b hb
      split at ha
      · rename_i hr
        cases ha
        obtain ⟨r0, r1⟩ := inRange_sound h hr
        rw [← Lin.eval_asAtom env hb]
        exact exact_of_range (readX_sound h n l hl) r0 r1
      · cases ha
    · cases ha
  · cases ha

def Low32 (env : Env) (v : Option Lin) (x : BitVec 64) : Prop :=
  ∀ l, v = some l → (x.toNat : Int) = l.eval env % 2 ^ 32

theorem trunc32_toNat (v : BitVec 64) : (Width.w32.trunc v).toNat = v.toNat % 2 ^ 32 := by
  unfold Width.trunc
  simp only [BitVec.toNat_setWidth]
  omega

theorem cg_mod32 {x y : Int} (h : Cg x y) : x % 2 ^ 32 = y % 2 ^ 32 := by
  unfold Cg W at h
  omega

theorem below_sound (h : Rel R env σ s) {b : Int} {l : Lin} (hb : σ.below b l = true) :
    0 ≤ l.eval env ∧ l.eval env ≤ b - 1 := by
  unfold AState.below at hb
  simp only [Bool.and_eq_true] at hb
  have g1 := entails_sound env hb.1 h.facts
  have g2 := entails_sound env hb.2 h.facts
  simp only [Lin.eval_sub, Lin.eval_ofConst] at g2
  omega

theorem read32_sound (h : Rel R env σ s) (n : Nat) :
    ∀ l, σ.read32 n = some l → ((s.readX n).toNat : Int) % 2 ^ 32 = l.eval env % 2 ^ 32 := by
  intro l hl
  unfold AState.read32 at hl
  by_cases h31 : n = 31
  · simp only [h31, ite_true, Option.some.injEq] at hl
    subst hl h31
    simp [State.readX, Lin.eval_ofConst]
  · simp only [h31, ite_false] at hl
    by_cases hlt : n < 31
    · simp only [hlt, ite_true] at hl
      have hx : s.readX n = s.x n := by simp [State.readX, h31]
      rw [hx]
      cases hr : σ.regs n with
      | some l' =>
        rw [hr] at hl
        cases hl
        exact cg_mod32 (h.regs n _ hlt hr)
      | none =>
        rw [hr] at hl
        exact h.low n l hlt hl
    · simp [hlt] at hl

theorem write32_sound (h : Rel R env σ s) (n : Nat) {v : Option Lin} {x : BitVec 64}
    (hv : Low32 env v x) : Rel R env (σ.write32 n v) (s.writeX n x) := by
  cases v with
  | none => exact writeX_sound h n Value.ofNone
  | some l =>
    have hl := hv l rfl
    have base : Rel R env (σ.writeX n (if σ.below (2 ^ 32) l then some l else none)) (s.writeX n x) := by
      apply writeX_sound h n
      split
      · rename_i hb
        obtain ⟨b0, b1⟩ := below_sound h hb
        apply Value.ofSome
        rw [hl, Int.emod_eq_of_lt b0 (by omega)]
        exact Cg.refl _
      · exact Value.ofNone
    unfold AState.write32
    simp only
    split
    · rename_i hn
      have hx : (x.toNat : Int) < 2 ^ 32 := by
        rw [hl]; exact Int.emod_lt_of_pos _ (by decide)
      refine ⟨base.regs, base.sp, base.slots, base.code, base.data, base.facts, base.cmp, ?_,
        ?_, base.cells, base.image⟩
      · intro k c hk hc
        simp only at hc
        split at hc
        · rename_i hkn
          subst hkn
          cases hc
          have hne : k ≠ 31 := by omega
          simp only [State.writeX, hne, ite_false, ite_true]
          omega
        · exact base.bound k c hk hc
      · intro k c hk hc
        simp only at hc
        split at hc
        · rename_i hkn
          subst hkn
          cases hc
          have hne : k ≠ 31 := by omega
          simp only [State.writeX, hne, ite_false, ite_true]
          rw [hl]
          exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
        · exact base.low k c hk hc
    · exact base

theorem awc32_add (a b : BitVec 64) :
    ((Width.w32.trunc (addWithCarryW .w32 a b false).1).toNat : Int) =
      ((a.toNat : Int) + b.toNat) % 2 ^ 32 := by
  unfold addWithCarryW addWithCarry Width.trunc
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bool.toNat_false]
  omega

theorem awc32_sub (a b : BitVec 64) :
    ((Width.w32.trunc (addWithCarryW .w32 a (~~~b) true).1).toNat : Int) =
      ((a.toNat : Int) - b.toNat) % 2 ^ 32 := by
  unfold addWithCarryW addWithCarry Width.trunc
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bool.toNat_true, BitVec.toNat_not]
  have := b.isLt
  omega

theorem operand32_imm (s : State) (v : Nat) : (s.operand .w32 (.imm v)).toNat = v % 2 ^ 32 := by
  unfold State.operand Width.trunc
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem operand32_reg (s : State) (m : Nat) :
    (s.operand .w32 (.reg m .lsl 0)).toNat = (s.readX m).toNat % 2 ^ 32 := by
  unfold State.operand shiftReg Width.trunc
  simp only [BitVec.toNat_setWidth, BitVec.shiftLeft_zero]
  omega

theorem addSub32_value (h : Rel R env σ s) (op : AddSubOp) (rn : Nat) (operand : Operand) :
    Low32 env (symAddSub σ op .w32 rn operand)
      (Width.w32.trunc (match op with
        | .add => (addWithCarryW .w32 (Width.w32.trunc (match operand with
            | .imm _ => s.readXorSp rn
            | .reg .. => s.readX rn)) (s.operand .w32 operand) false).1
        | .sub => (addWithCarryW .w32 (Width.w32.trunc (match operand with
            | .imm _ => s.readXorSp rn
            | .reg .. => s.readX rn)) (~~~(s.operand .w32 operand)) true).1)) := by
  intro l hl
  cases operand with
  | imm v =>
    simp only [symAddSub] at hl
    split at hl
    · cases hl
    rename_i hrn
    rcases Option.map_eq_some_iff.mp hl with ⟨a, ha, rfl⟩
    have ra := read32_sound h rn a ha
    have hxs : s.readXorSp rn = s.readX rn := by simp [State.readXorSp, State.readX, hrn]
    have ho := operand32_imm s v
    have ht := trunc32_toNat (s.readX rn)
    cases op
    · simp only [precise, Lin.eval_add, Lin.eval_ofConst, hxs]
      rw [awc32_add, ht, ho]
      omega
    · simp only [precise, Lin.eval_sub, Lin.eval_ofConst, hxs]
      rw [awc32_sub, ht, ho]
      omega
  | reg m shift amount =>
    simp only [symAddSub] at hl
    split at hl
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      split at hl
      · rename_i a b ha hb
        cases hl
        have ra := read32_sound h rn a ha
        have rb := read32_sound h m b hb
        have ho := operand32_reg s m
        have ht := trunc32_toNat (s.readX rn)
        cases op
        · simp only [precise, Lin.eval_add]
          rw [awc32_add, ht, ho]
          omega
        · simp only [precise, Lin.eval_sub]
          rw [awc32_sub, ht, ho]
          omega
      · cases hl
    · cases hl

theorem not_setWidth32 (b : BitVec 64) : (~~~b).setWidth 32 = ~~~(b.setWidth 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_not]
  have := b.isLt
  try omega

theorem trackedCmp32_ok (h : Rel R env σ s) (rn : Nat) (operand : Operand) :
    CmpOk env (trackedCmp σ .sub .w32 rn operand)
      (addWithCarryW .w32 (Width.w32.trunc (match operand with
            | .imm _ => s.readXorSp rn
            | .reg .. => s.readX rn)) (~~~(s.operand .w32 operand)) true).2 := by
  have key : ∀ (a b : Lin) (L R : BitVec 64), (L.toNat : Int) % 2 ^ 32 = a.eval env % 2 ^ 32 →
      (R.toNat : Int) % 2 ^ 32 = b.eval env % 2 ^ 32 →
      CmpOk env (some (.sub .w32 a b)) (addWithCarryW .w32 (Width.w32.trunc L) (~~~R) true).2 := by
    intro a b L R hL hR
    refine ⟨L.setWidth 32, R.setWidth 32, ?_, ?_, ?_⟩
    · simp only [BitVec.toNat_setWidth]; omega
    · simp only [BitVec.toNat_setWidth]; omega
    · simp only [addWithCarryW, not_setWidth32]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp only [Width.trunc, BitVec.toNat_setWidth]
      omega
  cases operand with
  | imm v =>
    simp only [trackedCmp]
    split
    · exact cmpOk_none _ _
    rename_i hrn
    cases ha : σ.read32 rn with
    | none => exact cmpOk_none _ _
    | some a =>
      simp only [Option.map_some]
      have hxs : s.readXorSp rn = s.readX rn := by simp [State.readXorSp, State.readX, hrn]
      rw [hxs]
      refine key a _ _ _ (read32_sound h rn a ha) ?_
      rw [operand32_imm, Lin.eval_ofConst]
      omega
  | reg m shift amount =>
    simp only [trackedCmp]
    split
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      split
      · rename_i a b ha hb
        refine key a b _ _ (read32_sound h rn a ha) ?_
        rw [operand32_reg]
        have := read32_sound h m b hb
        omega
      · exact cmpOk_none _ _
    · exact cmpOk_none _ _

theorem and_mask_value (h : Rel R env σ s) {w : Width} {rn mask k : Nat} {l : Lin}
    (hk : (List.range w.bits).find? (fun k => 2 ^ k = mask + 1) = some k)
    (hl : ((rangedAtom σ rn).map fun a =>
        (Lin.atom a).sub ((Lin.atom (.quot a (2 ^ k))).scale (2 ^ k : Nat))) = some l) :
    k ≤ w.bits ∧ mask = 2 ^ k - 1 ∧
      l.eval env = ((s.readX rn).toNat % 2 ^ k : Nat) := by
  have hk' := List.find?_some hk
  have hkr := List.mem_range.mp (List.mem_of_find?_eq_some hk)
  simp only [decide_eq_true_eq] at hk'
  rcases Option.map_eq_some_iff.mp hl with ⟨a, ha, rfl⟩
  have hv := rangedAtom_sound h ha
  refine ⟨by omega, by omega, ?_⟩
  rw [Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Lin.eval_atom]
  simp only [Atom.eval]
  rw [← hv]
  have e := Int.emod_def ((s.readX rn).toNat : Int) ((2 ^ k : Nat) : Int)
  rw [Int.mul_comm] at e
  rw [Int.natCast_emod, ← e]

theorem himask (n k : Nat) (hn : n < 2 ^ 64) (hk : k < 64) :
    n &&& (2 ^ 64 - 2 ^ k) = 2 ^ k * (n / 2 ^ k) := by
  have hsplit : 2 ^ 64 - 2 ^ k = (2 ^ (64 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, ← Nat.pow_add, Nat.one_mul, Nat.sub_add_cancel (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hsplit, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h1 : k ≤ i
  · have e : k + (i - k) = i := by omega
    by_cases h2 : i < 64
    · simp [h1, e, show i - k < 64 - k by omega]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h1, e, this]
  · simp [h1]

theorem neg_ediv_ceil (y q : Int) (hq : 0 < q) : (-y) / q = -((y + q - 1) / q) := by
  have h1 := Int.ediv_mul_le (y + q - 1) (Int.ne_of_gt hq)
  have h2 := Int.lt_ediv_add_one_mul_self (y + q - 1) hq
  generalize (y + q - 1) / q = r at *
  rw [Int.add_mul, Int.one_mul] at h2
  apply Int.le_antisymm
  · have : (-y) / q < -r + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hq, Int.add_mul, Int.neg_mul, Int.one_mul]
      generalize r * q = P at *
      omega
    omega
  · rw [Int.le_ediv_iff_mul_le hq, Int.neg_mul]
    generalize r * q = P at *
    omega

theorem floor_scaled (m u t c' X : Int) (hm : m ≠ 0) (hK : 0 < m * u) :
    (m * u) * ((m * c' + m * u * t + m * X) / (m * u)) =
      if 0 < m then m * u * t + (m * u) * ((X + c') / (u.natAbs : Int))
      else m * u * t - (m * u) * ((X + (c' + (u.natAbs : Int) - 1)) / (u.natAbs : Int)) := by
  have hK0 : m * u ≠ 0 := Int.ne_of_gt hK
  have split : m * c' + m * u * t + m * X = m * (X + c') + t * (m * u) := by
    rw [Int.mul_add, Int.mul_comm t (m * u)]; omega
  rw [split, Int.add_mul_ediv_right _ _ hK0, Int.mul_add, Int.add_comm (m * u * (m * (X + c') / (m * u)))]
  by_cases hp : 0 < m
  · rw [if_pos hp]
    have hu : 0 < u := by
      rcases Int.lt_or_le 0 u with h | h
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hp)
        rw [Int.mul_zero] at this; omega
    rw [Int.mul_ediv_mul_of_pos _ _ hp, Int.natAbs_of_nonneg (Int.le_of_lt hu), Int.mul_comm (m * u) t]
  · rw [if_neg hp]
    have hn : 0 < -m := by omega
    have hu : 0 < -u := by
      rcases Int.lt_or_le 0 (-u) with h | h
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hn)
        rw [Int.mul_zero, Int.neg_mul_neg] at this; omega
    have e1 : m * (X + c') = (-m) * (-(X + c')) := by rw [Int.neg_mul_neg]
    have e2 : m * u = (-m) * (-u) := by rw [Int.neg_mul_neg]
    have habs : (u.natAbs : Int) = -u := by omega
    rw [e1, e2, Int.mul_ediv_mul_of_pos _ _ hn, neg_ediv_ceil _ _ hu, ← e2, habs, Int.mul_neg,
      Int.mul_comm (m * u) t]
    have : X + c' + -u - 1 = X + (c' + -u - 1) := by omega
    rw [this]; omega

theorem floorWith_eval (h : Rel R env σ s) {k : Nat} {c : Int} {a x : Atom} {m : Int} {out : Lin}
    (hw : floorWith σ k c a x m = some out) :
    2 ^ k * ((c + a.eval env + m * x.eval env) / 2 ^ k) = out.eval env := by
  unfold floorWith at hw
  split at hw
  · rename_i hcond
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨hent, hm⟩, hdk⟩, hdc⟩ := hcond
    have hal := entails_sound env hent h.facts
    simp only [atomAlignFact, Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Atom.eval] at hal
    push_cast at hal
    have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
    obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hdk
    obtain ⟨c', hc⟩ := Int.dvd_of_emod_eq_zero hdc
    have hku : (2 : Int) ^ k / m = u := by rw [hu]; exact Int.mul_ediv_cancel_left u hm
    have hcc : c / m = c' := by rw [hc]; exact Int.mul_ediv_cancel_left c' hm
    rw [hku, hcc] at hw
    have hdm := Int.emod_add_mul_ediv (a.eval env) (2 ^ k)
    have hdn := Int.emod_nonneg (a.eval env) (Int.ne_of_gt hp)
    rw [Int.mul_comm] at hal
    have hA : a.eval env = m * u * (a.eval env / 2 ^ k) := by
      rw [← hu]
      generalize (2 : Int) ^ k * (a.eval env / 2 ^ k) = P at *
      omega
    generalize a.eval env / 2 ^ k = t at hA
    have key := floor_scaled m u t c' (x.eval env) hm (by rw [← hu]; exact hp)
    rw [hc, hA, hu, key]
    split at hw
    · rename_i hpos
      cases hw
      rw [if_pos hpos]
      simp only [Lin.eval_add, Lin.eval_scale, Lin.eval_atom, Atom.eval]
      push_cast
      rw [hA, hu, Int.mul_comm (_ / _) (m * u)]
    · rename_i hneg
      cases hw
      rw [if_neg hneg]
      simp only [Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Atom.eval]
      push_cast
      rw [hA, hu]
      have : x.eval env + (c' + (u.natAbs : Int) - 1) = x.eval env + c' + u.natAbs - 1 := by omega
      rw [this, Int.mul_comm (_ / _) (m * u)]
  · cases hw

theorem floor_cg {x y : Int} {k : Nat} (hk : k ≤ 64) (h : Cg x y) :
    Cg (2 ^ k * (x / 2 ^ k)) (2 ^ k * (y / 2 ^ k)) := by
  unfold Cg W at *
  have hW : (2 : Int) ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Int.pow_add]; congr 1; omega
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have hx := Int.emod_add_mul_ediv x (2 ^ 64)
  have hy := Int.emod_add_mul_ediv y (2 ^ 64)
  generalize x / 2 ^ 64 = zx at hx
  generalize y / 2 ^ 64 = zy at hy
  have ex : x = x % 2 ^ 64 + 2 ^ k * (2 ^ (64 - k) * zx) := by rw [← Int.mul_assoc, ← hW]; omega
  have ey : y = y % 2 ^ 64 + 2 ^ k * (2 ^ (64 - k) * zy) := by rw [← Int.mul_assoc, ← hW]; omega
  rw [ex, ey, h, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hp), Int.add_mul_ediv_left _ _ (Int.ne_of_gt hp),
    Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, ← hW]
  rw [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  conv => rhs; rw [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

theorem scaledFloor_value (h : Rel R env σ s) {rn k mask : Nat} {x l : Lin} (hk : k < 64)
    (hmask : mask + 2 ^ k = 2 ^ 64) (hx : σ.readX rn = some x) (hl : scaledFloor σ k x = some l) :
    Cg ((s.readX rn &&& BitVec.ofNat 64 mask).toNat) (l.eval env) := by
  have hlt : mask < 2 ^ 64 := by have := Nat.two_pow_pos k; omega
  have hmk : mask = 2 ^ 64 - 2 ^ k := by omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hmk,
    himask _ _ (s.readX rn).isLt hk]
  have hcast : (((2 ^ k * ((s.readX rn).toNat / 2 ^ k)) : Nat) : Int) =
      2 ^ k * (((s.readX rn).toNat : Int) / 2 ^ k) := by
    push_cast
    rfl
  rw [hcast]
  refine (floor_cg (by omega) (readX_sound h rn x hx)).trans ?_
  unfold scaledFloor at hl
  split at hl
  · rename_i p i r j hterms
    have ex : x.eval env = x.norm.const + (i * p.eval env + j * r.eval env) := by
      rw [← Lin.eval_norm]
      simp only [Lin.eval, hterms, sumTerms]
      omega
    split at hl
    · rename_i hi
      subst hi
      rw [← floorWith_eval h hl, ex]
      have : x.norm.const + (1 * p.eval env + j * r.eval env) = x.norm.const + p.eval env + j * r.eval env := by
        omega
      rw [this]
      exact Cg.refl _
    · split at hl
      · rename_i _ hj
        subst hj
        rw [← floorWith_eval h hl, ex]
        have : x.norm.const + (i * p.eval env + 1 * r.eval env) = x.norm.const + r.eval env + i * p.eval env := by
          omega
        rw [this]
        exact Cg.refl _
      · cases hl
  · cases hl

theorem highMask_value (h : Rel R env σ s) {rn k mask : Nat} {l : Lin} (hk : k < 64)
    (hmask : mask + 2 ^ k = 2 ^ 64) (hl : highMask σ rn k = some l) :
    Cg ((s.readX rn &&& BitVec.ofNat 64 mask).toNat) (l.eval env) := by
  unfold highMask at hl
  rcases hx : σ.readX rn with _ | x
  · simp [hx] at hl
  · simp only [hx] at hl
    split at hl
    · rename_i hr
      split at hl
      · rename_i c a hn
        split at hl
        · rename_i hc
          cases hl
          have e := exact_of_range (readX_sound h rn x hx) (inRange_sound h hr).1 (inRange_sound h hr).2
          have en : x.eval env = c + a.eval env := by
            rw [← Lin.eval_norm, hn]; simp [Lin.eval, sumTerms]; try omega
          have hlt : mask < 2 ^ 64 := by have := Nat.two_pow_pos k; omega
          have hmk : mask = 2 ^ 64 - 2 ^ k := by omega
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hmk,
            himask _ _ (s.readX rn).isLt hk, Lin.eval_addConst, Lin.eval_scale, Lin.eval_atom]
          simp only [Atom.eval]
          have hpos : (0 : Int) < 2 ^ k := by
            have := Nat.two_pow_pos k
            exact_mod_cast this
          obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (by exact_mod_cast hc)
          push_cast at ht
          have hdiv : ((s.readX rn).toNat : Int) / 2 ^ k = a.eval env / 2 ^ k + t := by
            rw [e, en, ht, Int.add_comm, Int.add_mul_ediv_left _ _ (by omega)]
          have hcast : (((2 ^ k * ((s.readX rn).toNat / 2 ^ k)) : Nat) : Int) =
              2 ^ k * (((s.readX rn).toNat : Int) / 2 ^ k) := by
            push_cast
            rfl
          rw [hcast, hdiv, ht]
          unfold Cg
          congr 1
          rw [Int.mul_add]
          push_cast
          rw [Int.mul_comm (Atom.eval env a / 2 ^ k) (2 ^ k)]
        · cases hl
          have e := exact_of_range (readX_sound h rn x hx) (inRange_sound h hr).1 (inRange_sound h hr).2
          have en : x.eval env = c + a.eval env := by
            rw [← Lin.eval_norm, hn]; simp [Lin.eval, sumTerms]; try omega
          have hlt : mask < 2 ^ 64 := by have := Nat.two_pow_pos k; omega
          have hmk : mask = 2 ^ 64 - 2 ^ k := by omega
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hmk,
            himask _ _ (s.readX rn).isLt hk, Lin.eval_scale, Lin.eval_atom]
          simp only [Atom.eval]
          have hcast : (((2 ^ k * ((s.readX rn).toNat / 2 ^ k)) : Nat) : Int) =
              2 ^ k * (((s.readX rn).toNat : Int) / 2 ^ k) := by
            push_cast
            rfl
          rw [hcast, e, en]
          unfold Cg
          push_cast
          rw [Int.add_comm c, Int.mul_comm]
      · exact scaledFloor_value h hk hmask hx hl
    · exact scaledFloor_value h hk hmask hx hl

theorem and_high_ones {X M k n : Nat} (hX : X < 2 ^ (k + n)) (hM : M / 2 ^ k = 2 ^ n - 1) :
    X &&& M = 2 ^ k * (X / 2 ^ k) + (X % 2 ^ k &&& M % 2 ^ k) := by
  have hx := Nat.div_add_mod X (2 ^ k)
  have hm := Nat.div_add_mod M (2 ^ k)
  have hq : X / 2 ^ k < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.add_comm]; exact hX
  have hr : X % 2 ^ k &&& M % 2 ^ k < 2 ^ k := Nat.and_lt_two_pow _ (Nat.mod_lt _ (Nat.two_pow_pos k))
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hr]
  have e1 := Nat.testBit_two_pow_mul_add (X / 2 ^ k) (Nat.mod_lt X (Nat.two_pow_pos k)) j
  have e2 := Nat.testBit_two_pow_mul_add (M / 2 ^ k) (Nat.mod_lt M (Nat.two_pow_pos k)) j
  rw [hx] at e1
  rw [hm, hM] at e2
  rw [e1, e2]
  split
  · rw [Nat.testBit_and]
  · rw [Nat.testBit_two_pow_sub_one]
    by_cases hj : j - k < n
    · simp [hj]
    · simp only [hj, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem aligned_split {X D k : Nat} {c : Int} (hX : (X : Int) = c + D) (hD : D % 2 ^ k = 0) :
    X % 2 ^ k = (c % 2 ^ k).toNat ∧ ((2 ^ k * (X / 2 ^ k) : Nat) : Int) = c - c % 2 ^ k + D := by
  have hp : (0 : Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
  have hD' : (D : Int) % 2 ^ k = 0 := by exact_mod_cast hD
  have hm : (X : Int) % 2 ^ k = c % 2 ^ k := by
    rw [hX, Int.add_emod, hD', Int.add_zero, Int.emod_emod]
  have hn := Int.emod_nonneg c (Int.ne_of_gt hp)
  have hXm : ((X % 2 ^ k : Nat) : Int) = (X : Int) % 2 ^ k := by push_cast; rfl
  constructor
  · omega
  · have e := Nat.div_add_mod X (2 ^ k)
    have : ((2 ^ k * (X / 2 ^ k) : Nat) : Int) = X - ((X % 2 ^ k : Nat) : Int) := by omega
    rw [this, hXm, hm, hX]; omega

theorem and_bit_nat (X j : Nat) : X &&& 2 ^ j = 2 ^ j * (X / 2 ^ j % 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_mul]
  by_cases h : j = i
  · subst h
    have hb := Nat.mod_lt (X / 2 ^ j) (by omega : 0 < 2)
    simp only [decide_true, Bool.and_true, Nat.le_refl, Nat.sub_self, Nat.testBit_zero,
      Nat.mod_mod, Nat.testBit_eq_decide_div_mod_eq (x := X), Bool.true_and]
  · simp only [h, decide_false, Bool.and_false]
    by_cases hi : i ≥ j
    · have hlt : X / 2 ^ j % 2 < 2 ^ (i - j) := by
        have := Nat.mod_lt (X / 2 ^ j) (by omega : 0 < 2)
        have : 2 ≤ 2 ^ (i - j) := by
          have : 1 ≤ i - j := by omega
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (i - j) := Nat.pow_le_pow_right (by omega) this
        omega
      simp [hi, Nat.testBit_lt_two_pow hlt]
    · simp [hi]

theorem and_bit (X j : Nat) :
    ((X &&& 2 ^ j : Nat) : Int) = 2 ^ j * ((X / 2 ^ j : Nat) : Int) - 2 ^ (j + 1) * ((X / 2 ^ (j + 1) : Nat) : Int) := by
  rw [and_bit_nat]
  have hd : X / 2 ^ (j + 1) = X / 2 ^ j / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hd]
  have e := Nat.div_add_mod (X / 2 ^ j) 2
  generalize X / 2 ^ j = q at *
  have hp : (2 : Int) ^ (j + 1) = 2 ^ j * 2 := Int.pow_succ 2 j
  rw [hp, Int.mul_assoc]
  have e' : ((q % 2 : Nat) : Int) = q - 2 * ((q / 2 : Nat) : Int) := by omega
  push_cast at e' ⊢
  rw [e', Int.mul_sub]

theorem bitValue_value (h : Rel R env σ s) {rn j : Nat} {l : Lin} (hl : bitValue σ rn j = some l) :
    Cg ((s.readX rn &&& BitVec.ofNat 64 (2 ^ j)).toNat) (l.eval env) := by
  unfold bitValue at hl
  rcases Option.map_eq_some_iff.mp hl with ⟨a, ha, rfl⟩
  have hv := rangedAtom_sound h ha
  rw [Lin.eval_sub, Lin.eval_scale, Lin.eval_scale, Lin.eval_atom, Lin.eval_atom]
  simp only [Atom.eval]
  rw [← hv, BitVec.toNat_and, BitVec.toNat_ofNat]
  by_cases hj : j < 64
  · have hlt : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hj
    rw [Nat.mod_eq_of_lt hlt, and_bit]
    push_cast
    rw [Int.mul_comm (2 ^ j), Int.mul_comm (2 ^ (j + 1))]
    exact Cg.refl _
  · have hX := (s.readX rn).isLt
    have h1 : (s.readX rn).toNat / 2 ^ j = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : (s.readX rn).toNat / 2 ^ (j + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))
    have h3 : 2 ^ j % 2 ^ 64 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
    have hi1 : ((s.readX rn).toNat : Int) / ((2 ^ j : Nat) : Int) = 0 := by rw [← Int.natCast_ediv, h1]; rfl
    have hi2 : ((s.readX rn).toNat : Int) / ((2 ^ (j + 1) : Nat) : Int) = 0 := by rw [← Int.natCast_ediv, h2]; rfl
    rw [h3, Nat.and_zero]
    push_cast at hi1 hi2 ⊢
    rw [hi1, hi2]
    simp only [Int.zero_mul, Int.sub_zero]
    exact Cg.refl _

theorem bitValue_exact (h : Rel R env σ s) {rn j : Nat} {l : Lin} (hl : bitValue σ rn j = some l) :
    l.eval env = (((s.readX rn).toNat &&& 2 ^ j : Nat) : Int) := by
  unfold bitValue at hl
  rcases Option.map_eq_some_iff.mp hl with ⟨a, ha, rfl⟩
  have hv := rangedAtom_sound h ha
  rw [Lin.eval_sub, Lin.eval_scale, Lin.eval_scale, Lin.eval_atom, Lin.eval_atom, and_bit]
  simp only [Atom.eval]
  rw [← hv]
  push_cast
  rw [Int.mul_comm (2 ^ j), Int.mul_comm (2 ^ (j + 1))]

theorem bitFacts_sound (h : Rel R env σ s) (rn mask : Nat) :
    AllNonneg env (bitFacts σ rn mask ((s.readX rn).toNat &&& mask)) := by
  intro f hf
  unfold bitFacts at hf
  split at hf
  · rename_i j hj
    have hj' := List.find?_some hj
    simp only [decide_eq_true_eq] at hj'
    split at hf
    · rename_i l hl
      have e := bitValue_exact h hl
      rw [hj'] at e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · rw [Lin.eval_addConst, e]; omega
      · rw [Lin.eval_addConst, Lin.eval_scale, e]; omega
    · simp at hf
  · simp at hf

theorem alignedAnd_value (h : Rel R env σ s) {rn mask : Nat} {l : Lin} (hl : alignedAnd σ rn mask = some l) :
    Cg ((s.readX rn &&& BitVec.ofNat 64 mask).toNat) (l.eval env) := by
  unfold alignedAnd at hl
  rcases hx : σ.readX rn with _ | x
  · simp [hx] at hl
  · simp only [hx] at hl
    split at hl
    · rename_i hr
      split at hl
      · rename_i c hn
        split at hl
        · rename_i k hk
          cases hl
          have hk' := List.find?_some hk
          have hkr := List.mem_range.mp (List.mem_of_find?_eq_some hk)
          simp only [Bool.and_eq_true, beq_iff_eq] at hk'
          obtain ⟨hmk, hfact⟩ := hk'
          have hf := entails_sound env hfact h.facts
          simp only [alignFact, Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Atom.eval] at hf
          have hp : (0 : Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
          have hdm := Int.emod_add_mul_ediv (env.data.toNat : Int) (2 ^ k)
          have hdn := Int.emod_nonneg (env.data.toNat : Int) (Int.ne_of_gt hp)
          push_cast at hf
          rw [Int.mul_comm] at hdm
          have hD : env.data.toNat % 2 ^ k = 0 := by
            have : (env.data.toNat : Int) % 2 ^ k = 0 := by omega
            exact_mod_cast this
          have e := exact_of_range (readX_sound h rn x hx) (inRange_sound h hr).1 (inRange_sound h hr).2
          have en : x.eval env = c + env.data.toNat := by
            rw [← Lin.eval_norm, hn]; simp [Lin.eval, sumTerms, Atom.eval]
          have hsplit := aligned_split (e.trans en) hD
          have hmlt : mask < 2 ^ 64 := by
            have e1 := Nat.div_add_mod mask (2 ^ k)
            have e2 := Nat.mod_lt mask (Nat.two_pow_pos k)
            have e3 : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
            have e4 : 2 ^ k * (2 ^ (64 - k) - 1) = 2 ^ 64 - 2 ^ k := by
              rw [Nat.mul_sub, Nat.mul_one, e3]
            rw [hmk] at e1
            have hP : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
            generalize 2 ^ k = P at *
            omega
          have hX : (s.readX rn).toNat < 2 ^ (k + (64 - k)) := by
            have : k + (64 - k) = 64 := by omega
            rw [this]; exact (s.readX rn).isLt
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt, and_high_ones hX hmk,
            hsplit.1, Lin.eval_atomPlus]
          simp only [Atom.eval]
          unfold Cg
          congr 1
          rw [Int.natCast_add, hsplit.2]
          omega
        · split at hl
          · rename_i k hk
            cases hl
            have hk' := List.find?_some hk
            have hkr := List.mem_range.mp (List.mem_of_find?_eq_some hk)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
            obtain ⟨hmk, hfact⟩ := hk'
            have hf := entails_sound env hfact h.facts
            simp only [alignFact, Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Atom.eval] at hf
            have hp : (0 : Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
            have hdm := Int.emod_add_mul_ediv (env.data.toNat : Int) (2 ^ k)
            have hdn := Int.emod_nonneg (env.data.toNat : Int) (Int.ne_of_gt hp)
            push_cast at hf
            rw [Int.mul_comm] at hdm
            have hD : env.data.toNat % 2 ^ k = 0 := by
              have : (env.data.toNat : Int) % 2 ^ k = 0 := by omega
              exact_mod_cast this
            have e := exact_of_range (readX_sound h rn x hx) (inRange_sound h hr).1 (inRange_sound h hr).2
            have en : x.eval env = c + env.data.toNat := by
              rw [← Lin.eval_norm, hn]; simp [Lin.eval, sumTerms, Atom.eval]
            have hsplit := aligned_split (e.trans en) hD
            have hmlt : mask < 2 ^ 64 :=
              Nat.lt_of_lt_of_le hmk (Nat.pow_le_pow_right (by omega) (by omega))
            have hlow : (s.readX rn).toNat &&& mask = (s.readX rn).toNat % 2 ^ k &&& mask := by
              apply Nat.eq_of_testBit_eq
              intro i
              rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
              by_cases hi : i < k
              · simp [hi]
              · have : mask.testBit i = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmk (Nat.pow_le_pow_right (by omega) (by omega)))
                simp [this]
            rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt, hlow, hsplit.1,
              Lin.eval_ofConst]
            exact Cg.refl _
          · cases hl
      · cases hl
    · cases hl

theorem xor_low (X v k : Nat) (hv : v < 2 ^ k) : X ^^^ v = 2 ^ k * (X / 2 ^ k) + (X % 2 ^ k ^^^ v) := by
  have hr : X % 2 ^ k ^^^ v < 2 ^ k := Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos k)) hv
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr]
  split
  · rename_i hi
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
    simp [hi]
  · rename_i hi
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    have : v < 2 ^ i := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow this, Bool.xor_false]

theorem alignedXor_value (h : Rel R env σ s) {rn v : Nat} {l : Lin} (hl : alignedXor σ rn v = some l) :
    Cg ((s.readX rn ^^^ BitVec.ofNat 64 v).toNat) (l.eval env) := by
  unfold alignedXor at hl
  rcases hx : σ.readX rn with _ | x
  · simp [hx] at hl
  · simp only [hx] at hl
    split at hl
    · rename_i hr
      split at hl
      · rename_i c hn
        split at hl
        · rename_i k hk
          cases hl
          have hk' := List.find?_some hk
          have hkr := List.mem_range.mp (List.mem_of_find?_eq_some hk)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
          obtain ⟨hvk, hfact⟩ := hk'
          have hf := entails_sound env hfact h.facts
          simp only [alignFact, Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Atom.eval] at hf
          have hp : (0 : Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
          have hdm := Int.emod_add_mul_ediv (env.data.toNat : Int) (2 ^ k)
          have hdn := Int.emod_nonneg (env.data.toNat : Int) (Int.ne_of_gt hp)
          push_cast at hf
          rw [Int.mul_comm] at hdm
          have hD : env.data.toNat % 2 ^ k = 0 := by
            have : (env.data.toNat : Int) % 2 ^ k = 0 := by omega
            exact_mod_cast this
          have e := exact_of_range (readX_sound h rn x hx) (inRange_sound h hr).1 (inRange_sound h hr).2
          have en : x.eval env = c + env.data.toNat := by
            rw [← Lin.eval_norm, hn]; simp [Lin.eval, sumTerms, Atom.eval]
          have hsplit := aligned_split (e.trans en) hD
          have hv64 : v < 2 ^ 64 :=
            Nat.lt_of_lt_of_le hvk (Nat.pow_le_pow_right (by omega) (by omega))
          rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64, xor_low _ _ _ hvk,
            hsplit.1, Lin.eval_atomPlus]
          simp only [Atom.eval]
          unfold Cg
          congr 1
          rw [Int.natCast_add, hsplit.2]
          omega
        · cases hl
      · cases hl
    · cases hl

theorem logical_value (h : Rel R env σ s) (op : LogicalOp) (setFlags : Bool)
    (rn : Nat) (operand : Operand) :
    Value env (symLogical σ op setFlags .w64 rn operand)
      (Width.w64.trunc (match op with
        | .and => Width.w64.trunc (s.readX rn) &&& s.operand .w64 operand
        | .orr => Width.w64.trunc (s.readX rn) ||| s.operand .w64 operand
        | .eor => Width.w64.trunc (s.readX rn) ^^^ s.operand .w64 operand
        | .bic => Width.w64.trunc (s.readX rn) &&& ~~~(s.operand .w64 operand)
        | .orn => Width.w64.trunc (s.readX rn) ||| ~~~(s.operand .w64 operand)
        | .eon => Width.w64.trunc (s.readX rn) ^^^ ~~~(s.operand .w64 operand))) := by
  intro l hl
  have hz : s.readX 31 = 0 := by simp [State.readX]
  have hz0 : ∀ x : BitVec 64, 0 ||| x = x := fun x => by simp
  cases op <;> cases operand <;> simp only [symLogical, reduceCtorEq] at hl
  · rename_i mask
    split at hl
    · rename_i k hk
      split at hl
      rotate_left
      · simp only [ite_true] at hl
        unfold Width.trunc State.operand
        exact alignedAnd_value h hl
      rename_i a ha
      have hl : ((rangedAtom σ rn).map fun a =>
          (Lin.atom a).sub ((Lin.atom (.quot a (2 ^ k))).scale (2 ^ k : Nat))) = some l := by
        rw [ha]; exact hl
      obtain ⟨hkb, hmask, hev⟩ := and_mask_value h hk hl
      simp only [Width.bits] at hkb
      have hlt : mask < 2 ^ 64 := by
        have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hev]
      simp only [State.operand, Width.trunc, BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hlt, hmask, Nat.and_two_pow_sub_one_eq_mod]
      exact Cg.refl _
    · split at hl
      · rename_i k hk
        have hk' := List.find?_some hk
        have hkr := List.mem_range.mp (List.mem_of_find?_eq_some hk)
        simp only [decide_eq_true_eq] at hk'
        unfold Width.trunc State.operand
        exact highMask_value h hkr hk' hl
      · split at hl
        · rename_i j hj
          have hj' := List.find?_some hj
          simp only [decide_eq_true_eq] at hj'
          unfold Width.trunc State.operand
          rw [← hj']
          exact bitValue_value h hl
        · unfold Width.trunc State.operand
          exact alignedAnd_value h hl
      · cases hl
  · rename_i m shift amount
    split at hl
    · cases hl
    by_cases h1 : rn = 31 ∧ shift = .lsl ∧ amount = 0
    · simp only [h1, and_self, ite_true] at hl
      obtain ⟨rfl, rfl, rfl⟩ := h1
      unfold Width.trunc State.operand shiftReg
      simp only [hz, hz0, BitVec.shiftLeft_zero]
      exact readX_sound h m l hl
    · simp only [h1, ite_false] at hl
      by_cases h2 : rn = 31 ∧ shift = .lsr ∧ 0 < amount ∧ amount < 64
      · simp only [h2, and_self, ite_true] at hl
        obtain ⟨rfl, rfl, _, _⟩ := h2
        have hv := lsrValue_sound h hl
        unfold Width.trunc State.operand shiftReg
        simp only [hz, hz0]
        rw [← hv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        push_cast
        exact Cg.refl _
      · simp only [h2, ite_false] at hl
        by_cases h3 : rn = 31 ∧ shift = .lsl ∧ amount < 64
        · simp only [h3, and_self, ite_true, Option.map_eq_some_iff] at hl
          obtain ⟨b, hb, rfl⟩ := hl
          obtain ⟨rfl, rfl, _⟩ := h3
          unfold Width.trunc State.operand shiftReg
          simp only [hz, hz0]
          rw [Lin.eval_scale]
          exact (toNat_shiftLeft _ _).trans ((readX_sound h m b hb).mul_const _)
        · simp only [h3, ite_false] at hl
          cases hl
  · rename_i v
    unfold eorConst at hl
    split at hl
    · rename_i l0 hx
      split at hl
      · rename_i c hc
        split at hl
        · rename_i hb
          cases hl
          have r := readX_sound h rn l0 hx
          have e : l0.eval env = c := by rw [← Lin.eval_norm]; exact Lin.eval_constant env _ c hc
          rw [e] at r
          have hlt := (s.readX rn).isLt
          have hx' : (s.readX rn).toNat = c.toNat := by
            unfold Cg at r
            have : ((s.readX rn).toNat : Int) = c := by
              rw [Int.emod_eq_of_lt (by omega) (by unfold W; omega),
                Int.emod_eq_of_lt (by omega) (by unfold W; omega)] at r
              exact r
            omega
          simp only [State.operand, Width.trunc, BitVec.toNat_xor, BitVec.toNat_ofNat, Lin.eval_ofConst]
          rw [hx', Nat.mod_eq_of_lt hb.2.2]
          exact Cg.refl _
        · cases hl
      · unfold Width.trunc State.operand
        exact alignedXor_value h hl
    · cases hl
  · rename_i m shift amount
    split at hl
    · rename_i hc
      obtain ⟨_, rfl, rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at hl
      subst hl
      simp only [State.operand, Width.trunc, shiftReg, BitVec.shiftLeft_zero, BitVec.xor_self,
        BitVec.toNat_zero, Lin.eval_ofConst]
      exact Cg.refl _
    · cases hl

theorem logical_value32 (h : Rel R env σ s) (op : LogicalOp) (setFlags : Bool)
    (rn : Nat) (operand : Operand) :
    Low32 env (symLogical σ op setFlags .w32 rn operand)
      (Width.w32.trunc (match op with
        | .and => Width.w32.trunc (s.readX rn) &&& s.operand .w32 operand
        | .orr => Width.w32.trunc (s.readX rn) ||| s.operand .w32 operand
        | .eor => Width.w32.trunc (s.readX rn) ^^^ s.operand .w32 operand
        | .bic => Width.w32.trunc (s.readX rn) &&& ~~~(s.operand .w32 operand)
        | .orn => Width.w32.trunc (s.readX rn) ||| ~~~(s.operand .w32 operand)
        | .eon => Width.w32.trunc (s.readX rn) ^^^ ~~~(s.operand .w32 operand))) := by
  intro l hl
  have hz : s.readX 31 = 0 := by simp [State.readX]
  have hz0 : ∀ x : BitVec 64, 0 ||| x = x := fun x => by simp
  cases op <;> cases operand <;> simp only [symLogical, reduceCtorEq] at hl
  · rename_i mask
    split at hl
    · rename_i k hk
      split at hl
      rotate_left
      · simp only [ite_false, reduceCtorEq] at hl
      rename_i a ha
      have hl : ((rangedAtom σ rn).map fun a =>
          (Lin.atom a).sub ((Lin.atom (.quot a (2 ^ k))).scale (2 ^ k : Nat))) = some l := by
        rw [ha]; exact hl
      obtain ⟨hkb, hmask, hev⟩ := and_mask_value h hk hl
      simp only [Width.bits] at hkb
      have hpk : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : mask < 2 ^ 32 := by omega
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hdv : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
      rw [hev]
      simp only [State.operand, Width.trunc, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hm := Nat.mod_mod_of_dvd ((s.readX rn).toNat) hdv
      have hr := Nat.mod_lt ((s.readX rn).toNat) hpos
      rw [Nat.mod_eq_of_lt (show mask < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show mask % 2 ^ 32 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hlt, hmask, Nat.and_two_pow_sub_one_eq_mod]
      have hsm : (s.readX rn).toNat % 2 ^ 32 % 2 ^ 64 = (s.readX rn).toNat % 2 ^ 32 := by omega
      rw [hsm, hm]
      omega
    · simp at hl
  · rename_i m shift amount
    split at hl
    · cases hl
    split at hl
    · rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      have e := read32_sound h m l hl
      have hz64 : (0 : BitVec 64).toNat = 0 := rfl
      simp only [State.operand, hz64, Width.trunc, shiftReg, hz, BitVec.shiftLeft_zero, BitVec.toNat_setWidth,
        BitVec.toNat_or, BitVec.toNat_zero, Nat.zero_mod, Nat.zero_or]
      omega
    · split at hl
      · rename_i hc
        obtain ⟨rfl, rfl, ha⟩ := hc
        obtain ⟨l0, hl0, rfl⟩ := Option.map_eq_some_iff.mp hl
        have e := read32_sound h m l0 hl0
        have hz64 : (0 : BitVec 64).toNat = 0 := rfl
        simp only [State.operand, hz64, Width.trunc, shiftReg, hz, BitVec.toNat_setWidth,
          BitVec.toNat_or, Nat.zero_mod, Nat.zero_or, Lin.eval_scale, BitVec.toNat_shiftLeft]
        have key : ∀ z : Nat, z % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = z % 2 ^ 32 := by intro z; omega
        have hy : (s.readX m).toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = (s.readX m).toNat % 2 ^ 32 := by omega
        rw [hy, key, Nat.shiftLeft_eq]
        generalize hX : (s.readX m).toNat = X at e
        generalize hP : 2 ^ amount = P
        have c32 : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := by simp
        rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_emod, c32, Int.mul_emod, e, ← Int.mul_emod]
        rw [Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]
      · split at hl
        · rename_i hc
          obtain ⟨rfl, rfl, ha0, ha⟩ := hc
          split at hl
          · rename_i l0 hx
            split at hl
            · rename_i hb
              have hv := lsrValue_sound h hl
              have r := readX_sound h m l0 hx
              have bb := below_sound h hb
              have hlt := (s.readX m).isLt
              have hx32 : ((s.readX m).toNat : Int) = l0.eval env := by
                unfold Cg at r
                rw [Int.emod_eq_of_lt (by omega) (by unfold W; omega),
                  Int.emod_eq_of_lt (by omega) (by unfold W; omega)] at r
                exact r
              have hsmall : (s.readX m).toNat < 2 ^ 32 := by omega
              have hz64 : (0 : BitVec 64).toNat = 0 := rfl
              simp only [State.operand, hz64, Width.trunc, shiftReg, hz, BitVec.toNat_setWidth,
                BitVec.toNat_or, Nat.zero_mod, Nat.zero_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              rw [← hv]
              generalize hX : (s.readX m).toNat = X at hsmall
              have hq : X / 2 ^ amount ≤ X := Nat.div_le_self _ _
              have h1 : X % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = X := by omega
              rw [h1]
              have h2 : ∀ q, q ≤ X → q % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = q := by intro q hq; omega
              rw [h2 _ hq]
              have hdiv : ((X / 2 ^ amount : Nat) : Int) = (X : Int) / 2 ^ amount := by
                rw [Int.natCast_ediv]; simp
              rw [hdiv]
              have hn : 0 ≤ (X : Int) / 2 ^ amount := Int.ediv_nonneg (by omega) (Int.le_of_lt (Int.pow_pos (by decide)))
              have hl32 : (X : Int) / 2 ^ amount < 2 ^ 32 := by
                have : (X : Int) / 2 ^ amount ≤ X := Int.ediv_le_self _ (by omega)
                omega
              rw [Int.emod_eq_of_lt hn hl32]
            · cases hl
          · cases hl
        · cases hl
  · rename_i m shift amount
    split at hl
    · rename_i hc
      obtain ⟨_, rfl, rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at hl
      subst hl
      simp [State.operand, Width.trunc, shiftReg, Lin.eval_ofConst]
    · cases hl

theorem trackedCmp_add (σ : AState) (env : Env) (w : Width) (rn : Nat) (operand : Operand) (f : Flags)
    (hw : w = .w32 ∨ isImm operand = false) :
    CmpOk env (trackedCmp σ .add w rn operand) f := by
  cases w <;> cases operand <;> simp [isImm] at hw <;> exact cmpOk_none _ _

theorem trackedCmp64add_ok (h : Rel R env σ s) (rn v : Nat) :
    CmpOk env (trackedCmp σ .add .w64 rn (.imm v))
      (addWithCarryW .w64 (Width.w64.trunc (s.readXorSp rn)) (s.operand .w64 (.imm v)) false).2 := by
  simp only [trackedCmp]
  cases hl : σ.readXorSp rn with
  | none => exact cmpOk_none _ _
  | some l =>
    have hx := readXorSp_sound h rn l hl
    refine ⟨(addWithCarryW .w64 (Width.w64.trunc (s.readXorSp rn)) (s.operand .w64 (.imm v)) false).1,
      ?_, by simp [addWithCarryW, addWithCarry]⟩
    unfold Cg W at hx ⊢
    simp only [addWithCarryW, addWithCarry, Width.trunc, State.operand, BitVec.toNat_ofNat,
      Bool.toNat_false, Lin.eval_addConst]
    omega

theorem trackedCmp64_ok (h : Rel R env σ s) (rn : Nat) (operand : Operand) :
    CmpOk env (trackedCmp σ .sub .w64 rn operand)
      (addWithCarry (match operand with
        | .imm _ => s.readXorSp rn
        | .reg .. => s.readX rn) (~~~(s.operand .w64 operand)) true).2 := by
  cases operand with
  | imm v =>
    simp only [trackedCmp]
    cases hl : σ.readXorSp rn with
    | none => exact cmpOk_none _ _
    | some l =>
      exact ⟨s.readXorSp rn, BitVec.ofNat 64 v, readXorSp_sound h rn _ hl,
        by rw [Lin.eval_ofConst]; exact toNat_ofNat v, rfl⟩
  | reg m shift amount =>
    simp only [trackedCmp]
    split
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      split
      · rename_i x y hx hy
        refine ⟨s.readX rn, s.readX m, readX_sound h rn _ hx, readX_sound h m _ hy, ?_⟩
        simp [State.operand, shiftReg, Width.trunc]
      · exact cmpOk_none _ _
    · exact cmpOk_none _ _

theorem testCmp64_ok {v : Option Lin} {x : BitVec 64} (hv : Value env v x) :
    CmpOk env (v.map (Tracked.test .w64)) (logicalFlags .w64 x) := by
  cases v with
  | none => exact cmpOk_none _ _
  | some l => exact ⟨x, hv l rfl, by simp [logicalFlags]⟩

theorem testCmp32_ok {v : Option Lin} {x : BitVec 64} (hv : Low32 env v x) :
    CmpOk env (v.map (Tracked.test .w32)) (logicalFlags .w32 x) := by
  cases v with
  | none => exact cmpOk_none _ _
  | some l =>
    refine ⟨x.setWidth 32, ?_, by simp [logicalFlags]⟩
    have := hv l rfl
    simp only [BitVec.toNat_setWidth]
    omega

theorem subN_flags_z {n : Nat} (A B : BitVec n) :
    (addWithCarry A (~~~B) true).2.z = true ↔ A.toNat = B.toNat := by
  simp only [addWithCarry, decide_eq_true_eq, Bool.toNat_true]
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_not]
  have h0 : (0 : BitVec n).toNat = 0 := by simp
  rw [h0]
  have ha := A.isLt; have hb := B.isLt
  generalize 2 ^ n = M at *
  constructor
  · intro h
    by_cases hab : B.toNat ≤ A.toNat
    · have : A.toNat + (M - 1 - B.toNat) + 1 = (A.toNat - B.toNat) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h
    have : A.toNat + (M - 1 - B.toNat) + 1 = M := by omega
    rw [this, Nat.mod_self]

theorem subN_flags_c {n : Nat} (A B : BitVec n) :
    (addWithCarry A (~~~B) true).2.c = true ↔ B.toNat ≤ A.toNat := by
  simp only [addWithCarry, decide_eq_true_eq, Bool.toNat_true]
  rw [BitVec.toNat_ofNat, BitVec.toNat_not]
  have ha := A.isLt; have hb := B.isLt
  generalize 2 ^ n = M at *
  constructor
  · intro h
    refine Classical.byContradiction fun hab => h (Nat.mod_eq_of_lt (by omega))
  · intro h
    have : A.toNat + (M - 1 - B.toNat) + 1 = (A.toNat - B.toNat) + M := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

theorem subN_flags_signed {n : Nat} (A B : BitVec (n + 1)) (ha : A.toNat < 2 ^ n)
    (hb : B.toNat < 2 ^ n) :
    ((addWithCarry A (~~~B) true).2.n == (addWithCarry A (~~~B) true).2.v) =
      (addWithCarry A (~~~B) true).2.c := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  have hA : A.toInt = A.toNat := by rw [BitVec.toInt_eq_toNat_cond]; simp only [hp]; split <;> omega
  have hnBn : (~~~B).toNat = 2 ^ (n + 1) - 1 - B.toNat := BitVec.toNat_not
  have hnB : (~~~B).toInt = -(B.toNat : Int) - 1 := by
    rw [BitVec.toInt_eq_toNat_cond, hnBn, hp]; split <;> omega
  simp only [addWithCarry, Bool.toNat_true, BitVec.msb_eq_decide]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ne_eq, decide_eq_decide]
  generalize hR : BitVec.ofNat (n + 1) (A.toNat + (~~~B).toNat + 1) = R
  have hRn : R.toNat = (A.toNat + (~~~B).toNat + 1) % 2 ^ (n + 1) := by rw [← hR, BitVec.toNat_ofNat]
  have hRi : R.toInt = if 2 * R.toNat < 2 ^ (n + 1) then (R.toNat : Int) else R.toNat - 2 ^ (n + 1) :=
    BitVec.toInt_eq_toNat_cond R
  rw [hnB, hA]
  simp only [Nat.add_sub_cancel]
  rw [hnBn] at hRn ⊢
  have hpi : (2 : Int) ^ (n + 1) = 2 * ((2 ^ n : Nat) : Int) := by exact_mod_cast hp
  rw [hp] at hRn hRi ⊢
  rw [hpi] at hRi
  have hRlt := R.isLt
  rw [hp] at hRlt
  generalize 2 ^ n = H at *
  have : A.toNat + (2 * H - 1 - B.toNat) + 1 = (A.toNat + 2 * H - B.toNat) := by omega
  rw [this] at hRn ⊢
  by_cases hab : B.toNat ≤ A.toNat
  · have e : (A.toNat + 2 * H - B.toNat) % (2 * H) = A.toNat - B.toNat := by
      rw [show A.toNat + 2 * H - B.toNat = (A.toNat - B.toNat) + 2 * H by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e] at hRn
    rw [hRn] at hRi
    split at hRi <;> omega
  · have e : (A.toNat + 2 * H - B.toNat) % (2 * H) = A.toNat + 2 * H - B.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [e] at hRn
    rw [hRn] at hRi
    split at hRi <;> omega


theorem condFacts_sound (h : Rel R env σ s) {n : Nat} {a b : Lin} {A B : BitVec n}
    (ea : (A.toNat : Int) = a.eval env) (eb : (B.toNat : Int) = b.eval env) (c : Cond)
    (hc : conditionHolds (addWithCarry A (~~~B) true).2 c = true) :
    AllNonneg env (condFacts σ a b c) := by
  have hz := subN_flags_z A B
  have hcz := subN_flags_c A B
  generalize (addWithCarry A (~~~B) true).2 = f at hc hz hcz
  obtain ⟨fn, fz, fc, fv⟩ := f
  simp only at hz hcz
  cases c <;> simp only [conditionHolds] at hc <;> intro l hl <;>
    simp only [condFacts, List.mem_cons, List.not_mem_nil, or_false] at hl
  all_goals first
    | (rcases hl with rfl | rfl <;> simp only [Lin.eval_sub, Lin.eval_addConst] <;>
        cases fz <;> cases fc <;> simp_all <;> omega)
    | (subst hl; simp only [Lin.eval_sub, Lin.eval_addConst]
       cases fz <;> cases fc <;> simp_all <;> omega)
    | skip
  all_goals
    split at hl
    · rename_i he
      have g := entails_sound env he h.facts
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      simp only [Lin.eval_sub, Lin.eval_addConst] at g ⊢
      cases fz <;> simp_all <;> omega
    · split at hl
      · rename_i _ he
        have g := entails_sound env he h.facts
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        simp only [Lin.eval_sub, Lin.eval_addConst] at g ⊢
        cases fz <;> simp_all <;> omega
      · simp at hl

theorem unsigned_cond {c u : Cond} (hu : unsignedAs c = some u) (f : Flags) (hs : (f.n == f.v) = f.c) :
    conditionHolds f c = conditionHolds f u := by
  obtain ⟨fn, fz, fc, fv⟩ := f
  simp only at hs
  cases c <;> simp only [unsignedAs, reduceCtorEq, Option.some.injEq] at hu <;> subst hu <;>
    cases fn <;> cases fv <;> cases fc <;> simp_all [conditionHolds]

theorem toInt_not' {n : Nat} (A : BitVec (n + 1)) : (~~~A).toInt = -A.toInt - 1 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond (x := A), BitVec.toNat_not]
  have := A.isLt
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  generalize 2 ^ (n + 1) = M at *
  generalize A.toNat = a at *
  split <;> split <;> omega

theorem sub_self_flags {n : Nat} (A : BitVec (n + 1)) :
    (addWithCarry A (~~~A) true).2.n = false ∧ (addWithCarry A (~~~A) true).2.v = false := by
  have hsum : A.toNat + (~~~A).toNat + 1 = 2 ^ (n + 1) := by
    rw [BitVec.toNat_not]; have := A.isLt; omega
  have hr : BitVec.ofNat (n + 1) (A.toNat + (~~~A).toNat + (true).toNat) = 0 := by
    simp only [Bool.toNat_true]; rw [hsum]; apply BitVec.eq_of_toNat_eq; simp
  simp only [addWithCarry, hr]
  refine ⟨by simp, ?_⟩
  simp only [Bool.toNat_true, toInt_not']
  simp; omega

theorem strict_ne {n : Nat} {A B : BitVec (n + 1)} {c : Cond} (hcs : c = .lt ∨ c = .gt)
    (hc : conditionHolds (addWithCarry A (~~~B) true).2 c = true) :
    conditionHolds (addWithCarry A (~~~B) true).2 .ne = true := by
  have hz := subN_flags_z A B
  by_cases e : A.toNat = B.toNat
  · have hAB : A = B := BitVec.eq_of_toNat_eq e
    subst hAB
    obtain ⟨hn, hv⟩ := sub_self_flags A
    have hz' := hz.mpr rfl
    generalize (addWithCarry A (~~~A) true).2 = f at hc hn hv hz'
    obtain ⟨fn, fz, fc, fv⟩ := f
    simp only at hn hv hz'
    subst hn hv hz'
    rcases hcs with rfl | rfl <;> simp [conditionHolds] at hc
  · have : (addWithCarry A (~~~B) true).2.z = false := by
      cases hzz : (addWithCarry A (~~~B) true).2.z
      · rfl
      · exact absurd (hz.mp hzz) e
    simp [conditionHolds, this]

theorem subFacts_sound (h : Rel R env σ s) {w : Width} {n : Nat} (hw : halfOf w = 2 ^ n) {a b : Lin}
    {A B : BitVec (n + 1)} (ea : (A.toNat : Int) = a.eval env) (eb : (B.toNat : Int) = b.eval env)
    (c : Cond) (hc : conditionHolds (addWithCarry A (~~~B) true).2 c = true) :
    AllNonneg env (subFacts σ w a b c) := by
  unfold subFacts
  split
  · rename_i u hu
    split
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨a0, a1⟩ := below_sound h hb.1
      obtain ⟨b0, b1⟩ := below_sound h hb.2
      rw [hw] at a1 b1
      have ha : A.toNat < 2 ^ n := by exact_mod_cast (show (A.toNat : Int) < 2 ^ n by omega)
      have hb' : B.toNat < 2 ^ n := by exact_mod_cast (show (B.toNat : Int) < 2 ^ n by omega)
      rw [unsigned_cond hu _ (subN_flags_signed A B ha hb')] at hc
      exact condFacts_sound h ea eb u hc
    · split
      · rename_i hcs
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcs
        exact condFacts_sound h ea eb .ne (strict_ne hcs hc)
      · intro l hl; simp at hl
  · exact condFacts_sound h ea eb c hc

theorem testFacts_sound {m : Nat} {r : Lin} {R : BitVec m} {f : Flags} (er : (R.toNat : Int) = r.eval env)
    (hz : f.z = true ↔ R = 0) (c : Cond) (hc : conditionHolds f c = true) :
    AllNonneg env (testFacts r c) := by
  have hz' : f.z = true ↔ R.toNat = 0 := by
    rw [hz]
    constructor
    · intro e; simp [e]
    · intro e; exact BitVec.eq_of_toNat_eq (by simp [e])
  obtain ⟨fn, fz, fc, fv⟩ := f
  simp only at hz'
  cases c <;> simp only [conditionHolds] at hc <;> intro l hl <;>
    simp only [testFacts, List.mem_cons, List.not_mem_nil, or_false] at hl
  case eq =>
    have h0 := hz'.mp hc
    rcases hl with rfl | rfl
    · omega
    · rw [Lin.eval_scale]; omega
  case ne =>
    have h0 : R.toNat ≠ 0 := fun e => by rw [hz'.mpr e] at hc; simp at hc
    subst hl
    rw [Lin.eval_addConst]; omega

theorem oppositeCond_holds (f : Flags) (c : Cond) (hc : conditionHolds f c = false) :
    conditionHolds f (oppositeCond c) = true := by
  obtain ⟨fn, fz, fc, fv⟩ := f
  cases c <;> cases fz <;> cases fc <;> cases fn <;> cases fv <;> simp_all [conditionHolds, oppositeCond]

theorem branch_facts_of {P : Cond → Prop} {c : Cond} (taken : Bool) {f : Flags}
    (ht : conditionHolds f c = taken) (hp : ∀ c', conditionHolds f c' = true → P c') :
    if taken then P c else P (oppositeCond c) := by
  cases taken
  · exact hp _ (oppositeCond_holds f c ht)
  · exact hp _ ht

theorem cmpBranchFacts_sound (h : Rel R env σ s) (c : Cond) (taken : Bool)
    (ht : conditionHolds s.flags c = taken) :
    AllNonneg env (if taken then (cmpBranchFacts σ c).1 else (cmpBranchFacts σ c).2) := by
  have hcmp := h.cmp
  unfold cmpBranchFacts
  have empty : AllNonneg env (if taken then ([] : List Lin) else []) := by
    cases taken <;> intro l hl <;> simp at hl
  have lift : ∀ (P : Cond → List Lin), (∀ c', conditionHolds s.flags c' = true → AllNonneg env (P c')) →
      AllNonneg env (if taken then P c else P (oppositeCond c)) := by
    intro P hp
    have := branch_facts_of (P := fun c => AllNonneg env (P c)) taken ht hp
    cases taken <;> simpa using this
  rcases hcm : σ.cmp with _ | ⟨w, a, b⟩ | ⟨w, r⟩
  · intro l hl; cases taken <;> simp at hl
  · rw [hcm] at hcmp
    by_cases hr : (σ.inWidth w a && σ.inWidth w b) = true
    · simp only [hr, ite_true]
      apply lift (fun c => subFacts σ w a b c)
      intro c' hc'
      simp only [Bool.and_eq_true] at hr
      obtain ⟨ra, rb⟩ := hr
      cases w with
      | w64 =>
        obtain ⟨A, B, hA, hB, hf⟩ := hcmp
        simp only [AState.inWidth] at ra rb
        have ea := exact_of_range hA (inRange_sound h ra).1 (inRange_sound h ra).2
        have eb := exact_of_range hB (inRange_sound h rb).1 (inRange_sound h rb).2
        rw [hf] at hc'
        exact subFacts_sound (n := 63) h rfl ea eb c' hc'
      | w32 =>
        obtain ⟨A, B, hA, hB, hf⟩ := hcmp
        simp only [AState.inWidth] at ra rb
        obtain ⟨a0, a1⟩ := below_sound h ra
        obtain ⟨b0, b1⟩ := below_sound h rb
        rw [hf] at hc'
        exact subFacts_sound (n := 31) h rfl (by rw [hA]; omega) (by rw [hB]; omega) c' hc'
    · simp only [hr, Bool.false_eq_true, ite_false]
      apply lift (fun c => wrapFacts σ a b c)
      intro c' hc'
      cases c' <;> try (intro l hl; simp [wrapFacts] at hl; done)
      unfold wrapFacts
      by_cases he : entails σ.facts (a.sub b) = true
      · simp only [he, ite_true]
        intro l hl
        simp only [List.mem_singleton] at hl
        subst hl
        have g := entails_sound env he h.facts
        simp only [Lin.eval_sub, Lin.eval_addConst] at g ⊢
        have hne : a.eval env ≠ b.eval env := by
          intro hab
          cases w with
          | w64 =>
            obtain ⟨A, B, hA, hB, hf⟩ := hcmp
            rw [hf] at hc'
            simp only [conditionHolds, Bool.not_eq_true'] at hc'
            have hz : ¬ A.toNat = B.toNat := fun e => by
              have := (subN_flags_z A B).mpr e
              rw [hc'] at this
              cases this
            unfold Cg at hA hB
            have la := toNat_lt A
            have lb := toNat_lt B
            have := W_pos
            rw [hab] at hA
            apply hz
            have e1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) la
            have e2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) lb
            omega
          | w32 =>
            obtain ⟨A, B, hA, hB, hf⟩ := hcmp
            rw [hf] at hc'
            simp only [conditionHolds, Bool.not_eq_true'] at hc'
            have hz : ¬ A.toNat = B.toNat := fun e => by
              have := (subN_flags_z A B).mpr e
              rw [hc'] at this
              cases this
            rw [hab] at hA
            apply hz
            omega
        omega
      · intro l hl; simp [he] at hl
  · rw [hcm] at hcmp
    by_cases hr : σ.inWidth w r = true
    · simp only [hr, ite_true]
      apply lift (fun c => testFacts r c)
      intro c' hc'
      cases w with
      | w64 =>
        obtain ⟨R', hR, hz⟩ := hcmp
        simp only [AState.inWidth] at hr
        have er := exact_of_range hR (inRange_sound h hr).1 (inRange_sound h hr).2
        exact testFacts_sound er hz c' hc'
      | w32 =>
        obtain ⟨R', hR, hz⟩ := hcmp
        simp only [AState.inWidth] at hr
        obtain ⟨r0, r1⟩ := below_sound h hr
        exact testFacts_sound (by rw [hR]; omega) hz c' hc'
    · simp only [hr, Bool.false_eq_true, ite_false]
      intro l hl; cases taken <;> simp at hl

theorem promote_sound (h : Rel R env σ s) : Rel R env σ.promote s := by
  unfold AState.promote
  simp only
  split
  · exact h
  · refine ⟨?_, h.sp, h.slots, h.code, h.data, h.facts, h.cmp, h.bound, h.low, h.cells, h.image⟩
    intro k l hk hl
    simp only at hl
    split at hl
    · rename_i q hq
      simp only [Option.some.injEq] at hl
      subst hl
      have hq1 := List.find?_some hq
      simp only [decide_eq_true_eq] at hq1
      have hmem := List.mem_of_find?_eq_some hq
      rw [List.mem_filterMap] at hmem
      obtain ⟨k', hk', hk'e⟩ := hmem
      split at hk'e
      · rename_i l' c _ hlow hbound
        split at hk'e
        · rename_i hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          simp only [Option.some.injEq] at hk'e
          subst hk'e
          simp only at hq1 ⊢
          subst hq1
          obtain ⟨b0, b1⟩ := below_sound h hb.2
          have hm := h.low k' l' hk hlow
          have hc := h.bound k' c hk hbound
          have hlt : ((s.x k').toNat : Int) < 2 ^ 32 := by omega
          rw [Int.emod_eq_of_lt (by omega) hlt, Int.emod_eq_of_lt b0 (by omega)] at hm
          rw [hm]
          exact Cg.refl _
        · cases hk'e
      · cases hk'e
    · exact h.regs k l hk hl

theorem learn_sound (h : Rel R env σ s) {fs : List Lin} (hfs : AllNonneg env fs) :
    ∃ τ, σ.learn fs = some τ ∧ Rel R env τ s := by
  unfold AState.learn
  split
  · exact ⟨σ, rfl, h⟩
  · have h' := h.assume hfs
    simp only
    split
    · rename_i hr
      unfold AState.refute at hr
      have := entails_sound env hr h'.facts
      simp [Lin.eval_ofConst] at this
    · exact ⟨_, rfl, promote_sound h'⟩

theorem successors_taken {σ τ : AState} {fs : List Lin × List Lin} {target next : Nat}
    (hτ : σ.learn fs.1 = some τ) : (τ, target) ∈ successors σ fs target next := by
  unfold successors
  rw [hτ]
  simp

theorem successors_fall {σ τ : AState} {fs : List Lin × List Lin} {target next : Nat}
    (hτ : σ.learn fs.2 = some τ) : (τ, next) ∈ successors σ fs target next := by
  unfold successors
  rw [hτ]
  simp

theorem branchFacts_sound (h : Rel R env σ s) (nonzero : Bool) (w : Width) (rt : Nat) (taken : Bool)
    (ht : (decide (w.trunc (s.readX rt) = 0) != nonzero) = taken) :
    AllNonneg env (if taken then (branchFacts σ nonzero w rt).1 else (branchFacts σ nonzero w rt).2) := by
  unfold branchFacts
  cases w with
  | w32 =>
    rcases hl : σ.read32 rt with _ | l
    · cases taken <;> intro f hf <;> simp [hl] at hf
    · simp only [hl]
      by_cases hr : σ.below (2 ^ 32) l = true
      · simp only [hr, ite_true]
        have hb := below_sound h hr
        have e := read32_sound h rt l hl
        have e' : ((s.readX rt).toNat : Int) % 2 ^ 32 = l.eval env := by
          rw [e]; exact Int.emod_eq_of_lt hb.1 (by omega)
        have hz : Width.w32.trunc (s.readX rt) = 0 ↔ (s.readX rt).toNat % 2 ^ 32 = 0 := by
          rw [← trunc32_toNat, ← BitVec.toNat_inj]; rfl
        simp only [hz] at ht
        by_cases hzz : (s.readX rt).toNat % 2 ^ 32 = 0 <;> simp only [hzz] at ht <;>
          cases nonzero <;> cases taken <;> simp at ht <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] <;> intro f hf <;>
          simp only [zeroFacts, nonzeroFacts, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
          (rcases hf with rfl | rfl <;> (try simp only [Lin.eval_scale, Lin.eval_addConst]) <;> omega)
      · simp only [hr, Bool.false_eq_true, ite_false]
        cases taken <;> intro f hf <;> simp at hf
  | w64 =>
    rcases hl : σ.readX rt with _ | l
    · cases taken <;> intro f hf <;> simp at hf
    · simp only
      by_cases hr : σ.inRange l = true
      · simp only [hr, ite_true]
        have e := exact_of_range (readX_sound h rt l hl) (inRange_sound h hr).1
          (inRange_sound h hr).2
        have hz : s.readX rt = 0 ↔ (s.readX rt).toNat = 0 := by
          rw [← BitVec.toNat_inj]; rfl
        simp only [Width.trunc, hz] at ht
        by_cases hzz : (s.readX rt).toNat = 0 <;> simp only [hzz] at ht <;>
          cases nonzero <;> cases taken <;> simp at ht <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] <;> intro f hf <;>
          simp only [zeroFacts, nonzeroFacts, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
          (rcases hf with rfl | rfl <;> (try simp only [Lin.eval_scale, Lin.eval_addConst]) <;> omega)
      · simp only [hr, Bool.false_eq_true, ite_false]
        by_cases hn : (entails σ.facts (l.scale (-1)) && entails σ.facts (l.addConst (wordModulus - 1))) = true
        · simp only [hn, ite_true]
          simp only [Bool.and_eq_true] at hn
          have g1 := entails_sound env hn.1 h.facts
          have g2 := entails_sound env hn.2 h.facts
          simp only [Lin.eval_scale, Lin.eval_addConst] at g1 g2
          have hWM : wordModulus = 18446744073709551616 := rfl
          have c := readX_sound h rt l hl
          unfold Cg W at c
          have hlt := toNat_lt (s.readX rt)
          unfold W at hlt
          have hz : s.readX rt = 0 ↔ (s.readX rt).toNat = 0 := by
            rw [← BitVec.toNat_inj]; rfl
          have hiff : (s.readX rt).toNat = 0 ↔ l.eval env = 0 := by omega
          simp only [Width.trunc, hz, hiff] at ht
          by_cases hzz : l.eval env = 0 <;> simp only [hzz] at ht <;>
            cases nonzero <;> cases taken <;> simp at ht <;>
            simp only [ite_true, ite_false, Bool.false_eq_true] <;> intro f hf <;>
            simp only [zeroFacts, negativeFacts, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
            (rcases hf with rfl | rfl <;> (try simp only [Lin.eval_scale, Lin.eval_addConst]) <;> omega)
        · simp only [hn, Bool.false_eq_true, ite_false]
          cases taken <;> intro l hl <;> simp at hl

theorem testBit_of_lt {n b : Nat} (h : n < 2 ^ (b + 1)) : n.testBit b = decide (2 ^ b ≤ n) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  have h2 : n / 2 ^ b < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    rw [Nat.pow_succ] at h
    omega
  by_cases hle : 2 ^ b ≤ n
  · have : 1 ≤ n / 2 ^ b := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    simp only [hle, decide_true]
    have : n / 2 ^ b = 1 := by omega
    simp [this]
  · have : n / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, hle]

theorem testBitFacts_sound (h : Rel R env σ s) (nonzero : Bool) (rt bit : Nat) (taken : Bool)
    (ht : ((s.readX rt).getLsbD bit == nonzero) = taken) :
    AllNonneg env (if taken then (testBitFacts σ nonzero rt bit).1
      else (testBitFacts σ nonzero rt bit).2) := by
  unfold testBitFacts
  rcases hl : σ.readX rt with _ | l
  · cases taken <;> intro f hf <;> simp at hf
  · simp only
    by_cases hr : (σ.inRange l && σ.below (2 ^ (bit + 1)) l) = true
    · simp only [hr, ite_true]
      simp only [Bool.and_eq_true] at hr
      have hrange := inRange_sound h hr.1
      have hb := below_sound h hr.2
      have e := exact_of_range (readX_sound h rt l hl) hrange.1 hrange.2
      have hlt : (s.readX rt).toNat < 2 ^ (bit + 1) := by
        have : ((2 ^ (bit + 1) : Nat) : Int) = 2 ^ (bit + 1) := by push_cast; rfl
        omega
      have hbit := testBit_of_lt hlt
      have hpow : ((2 ^ bit : Nat) : Int) = 2 ^ bit := by push_cast; rfl
      rw [BitVec.getLsbD, hbit] at ht
      by_cases hge : 2 ^ bit ≤ (s.readX rt).toNat <;> simp only [hge, decide_true, decide_false] at ht <;>
        cases nonzero <;> cases taken <;> simp at ht <;>
        simp only [ite_true, ite_false, Bool.false_eq_true] <;> intro f hf <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;> subst hf <;>
        simp only [Lin.eval_scale, Lin.eval_addConst] <;> omega
    · simp only [Bool.not_eq_true] at hr
      simp only [hr, Bool.false_eq_true, ite_false]
      cases taken <;> intro f hf <;> simp at hf

theorem Rel.setBound (h : Rel R env σ s) {k c : Nat} (hv : (s.x k).toNat ≤ c) :
    Rel R env { σ with bound := fun j => if j = k then some c else σ.bound j } s := by
  refine ⟨h.regs, h.sp, h.slots, h.code, h.data, h.facts, h.cmp, ?_, h.low, h.cells, h.image⟩
  intro j c' hj hb
  simp only at hb
  split at hb
  · subst j; cases hb; exact hv
  · exact h.bound j c' hj hb

theorem page_split (rv d : BitVec 64) (o : Int)
    (hv : Cg rv.toNat (Atom.eval ⟨fun _ => 0, fun _ => 0, 0, 0, d, fun _ => 0, []⟩ (.dataPage o) + 0)) :
    Cg (rv + pageOffsetOf (d + BitVec.ofInt 64 o)).toNat
      (Atom.eval ⟨fun _ => 0, fun _ => 0, 0, 0, d, fun _ => 0, []⟩ .dataBase + o) := by
  simp only [Atom.eval, pageBytes] at hv ⊢
  have e1 := toNat_add rv (pageOffsetOf (d + BitVec.ofInt 64 o))
  have e2 : Cg (pageOffsetOf (d + BitVec.ofInt 64 o)).toNat
      (((d + BitVec.ofInt 64 o).toNat % 4096 : Nat) : Int) := toNat_ofNat _
  have e3 : Cg (d + BitVec.ofInt 64 o).toNat (d.toNat + o) :=
    (toNat_add _ _).trans ((Cg.refl _).add (toNat_ofInt o))
  refine (e1.trans (hv.add e2)).trans ?_
  have hsplit : (((d + BitVec.ofInt 64 o).toNat / 4096 * 4096 : Nat) : Int) + 0 +
      (((d + BitVec.ofInt 64 o).toNat % 4096 : Nat) : Int) = (d + BitVec.ofInt 64 o).toNat := by
    omega
  rw [hsplit]
  exact e3

theorem chunks_store_sound {setup : Setup} {env : Env} (hsp : env.sp < W) (addr : Lin) (A : BitVec 64)
    (v : Nat → BitVec 128) :
    ∀ (cs : List Chunk) {σ : AState} {t : State},
      Rel setup.reserve env σ t →
      (∀ c ∈ cs, Foot setup env (addr.addConst c.offset) (A + BitVec.ofNat 64 c.offset) c.width) →
      Rel setup.reserve env
        (cs.foldl (fun σ' c => σ'.afterStore setup (addr.addConst c.offset) c.width none) σ)
        { t with mem := storeChunks v A cs t.mem }
  | [], σ, t, h, _ => h.frame rfl rfl rfl
  | c :: rest, σ, t, h, hfoot => by
    have h1 := store_sound h hsp (hfoot c (List.mem_cons_self ..))
      (Value.ofNone (x := (v c.register >>> c.shift).setWidth 64))
    exact chunks_store_sound hsp addr A v rest h1 (fun c' hc' => hfoot c' (List.mem_cons_of_mem _ hc'))

theorem chunk_address (env : Env) {addr : Lin} {A : BitVec 64} (hA : Cg A.toNat (addr.eval env))
    (off : Nat) : Cg (A + BitVec.ofNat 64 off).toNat ((addr.addConst off).eval env) := by
  rw [Lin.eval_addConst]
  exact (toNat_add _ _).trans (hA.add (toNat_ofNat _))

theorem loadCell_sound (h : Rel R env σ t) (rt : Nat) {addr : Lin} {A : BitVec 64} {bytes : Nat}
    (hA : Cg A.toNat (addr.eval env)) {mem : BitVec 64 → BitVec 8} (hm : t.mem = mem) (w : Width)
    (hw : w = .w64 ∨ bytes ≤ 4) :
    Rel R env (σ.loadCell rt addr bytes) (t.writeX rt (w.trunc (readBytes mem A bytes))) := by
  unfold AState.loadCell
  split
  · rename_i v hv
    unfold AState.cellAt at hv
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hcm := List.mem_of_find?_eq_some hc
    have hcp := List.find?_some hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hcp
    obtain ⟨heqv, hwid⟩ := hcp
    obtain ⟨c0, cW, -, cm⟩ := h.cells c hcm
    have e := Lin.eval_eqv env heqv
    have hAe : (A.toNat : Int) = c.addr.eval env := by
      rw [e]
      exact Cg.eq hA (by omega) (toNat_lt A) (by omega) (by omega)
    have hr := cm A hAe
    rw [hwid] at hr
    have hpos : (0 : Int) < 2 ^ (8 * bytes) := Int.pow_pos (by decide)
    have hlt : ((readBytes t.mem A bytes).toNat : Int) < 2 ^ (8 * bytes) := by
      rw [hr]; exact Int.emod_lt_of_pos _ hpos
    have htr : ((w.trunc (readBytes t.mem A bytes)).toNat : Int) = (readBytes t.mem A bytes).toNat := by
      rcases hw with rfl | hb
      · rfl
      · cases w
        · unfold Width.trunc
          simp only [BitVec.toNat_setWidth]
          have hn : (2 : Nat) ^ (8 * bytes) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
          have : (2 : Int) ^ (8 * bytes) ≤ 2 ^ 32 := by exact_mod_cast hn
          omega
        · rfl
    rw [← hm]
    split
    · rename_i h4
      subst h4
      apply write32_sound h rt
      intro l hl
      cases hl
      rw [htr, hr]
    · apply writeX_sound h rt
      split
      · rename_i hb
        obtain ⟨b0, b1⟩ := below_sound h hb
        apply Value.ofSome
        rw [htr, hr, Int.emod_eq_of_lt b0 (by omega)]
        exact Cg.refl _
      · exact Value.ofNone
  · rw [← hm]
    exact writeX_sound h rt Value.ofNone

theorem readBytes_succ_toNat (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (k : Nat)
    (hlt : (readBytes mem (a + 1) k).toNat < 2 ^ 56) :
    (readBytes mem a (k + 1)).toNat = (mem a).toNat + 256 * (readBytes mem (a + 1) k).toNat := by
  simp only [readBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]
  have h8 := (mem a).isLt
  rw [Nat.mod_eq_of_lt (by omega : (mem a).toNat < 2 ^ 64)]
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.or_comm, show (readBytes mem (a + 1) k).toNat * 2 ^ 8 = 2 ^ 8 * (readBytes mem (a + 1) k).toNat by
    rw [Nat.mul_comm], ← Nat.two_pow_add_eq_or_of_lt h8]
  omega

theorem readBytes_image (mem : BitVec 64 → BitVec 8) (d : BitVec 64) (image : List UInt8)
    (himg : ∀ i < image.length, mem (d + BitVec.ofNat 64 i) = (image.getD i 0).toBitVec) :
    ∀ n off, n ≤ 8 → off + n ≤ image.length →
      (readBytes mem (d + BitVec.ofNat 64 off) n).toNat = imageWord image off n ∧
        imageWord image off n < 2 ^ (8 * n) := by
  intro n
  induction n with
  | zero => intro off _ _; simp [readBytes, imageWord]
  | succ k ih =>
    intro off hk hoff
    have hnext : d + BitVec.ofNat 64 off + 1 = d + BitVec.ofNat 64 (off + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl
    obtain ⟨e, lt⟩ := ih (off + 1) (by omega) (by omega)
    rw [← hnext] at e
    have hp : 2 ^ (8 * k) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [readBytes_succ_toNat mem _ k (by omega), e, himg off (by omega)]
    simp only [imageWord, UInt8.toNat_toBitVec]
    have hb := (image.getD off 0).toNat_lt
    exact ⟨trivial, by rw [hpow]; omega⟩

theorem imageAt_sound {setup : Setup} {env : Env} (henv : env.image = setup.image)
    {mem : BitVec 64 → BitVec 8}
    (himg : ∀ i < env.image.length, mem (env.data + BitVec.ofNat 64 i) = (env.image.getD i 0).toBitVec)
    {addr : Lin} {A : BitVec 64} {bytes : Nat} {v : Lin} (hA : Cg A.toNat (addr.eval env))
    (hv : setup.imageAt addr bytes = some v) (hb : bytes ≤ 8) :
    ((readBytes mem A bytes).toNat : Int) = v.eval env ∧ v.eval env < 2 ^ (8 * bytes) := by
  unfold Setup.imageAt at hv
  split at hv
  · rename_i off hoff
    split at hv
    · rename_i hc
      simp only [Option.some.injEq] at hv
      subst hv
      rw [← henv] at hc
      obtain ⟨h0, hle⟩ := hc
      have eo := Lin.eval_offsetFrom env addr .dataBase off hoff
      simp only [Atom.eval] at eo
      have hAd : A = env.data + BitVec.ofNat 64 off.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold Cg W at hA
        rw [eo] at hA
        have := A.isLt
        have := env.data.isLt
        omega
      obtain ⟨e, lt⟩ := readBytes_image mem env.data env.image himg bytes off.toNat hb (by omega)
      rw [hAd, e, Lin.eval_ofConst, henv]
      refine ⟨rfl, ?_⟩
      rw [← henv]
      exact_mod_cast lt
    · cases hv
  · cases hv

theorem imageLoad_value {setup : Setup} {env : Env} (henv : env.image = setup.image)
    (h : Rel R env σ t) {addr : Lin} {A : BitVec 64} {bytes : Nat} {v : Lin}
    (hA : Cg A.toNat (addr.eval env)) (hv : setup.imageAt addr bytes = some v) (hb : bytes ≤ 8)
    (w : Width) (hw : w = .w64 ∨ bytes ≤ 4) :
    Value env (some v) (w.trunc (readBytes t.mem A bytes)) := by
  obtain ⟨e, lt⟩ := imageAt_sound henv h.image hA hv hb
  have htr : ((w.trunc (readBytes t.mem A bytes)).toNat : Int) = (readBytes t.mem A bytes).toNat := by
    rcases hw with rfl | hb4
    · rfl
    · cases w
      · unfold Width.trunc
        simp only [BitVec.toNat_setWidth]
        have hn : (2 : Nat) ^ (8 * bytes) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
        have : (2 : Int) ^ (8 * bytes) ≤ 2 ^ 32 := by exact_mod_cast hn
        omega
      · rfl
  apply Value.ofSome
  rw [htr, e]
  exact Cg.refl _

theorem step_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {σ : AState} {s : State} (h : Rel setup.reserve (envOf setup.image θ s₀ vs) σ s) {i : Instr} {σ' : AState}
    (hsym : symStep setup i σ = some σ') {s' : State} {acc : List Contract.Access}
    (hexec : exec i s = some (s', acc)) :
    (∀ a ∈ acc, setup.contract.Allows θ (ClamsArm.view s₀) (staticsOf setup θ s₀) a) ∧
      Rel setup.reserve (envOf setup.image θ s₀ vs) σ' s' ∧ s'.pc = s.pc + 1 := by
  cases i with
  | addSub op setFlags w rd rn operand =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    cases w <;> cases operand <;> cases op <;> cases setFlags <;>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec <;>
      obtain ⟨rfl, rfl⟩ := hexec <;>
      refine ⟨by simp, ?_, by simp [State.next]⟩ <;>
      simp only [isImm, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, Bool.true_and, decide_eq_true_eq]
    all_goals first
      | (refine Rel.reflag (writeX_sound h rd (addSub_imm_value h _ rn _)) ?_ ?_ ?_
          (trackedCmp64_ok h rn _) <;> rfl)
      | (refine Rel.reflag (writeX_sound h rd (addSub_reg_value h _ rn _ _ _)) ?_ ?_ ?_
          (trackedCmp64_ok h rn _) <;> rfl)
      | (refine Rel.reflag (writeX_sound h rd (addSub_imm_value h _ rn _)) ?_ ?_ ?_
          (trackedCmp64add_ok h rn _) <;> rfl)
      | (refine Rel.reflag (writeX_sound h rd (addSub_reg_value h _ rn _ _ _)) ?_ ?_ ?_
          (trackedCmp_add σ _ _ rn _ _ (by simp [isImm])) <;> rfl)
      | exact (writeXorSp_sound h rd (addSub_imm_value h _ rn _)).frame rfl rfl rfl
      | exact (writeX_sound h rd (addSub_reg_value h _ rn _ _ _)).frame rfl rfl rfl
      | (refine Rel.reflag (write32_sound h rd (addSub32_value h _ rn _)) ?_ ?_ ?_
          (trackedCmp32_ok h rn _) <;> rfl)
      | (refine Rel.reflag (write32_sound h rd (addSub32_value h _ rn _)) ?_ ?_ ?_
          (trackedCmp_add σ _ _ rn _ _ (by simp)) <;> rfl)
      | exact (write32_sound h rd (addSub32_value h _ rn _)).frame rfl rfl rfl
      | (by_cases hrd : rd = 31
         · subst hrd
           simp only [ite_true]
           exact (writeXorSp_sound h 31 Value.ofNone).frame rfl rfl rfl
         · simp only [hrd, ite_false]
           rw [State.writeXorSp_ne _ hrd]
           exact (write32_sound h rd (addSub32_value h _ rn _)).frame rfl rfl rfl)
  | addSubCarry op setFlags w rd rn rm =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    cases setFlags <;> simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec <;>
      obtain ⟨rfl, rfl⟩ := hexec <;> refine ⟨by simp, ?_, by simp [State.next]⟩ <;>
      simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact (writeX_sound h rd Value.ofNone).frame rfl rfl rfl
    · refine (writeX_sound h rd Value.ofNone).reflag ?_ ?_ ?_ (cmpOk_none _ _) <;> rfl
  | logical op setFlags w rd rn operand =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    cases w <;> cases operand <;> cases setFlags <;>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec <;>
      obtain ⟨rfl, rfl⟩ := hexec <;> refine ⟨by simp, ?_, by simp [State.next]⟩ <;>
      simp only [isImm, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, Bool.true_and, decide_eq_true_eq]
    all_goals first
      | exact (writeXorSp_sound h rd (logical_value h _ _ rn _)).frame rfl rfl rfl
      | exact (writeX_sound h rd (logical_value h _ _ rn _)).frame rfl rfl rfl
      | (refine (writeX_sound h rd (logical_value h _ _ rn _)).reflag ?_ ?_ ?_
          (testCmp64_ok (logical_value h _ _ rn _)) <;> rfl)
      | exact (write32_sound h rd (logical_value32 h _ _ rn _)).frame rfl rfl rfl
      | (refine (write32_sound h rd (logical_value32 h _ _ rn _)).reflag ?_ ?_ ?_
          (testCmp32_ok (logical_value32 h _ _ rn _)) <;> rfl)
      | (by_cases hrd : rd = 31
         · subst hrd
           simp only [ite_true]
           exact (writeXorSp_sound h 31 Value.ofNone).frame rfl rfl rfl
         · simp only [hrd, ite_false]
           rw [State.writeXorSp_ne _ hrd]
           exact (write32_sound h rd (logical_value32 h _ _ rn _)).frame rfl rfl rfl)
  | movz w rd value =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, ?_, by simp [State.next]⟩
    cases w
    · refine (writeX_sound h rd (Value.ofSome ?_)).frame rfl rfl rfl
      rw [Lin.eval_ofConst]
      unfold Width.trunc
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      unfold Cg W
      omega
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
    refine ⟨by simp, ?_, by simp [State.next]⟩
    have base := (writeX_sound h rd (Value.ofNone (x := w.trunc
      (if conditionHolds s.flags cond = true then w.trunc (s.readX rn)
      else
        match op with
        | CondSelOp.csel => w.trunc (s.readX rm)
        | CondSelOp.csinc => w.trunc (s.readX rm) + 1
        | CondSelOp.csinv => ~~~w.trunc (s.readX rm)
        | CondSelOp.csneg => 0 - w.trunc (s.readX rm))))).next
    split
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, hrd⟩ := hc
      refine base.setBound ?_
      have hne : rd ≠ 31 := by omega
      simp only [State.next, State.writeX, State.readX, hne, ite_false, ite_true]
      cases w <;> split <;> decide
    · exact base
  | condCmp negated w rn operand nzcv cond =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, ?_, rfl⟩
    refine (h.reflag ?_ ?_ ?_ (cmpOk_none _ _)).next <;> rfl
  | mulAdd subtract w rd rn rm ra =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | vecLoad regs bytes a =>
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
        have hA := hval addr haddr
        simp only [exec] at hexec
        split at hexec
        · cases hexec
        · simp only [Option.some.injEq, Prod.mk.injEq] at hexec
          obtain ⟨rfl, rfl⟩ := hexec
          refine ⟨?_, Rel.next (Rel.frame (u := { s.applyWriteback a (s.effective a) with
            v := loadVecs s.v s.mem (s.effective a).address bytes regs.zipIdx }) hrel rfl rfl rfl),
            by simp [State.next]⟩
          intro x hx
          simp only [chunkAccesses, List.mem_map] at hx
          obtain ⟨c, hcm, rfl⟩ := hx
          exact (access_sound ctx h hrel (chunk_address _ hA c.offset)
            (List.all_eq_true.mp hc c hcm)).1
      · cases hsym
  | vecStore regs bytes a =>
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
        have hA := hval addr haddr
        simp only [exec] at hexec
        split at hexec
        · cases hexec
        · simp only [Option.some.injEq, Prod.mk.injEq] at hexec
          obtain ⟨rfl, rfl⟩ := hexec
          have hok := fun c hcm => access_sound ctx h hrel (chunk_address _ hA c.offset)
            (List.all_eq_true.mp hc c hcm)
          refine ⟨?_, ?_, by simp [State.next]⟩
          · intro x hx
            simp only [chunkAccesses, List.mem_map] at hx
            obtain ⟨c, hcm, rfl⟩ := hx
            exact (hok c hcm).1
          · have hfeet : ∀ c ∈ vecChunks regs bytes, Foot setup (envOf setup.image θ s₀ vs)
                (addr.addConst c.offset) ((s.effective a).address + BitVec.ofNat 64 c.offset) c.width :=
              fun c hcm => (hok c hcm).2.2 rfl
            have hs := chunks_store_sound (setup := setup) (env := envOf setup.image θ s₀ vs) (toNat_lt s₀.sp) addr
              (s.effective a).address s.v (vecChunks regs bytes)
              (σ := σ.applyWriteback a (σ.effective a)) (t := s.applyWriteback a (s.effective a))
              hrel hfeet
            rw [applyWriteback_mem] at hs
            exact hs.next
      · cases hsym
  | vecLoadElems zero cs a =>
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
        have hA := hval addr haddr
        simp only [exec] at hexec
        split at hexec
        · cases hexec
        · simp only [Option.some.injEq, Prod.mk.injEq] at hexec
          obtain ⟨rfl, rfl⟩ := hexec
          refine ⟨?_, Rel.next (Rel.frame (u := { s.applyWriteback a (s.effective a) with
            v := loadElems s.v s.mem (s.effective a).address zero cs }) hrel rfl rfl rfl),
            by simp [State.next]⟩
          intro x hx
          simp only [chunkAccesses, List.mem_map] at hx
          obtain ⟨c, hcm, rfl⟩ := hx
          exact (access_sound ctx h hrel (chunk_address _ hA c.offset)
            (List.all_eq_true.mp hc c hcm)).1
      · cases hsym
  | vecStoreElems cs a =>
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
        have hA := hval addr haddr
        simp only [exec] at hexec
        split at hexec
        · cases hexec
        · simp only [Option.some.injEq, Prod.mk.injEq] at hexec
          obtain ⟨rfl, rfl⟩ := hexec
          have hok := fun c hcm => access_sound ctx h hrel (chunk_address _ hA c.offset)
            (List.all_eq_true.mp hc c hcm)
          refine ⟨?_, ?_, by simp [State.next]⟩
          · intro x hx
            simp only [chunkAccesses, List.mem_map] at hx
            obtain ⟨c, hcm, rfl⟩ := hx
            exact (hok c hcm).1
          · have hfeet : ∀ c ∈ cs, Foot setup (envOf setup.image θ s₀ vs)
                (addr.addConst c.offset) ((s.effective a).address + BitVec.ofNat 64 c.offset) c.width :=
              fun c hcm => (hok c hcm).2.2 rfl
            have hs := chunks_store_sound (setup := setup) (env := envOf setup.image θ s₀ vs) (toNat_lt s₀.sp) addr
              (s.effective a).address s.v (cs)
              (σ := σ.applyWriteback a (σ.effective a)) (t := s.applyWriteback a (s.effective a))
              hrel hfeet
            rw [applyWriteback_mem] at hs
            exact hs.next
      · cases hsym
  | addSpReg rd rm amount =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeXorSp_sound h rd
      (Value.add (readXorSp_sound h 31) (offset_sound h _))).next, by simp [State.next]⟩
  | subSpReg rd rm amount =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeXorSp_sound h rd
      (Value.sub (readXorSp_sound h 31) (offset_sound h _))).next, by simp [State.next]⟩
  | vecCompute text => cases hexec
  | vecToGpr rd text => cases hexec
  | sysRead rd text => cases hexec
  | mulHigh signed rd rn rm =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, (writeX_sound h rd Value.ofNone).frame rfl rfl rfl, by simp [State.next]⟩
  | reverseBytes container w rd rn | reverseBits w rd rn | countLeadingZeros w rd rn =>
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
  | call _ => simp [symStep] at hsym
  | unknown _ => simp [symStep] at hsym
  | adrp rd offset =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, (writeX_sound h rd (Value.ofSome ?_)).frame rfl rfl rfl, by simp [State.next]⟩
    rw [Lin.eval_atom, h.data]
    exact toNat_ofNat _
  | adr rd offset =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, (writeX_sound h rd (Value.ofSome ?_)).frame rfl rfl rfl, by simp [State.next]⟩
    rw [Lin.eval_atomPlus, h.data]
    exact (toNat_add _ _).trans ((Cg.refl _).add (toNat_ofInt offset))
  | addPageOffset rd rn offset =>
    simp only [symStep, Option.some.injEq] at hsym
    subst hsym
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, (writeXorSp_sound h rd ?_).frame rfl rfl rfl, by simp [State.next]⟩
    intro l hl
    unfold pageTarget at hl
    split at hl
    · rename_i l0 hl0
      split at hl
      · rename_i hoff
        simp only [Option.some.injEq] at hl
        subst hl
        have hv := readXorSp_sound h rn l0 hl0
        rw [Lin.eval_offsetFrom _ l0 _ 0 hoff] at hv
        rw [Lin.eval_atomPlus]
        rw [h.data]
        exact page_split _ _ _ hv
      · cases hl
    · cases hl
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
        obtain ⟨hallow, hfoot, -⟩ := access_sound ctx h hrel (hval addr haddr) hok
        simp only [exec, hwb, Bool.false_eq_true, ite_false, Option.some.injEq,
          Prod.mk.injEq] at hexec
        obtain ⟨rfl, rfl⟩ := hexec
        refine ⟨?_, ?_, by simp [State.next]⟩
        · intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          exact hallow
        · have hA := hval addr haddr
          have hm := applyWriteback_mem s a
          cases signed <;> cases w <;> simp only
          · by_cases hb : bytes ≤ 4
            · simp only [hb, ite_true]
              split
              · rename_i v hv
                exact (writeX_sound hrel rt (imageLoad_value rfl h hA hv (by omega) .w32 (Or.inr hb))).next
              · exact (loadCell_sound hrel rt hA hm .w32 (Or.inr hb)).next
            · simp only [hb, ite_false]
              exact (writeX_sound hrel rt Value.ofNone).next
          · split
            · rename_i v _ hv
              split
              · rename_i hb
                exact (writeX_sound hrel rt (imageLoad_value rfl h hA hv hb .w64 (Or.inl rfl))).next
              · exact (writeX_sound hrel rt Value.ofNone).next
            · rename_i v _ hv
              exact (writeX_sound hrel rt (by rw [← hv]; exact loaded_sound h hfoot)).next
            · exact (loadCell_sound hrel rt hA hm .w64 (Or.inl rfl)).next
          · exact (writeX_sound hrel rt Value.ofNone).next
          · exact (writeX_sound hrel rt Value.ofNone).next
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
        obtain ⟨hallow, -, hfoot⟩ := access_sound ctx h hrel (hval addr haddr) hok
        simp only [exec, hwb, Bool.false_eq_true, ite_false, Option.some.injEq,
          Prod.mk.injEq] at hexec
        obtain ⟨rfl, rfl⟩ := hexec
        refine ⟨?_, ?_, by simp [State.next]⟩
        · intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          exact hallow
        · have hs := store_sound hrel (toNat_lt s₀.sp) (hfoot rfl) (readX_sound h rt)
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
            ((addr.addConst w.bytes).eval (envOf setup.image θ s₀ vs)) := by
          rw [Lin.eval_addConst]
          exact (toNat_add _ _).trans (hA.add (toNat_ofNat _))
        obtain ⟨hallow1, hfoot1, -⟩ := access_sound ctx h hrel hA hok1
        obtain ⟨hallow2, hfoot2, -⟩ := access_sound ctx h hrel hA2 hok2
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
            ((addr.addConst w.bytes).eval (envOf setup.image θ s₀ vs)) := by
          rw [Lin.eval_addConst]
          exact (toNat_add _ _).trans (hA.add (toNat_ofNat _))
        obtain ⟨hallow1, -, hfoot1⟩ := access_sound ctx h hrel hA hok1
        obtain ⟨hallow2, -, hfoot2⟩ := access_sound ctx h hrel hA2 hok2
        simp only [exec, hwb1, hwb2, Bool.or_false, Bool.false_eq_true, ite_false,
          Option.some.injEq, Prod.mk.injEq] at hexec
        obtain ⟨rfl, rfl⟩ := hexec
        refine ⟨?_, ?_, by simp [State.next]⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hallow1
          · exact hallow2
        · have hs1 := store_sound hrel (toNat_lt s₀.sp) (hfoot1 rfl) (readX_sound h rt)
          have hs2 := store_sound hs1 (toNat_lt s₀.sp) (hfoot2 rfl) (readX_sound h rt2)
          rw [applyWriteback_mem] at hs2
          exact hs2.next
      · cases hsym

theorem astep_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {σ : AState} {s : State} (h : Rel setup.reserve (envOf setup.image θ s₀ vs) σ s) {i : Instr}
    {next : List (AState × Nat)} (hast : astep setup i σ s.pc = some next) {s' : State}
    {acc : List Contract.Access} (hexec : exec i s = some (s', acc)) :
    (∀ a ∈ acc, setup.contract.Allows θ (ClamsArm.view s₀) (staticsOf setup θ s₀) a) ∧
      ∃ q ∈ next, q.2 = s'.pc ∧ Rel setup.reserve (envOf setup.image θ s₀ vs) q.1 s' := by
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
    · rename_i hc
      obtain ⟨τ, hτ, hrel⟩ := learn_sound h (by simpa using cmpBranchFacts_sound h c true hc)
      exact ⟨_, successors_taken hτ, rfl, hrel.frame rfl rfl rfl⟩
    · rename_i hc
      obtain ⟨τ, hτ, hrel⟩ := learn_sound h
        (by simpa using cmpBranchFacts_sound h c false (by simpa using hc))
      exact ⟨_, successors_fall hτ, rfl, hrel.frame rfl rfl rfl⟩
  | compareBranch nz w rt t =>
    simp only [astep, Option.some.injEq] at hast
    subst hast
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, ?_⟩
    split
    · rename_i hc
      obtain ⟨τ, hτ, hrel⟩ := learn_sound h (by simpa using branchFacts_sound h nz w rt true hc)
      exact ⟨_, successors_taken hτ, rfl, hrel.frame rfl rfl rfl⟩
    · rename_i hc
      obtain ⟨τ, hτ, hrel⟩ := learn_sound h
        (by simpa using branchFacts_sound h nz w rt false (by simpa using hc))
      exact ⟨_, successors_fall hτ, rfl, hrel.frame rfl rfl rfl⟩
  | testBranch nz rt bit t =>
    simp only [astep, Option.some.injEq] at hast
    subst hast
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, ?_⟩
    split
    · rename_i hc
      obtain ⟨τ, hτ, hrel⟩ := learn_sound h (by simpa using testBitFacts_sound h nz rt bit true hc)
      exact ⟨_, successors_taken hτ, rfl, hrel.frame rfl rfl rfl⟩
    · rename_i hc
      obtain ⟨τ, hτ, hrel⟩ := learn_sound h
        (by simpa using testBitFacts_sound h nz rt bit false (by simpa using hc))
      exact ⟨_, successors_fall hτ, rfl, hrel.frame rfl rfl rfl⟩
  | logical op sf w rd rn operand =>
    by_cases hsplit : ∃ mask, op = .and ∧ sf = false ∧ w = .w64 ∧ operand = .imm mask ∧
        (((symLogical σ .and false .w64 rn (.imm mask)).isNone || singleBit mask) && rd != 31 && decide (mask < 256) &&
          decide ((maskValues mask).length ≤ 16)) = true
    · obtain ⟨mask, rfl, rfl, rfl, rfl, hc⟩ := hsplit
      simp only [astep, hc, ite_true, Option.some.injEq] at hast
      subst hast
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨_, hrd⟩, hm⟩, _⟩ := hc
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      refine ⟨by simp, ?_⟩
      have hlt : mask < 2 ^ 64 := by omega
      have hval : (s.readX rn &&& BitVec.ofNat 64 mask).toNat =
          (s.readX rn).toNat &&& mask := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hmem : (s.readX rn).toNat &&& mask ∈ maskValues mask := by
        unfold maskValues
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨Nat.lt_succ_of_le Nat.and_le_right, by rw [Nat.and_assoc, Nat.and_self]⟩
      refine ⟨((σ.writeX rd (some (Lin.ofConst (((s.readX rn).toNat &&& mask : Nat) : Int)))).assume
        (bitFacts σ rn mask ((s.readX rn).toNat &&& mask)), s.pc + 1), List.mem_map.mpr ⟨_, hmem, rfl⟩,
        by simp [State.next], ?_⟩
      simp only [State.writeXorSp_ne _ hrd]
      refine ((writeX_sound h rd (Value.ofSome ?_)).assume (bitFacts_sound h rn mask)).next
      unfold Width.trunc State.operand
      simp only [Width.trunc, hval, Lin.eval_ofConst]
      exact Cg.refl _
    · have hast' : (symStep setup (.logical op sf w rd rn operand) σ).map
          (fun σ' => [(σ', s.pc + 1)]) = some next := by
        cases op <;> cases sf <;> cases w <;> cases operand <;> simp only [astep] at hast <;>
          first
            | exact hast
            | (rename_i mask
               rw [if_neg (fun hc => hsplit ⟨mask, rfl, rfl, rfl, rfl, hc⟩)] at hast
               exact hast)
      rcases Option.map_eq_some_iff.mp hast' with ⟨σ', hsym, rfl⟩
      obtain ⟨hal, hrel, hpc⟩ := step_sound ctx h hsym hexec
      exact ⟨hal, (σ', s.pc + 1), by simp, hpc.symm, hrel⟩
  | condSel op w rd rn rm c =>
    by_cases hsplit : op = .csel ∧ w = .w64 ∧
        ((cmpBranchFacts σ c).1.isEmpty || (cmpBranchFacts σ c).2.isEmpty) = false
    · obtain ⟨rfl, rfl, hne⟩ := hsplit
      simp only [astep, hne, Bool.false_eq_true, ite_false, Option.some.injEq] at hast
      subst hast
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      refine ⟨by simp, ?_⟩
      have htrunc : ∀ x : BitVec 64, Width.w64.trunc x = x := fun x => by simp [Width.trunc]
      simp only [htrunc]
      split
      · rename_i hc
        obtain ⟨τ, hτ, hrel⟩ := learn_sound h (by simpa using cmpBranchFacts_sound h c true hc)
        refine ⟨(τ.writeX rd (τ.readX rn), s.pc + 1), List.mem_map.mpr ⟨(τ, rn),
          successors_taken hτ, rfl⟩, by simp [State.next], ?_⟩
        exact (writeX_sound hrel rd (readX_sound hrel rn)).next
      · rename_i hc
        obtain ⟨τ, hτ, hrel⟩ := learn_sound h
          (by simpa using cmpBranchFacts_sound h c false (by simpa using hc))
        refine ⟨(τ.writeX rd (τ.readX rm), s.pc + 1), List.mem_map.mpr ⟨(τ, rm),
          successors_fall hτ, rfl⟩, by simp [State.next], ?_⟩
        exact (writeX_sound hrel rd (readX_sound hrel rm)).next
    · have hast' : (symStep setup (.condSel op w rd rn rm c) σ).map
          (fun σ' => [(σ', s.pc + 1)]) = some next := by
        rcases op <;> rcases w
        all_goals first
          | (simp only [astep] at hast; exact hast)
          | (have hcond : ((cmpBranchFacts σ c).1.isEmpty ||
                (cmpBranchFacts σ c).2.isEmpty) = true := by
               simp only [true_and, Bool.or_eq_false_iff, List.isEmpty_eq_false_iff,
                 not_and, Bool.or_eq_true, List.isEmpty_iff] at hsplit ⊢
               by_cases h1 : (cmpBranchFacts σ c).1 = [] <;> simp_all
             simp only [astep, hcond, ite_true] at hast
             exact hast)
      rcases Option.map_eq_some_iff.mp hast' with ⟨σ', hsym, rfl⟩
      obtain ⟨hal, hrel, hpc⟩ := step_sound ctx h hsym hexec
      exact ⟨hal, (σ', s.pc + 1), by simp, hpc.symm, hrel⟩
  | ret => simp [astep, symStep] at hast
  | call t =>
    simp only [astep, Option.some.injEq] at hast
    subst hast
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    refine ⟨by simp, _, List.mem_singleton_self _, rfl, ?_⟩
    refine (writeX_sound h 30 (Value.ofSome ?_)).frame rfl rfl rfl
    rw [Lin.eval_atomPlus]
    simp only [Atom.eval, State.returnAddress, ← h.code]
    refine (toNat_add _ _).trans ((Cg.refl _).add ?_)
    refine (toNat_ofNat _).trans ?_
    unfold Cg
    push_cast
    rfl
  | _ =>
    simp only [astep] at hast
    rcases Option.map_eq_some_iff.mp hast with ⟨σ', hsym, rfl⟩
    obtain ⟨hal, hrel, hpc⟩ := step_sound ctx h hsym hexec
    exact ⟨hal, (σ', s.pc + 1), by simp, hpc.symm, hrel⟩

theorem agrees_sound {inst : List Lin} {l : Lin} {m : Option Lin} (hag : agrees inst l m = true)
    {x : Int} (hx : ∀ m', m = some m' → Cg x (m'.eval env)) :
    Cg x (l.eval (env.instantiate inst)) := by
  cases hl : l.subst inst with
  | none => simp [agrees, hl] at hag
  | some l' =>
    cases m with
    | none => simp [agrees, hl] at hag
    | some m' =>
      simp only [agrees, hl] at hag
      have e1 := Lin.eval_subst env hl
      have e2 := Lin.eval_eqv env hag
      rw [← e1, e2]
      exact hx m' rfl

theorem agreesIn_eval {facts inst : List Lin} {l : Lin} {m : Option Lin}
    (hag : agreesIn facts inst l m = true) (hf : AllNonneg env facts) :
    ∃ m', m = some m' ∧ l.eval (env.instantiate inst) = m'.eval env := by
  cases hl : l.subst inst with
  | none => simp [agreesIn, hl] at hag
  | some l' =>
    cases m with
    | none => simp [agreesIn, hl] at hag
    | some m' =>
      refine ⟨m', rfl, ?_⟩
      rw [← Lin.eval_subst env hl]
      simp only [agreesIn, hl, Bool.or_eq_true, Bool.and_eq_true] at hag
      rcases hag with he | ⟨h1, h2⟩
      · exact Lin.eval_eqv env he
      · have a := entails_sound env h1 hf
        have b := entails_sound env h2 hf
        rw [Lin.eval_sub] at a b
        omega

theorem agreesIn_sound {facts inst : List Lin} {l : Lin} {m : Option Lin}
    (hag : agreesIn facts inst l m = true) (hf : AllNonneg env facts)
    {x : Int} (hx : ∀ m', m = some m' → Cg x (m'.eval env)) :
    Cg x (l.eval (env.instantiate inst)) := by
  obtain ⟨m', rfl, e⟩ := agreesIn_eval hag hf
  rw [e]
  exact hx m' rfl

theorem cmpAgrees_sound {env : Env} {inst : List Lin} {current t : Option Tracked} {f : Flags}
    (hag : cmpAgrees inst current t = true) (hok : CmpOk env current f) :
    CmpOk (env.instantiate inst) t f := by
  rcases t with _ | ⟨w, a, b⟩ | ⟨w, r⟩
  · exact cmpOk_none _ _
  · rcases ha : a.subst inst with _ | a' <;> rcases hb : b.subst inst with _ | b' <;>
      rcases current with _ | ⟨w', x, y⟩ | ⟨w', x⟩ <;>
      simp only [cmpAgrees, ha, hb, Bool.false_eq_true] at hag
    simp only [Bool.and_eq_true, beq_iff_eq] at hag
    obtain ⟨⟨rfl, hx⟩, hy⟩ := hag
    have ea := (Lin.eval_subst env ha).symm.trans (Lin.eval_eqv env hx)
    have eb := (Lin.eval_subst env hb).symm.trans (Lin.eval_eqv env hy)
    cases w <;> simp only [CmpOk] at hok ⊢ <;> rw [ea, eb] <;> exact hok
  · rcases hr : r.subst inst with _ | r' <;>
      rcases current with _ | ⟨w', x, y⟩ | ⟨w', x⟩ <;>
      simp only [cmpAgrees, hr, Bool.false_eq_true] at hag
    simp only [Bool.and_eq_true, beq_iff_eq] at hag
    obtain ⟨rfl, hx⟩ := hag
    have er := (Lin.eval_subst env hr).symm.trans (Lin.eval_eqv env hx)
    cases w <;> simp only [CmpOk] at hok ⊢ <;> rw [er] <;> exact hok

theorem subsumes_sound {R : Nat} (h : Rel R env σ s) {inv : Inv}
    (hsub : subsumes σ inv = true) : ∃ inst, Rel R (env.instantiate inst) inv.toState s := by
  unfold subsumes at hsub
  split at hsub
  · cases hsub
  rename_i inst _
  refine ⟨inst, ?_⟩
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hsub
  obtain ⟨⟨⟨⟨⟨⟨hregs, hsp⟩, hslots⟩, hfacts⟩, hlows⟩, hcells⟩, hcmp⟩ := hsub
  refine ⟨?_, ?_, ?_, h.code, h.data, ?_, cmpAgrees_sound hcmp h.cmp, ?_, ?_, ?_, h.image⟩
  · intro k l hk hl
    have := hregs k hk
    rw [hl] at this
    exact agreesIn_sound this h.facts (fun m' hm' => h.regs k m' hk hm')
  · intro l hl
    simp only [Inv.toState] at hl
    rw [hl] at hsp
    exact agreesIn_sound hsp h.facts (fun m' hm' => h.sp m' hm')
  · intro o l hmem
    simp only [Inv.toState] at hmem
    have := hslots (o, l) hmem
    simp only at this
    split at this
    · rename_i l' hl'
      obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp this
      simp only [Bool.and_eq_true, beq_iff_eq] at hqe
      obtain ⟨ho, heqv⟩ := hqe
      have hs := h.slots q.1 q.2 hq
      rw [ho] at hs
      refine ⟨hs.1, hs.2.1, fun a ha => ?_⟩
      have e1 := Lin.eval_subst env hl'
      have e2 := Lin.eval_eqv env heqv
      rw [← e1, e2]
      exact hs.2.2 a ha
    · cases this
  · intro f hf
    simp only [Inv.toState] at hf
    have := hfacts f hf
    split at this
    · rename_i f' hf'
      rw [← Lin.eval_subst env hf']
      exact entails_sound env this h.facts
    · cases this
  · intro k c _ hb
    simp [Inv.toState] at hb
  · intro k l hk hl
    simp only [Inv.toState, Option.map_eq_some_iff] at hl
    obtain ⟨q, hq, rfl⟩ := hl
    have hq1 := List.find?_some hq
    simp only [decide_eq_true_eq] at hq1
    have := hlows q (List.mem_of_find?_eq_some hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨_, hag⟩ := this
    rw [hq1] at hag
    obtain ⟨m, hm, e⟩ := agreesIn_eval hag h.facts
    rw [e]
    have r := read32_sound h k m hm
    have hx : s.readX k = s.x k := by simp [State.readX, show k ≠ 31 by omega]
    rw [hx] at r
    exact r
  · intro c hc
    simp only [Inv.toState] at hc
    have := hcells c hc
    split at this
    · rename_i a v ha hv
      obtain ⟨d, hd, hde⟩ := List.any_eq_true.mp this
      simp only [Bool.and_eq_true, beq_iff_eq] at hde
      obtain ⟨⟨hw, haddr⟩, hval⟩ := hde
      have hok := h.cells d hd
      have ea : d.addr.eval env = c.addr.eval (env.instantiate inst) :=
        (Lin.eval_eqv env haddr).trans (Lin.eval_subst env ha)
      have ev : d.value.eval env = c.value.eval (env.instantiate inst) :=
        (Lin.eval_eqv env hval).trans (Lin.eval_subst env hv)
      have hsp : (env.instantiate inst).sp = env.sp := rfl
      unfold CellOk at hok ⊢
      rw [hw, ea, ev] at hok
      rw [hsp]
      exact hok
    · cases this

def Live (setup : Setup) (p : Program) (cuts : List (Nat × Inv)) (θ : Valuation) (s₀ s : State) :
    Prop :=
  ∃ vs f b σ, walk setup p cuts f b σ s.pc = true ∧ Rel setup.reserve (envOf setup.image θ s₀ vs) σ s

def Good (setup : Setup) (p : Program) (cuts : List (Nat × Inv)) (θ : Valuation) (s₀ s : State) :
    Prop :=
  Live setup p cuts θ s₀ s ∨ p[s.pc]? = none

def CutsOk (setup : Setup) (p : Program) (cuts : List (Nat × Inv)) : Prop :=
  ∀ q ∈ cuts, walk setup p cuts (walkFuel p) true q.2.toState q.1 = true

theorem good_start {setup : Setup} {p : Program} {cuts : List (Nat × Inv)} {θ : Valuation}
    {s₀ : State} (hcuts : CutsOk setup p cuts) (hg : Live setup p cuts θ s₀ s) :
    ∃ vs f σ, walk setup p cuts (f + 1) true σ s.pc = true ∧
      Rel setup.reserve (envOf setup.image θ s₀ vs) σ s := by
  obtain ⟨vs, f, b, σ, hw, hrel⟩ := hg
  cases f with
  | zero => simp [walk] at hw
  | succ f =>
    cases b with
    | true => exact ⟨vs, f, σ, hw, hrel⟩
    | false =>
      cases hc : cutsAt cuts s.pc with
      | cons inv rest =>
        simp only [walk, Bool.false_eq_true, ite_false, hc] at hw
        obtain ⟨inv', hmem, hsub⟩ := List.any_eq_true.mp hw
        rw [← hc] at hmem
        unfold cutsAt at hmem
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
        have hq1 := (List.mem_filter.mp hq).2
        simp only [decide_eq_true_eq] at hq1
        have := hcuts q (List.mem_filter.mp hq).1
        rw [hq1] at this
        obtain ⟨inst, hinst⟩ := subsumes_sound hrel hsub
        exact ⟨_, 4 * p.size, q.2.toState, this, hinst⟩
      | nil =>
        refine ⟨vs, f, σ, ?_, hrel⟩
        have e : walk setup p cuts (f + 1) true σ s.pc = walk setup p cuts (f + 1) false σ s.pc := by
          simp only [walk, Bool.false_eq_true, ite_true, ite_false, hc]
        rw [e]
        exact hw

theorem walk_unfold {setup : Setup} {p : Program} {cuts : List (Nat × Inv)} {f : Nat} {σ : AState}
    {pc : Nat} {i : Instr} (hi : p[pc]? = some i) (hw : walk setup p cuts (f + 1) true σ pc = true) :
    (i = .ret ∧ ∃ k, returnPc p σ = some k ∧ walk setup p cuts f false σ k = true) ∨
    (i = .ret ∧ returnPc p σ = none ∧ returnsToCaller σ = true ∧ returnsOk setup σ = true) ∨
      (i ≠ .ret ∧ ∃ next, astep setup i σ pc = some next ∧
        ∀ q ∈ next, walk setup p cuts f false q.1 q.2 = true) := by
  simp only [walk, ite_true, hi] at hw
  by_cases hr : i = .ret
  · subst hr
    simp only [ite_true] at hw
    cases hk : returnPc p σ with
    | some k => rw [hk] at hw; exact Or.inl ⟨rfl, k, rfl, hw⟩
    | none =>
      rw [hk] at hw
      simp only [Bool.and_eq_true] at hw
      exact Or.inr (Or.inl ⟨rfl, rfl, hw.1, hw.2⟩)
  · right; right
    simp only [hr, ite_false] at hw
    refine ⟨hr, ?_⟩
    split at hw
    · cases hw
    · rename_i next hnext
      exact ⟨next, hnext, fun q hq => (List.all_eq_true.mp hw) q hq⟩

theorem readX_30 (s : State) : s.readX 30 = s.x 30 := by
  simp [State.readX]

theorem returnPc_sound {R : Nat} {p : Program} (h : Rel R env σ s) {k : Nat}
    (hk : returnPc p σ = some k) : codeIndex s.codeBase (s.x 30) = some k ∧ k < p.size := by
  unfold returnPc at hk
  split at hk
  · rename_i l hl
    split at hk
    · rename_i c hc
      split at hk
      · rename_i hcond
        simp only [Option.some.injEq] at hk
        subst hk
        obtain ⟨h0, hcW, h4, hlt⟩ := hcond
        have hv := readX_sound h 30 l hl
        rw [Lin.eval_offsetFrom _ l _ c hc, readX_30] at hv
        simp only [Atom.eval, ← h.code] at hv
        have hWM : wordModulus = 18446744073709551616 := rfl
        have hW : W = 18446744073709551616 := rfl
        rw [hWM] at hcW
        unfold Cg at hv
        rw [hW] at hv
        have hx := (s.x 30).isLt
        have hb := s.codeBase.isLt
        have hoff : (s.x 30 - s.codeBase).toNat = c.toNat := by
          rw [BitVec.toNat_sub]
          simp only [Nat.reducePow] at hx hb ⊢
          omega
        unfold codeIndex
        simp only [hoff]
        refine ⟨?_, by omega⟩
        have hm : c.toNat % 4 = 0 := by omega
        simp only [hm, ite_true, Option.some.injEq]
        omega
      · cases hk
    · cases hk
  · cases hk

theorem returnsToCaller_sound {R : Nat} {image : List UInt8} {θ : Valuation} {s₀ : State}
    (h : Rel R (envOf image θ s₀ vs) σ s) (hr : returnsToCaller σ = true) : s.x 30 = s₀.x 30 := by
  unfold returnsToCaller at hr
  split at hr
  · rename_i l hl
    simp only [beq_iff_eq] at hr
    have hv := readX_sound h 30 l hl
    rw [Lin.eval_offsetFrom _ l _ 0 hr, readX_30] at hv
    simp only [Atom.eval, envOf] at hv
    apply BitVec.eq_of_toNat_eq
    have h1 := toNat_lt (s.x 30)
    have h2 := toNat_lt (s₀.x 30)
    have := Cg.eq hv (by omega) h1 (by omega) (by omega)
    omega
  · cases hr

theorem good_step {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {p : Program} {cuts : List (Nat × Inv)} (hcuts : CutsOk setup p cuts)
    (hout : ReturnsOutside p s₀) {s : State}
    (hg : Good setup p cuts θ s₀ s) {i : Instr} (hi : p[s.pc]? = some i) {s' : State}
    {acc : List Contract.Access} (hexec : exec i s = some (s', acc)) :
    (∀ a ∈ acc, setup.contract.Allows θ (ClamsArm.view s₀) (staticsOf setup θ s₀) a) ∧
      Good setup p cuts θ s₀ s' := by
  replace hg := hg.resolve_right (by intro hdead; rw [hdead] at hi; cases hi)
  obtain ⟨vs, f, σ, hw, hrel⟩ := good_start hcuts hg
  rcases walk_unfold hi hw with ⟨hr, k, hk, hwk⟩ | ⟨hr, _, hcall, _⟩ | ⟨_, next, hnext, hall⟩
  · subst hr
    obtain ⟨hidx, _⟩ := returnPc_sound hrel hk
    simp only [exec, readX_30, hidx, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨by simp, Or.inl ⟨vs, f, false, σ, hwk, hrel.withPc k⟩⟩
  · subst hr
    have hx := returnsToCaller_sound hrel hcall
    have hc : s.codeBase = s₀.codeBase := hrel.code
    simp only [exec, readX_30, hx, hc] at hexec
    split at hexec
    · rename_i target ht
      simp only [Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl⟩ := hexec
      refine ⟨by simp, Or.inr ?_⟩
      exact Array.getElem?_eq_none (hout target ht)
    · cases hexec
  · obtain ⟨hal, q, hq, hpc, hrel'⟩ := astep_sound ctx hrel hnext hexec
    exact ⟨hal, Or.inl ⟨vs, f, false, q.1, by rw [← hpc]; exact hall q hq, hrel'⟩⟩

theorem x_names : ∀ k, k < 31 →
    s!"x{k}" ≠ "sp" ∧ s!"x{k}" ≠ dataRegister ∧ regOfName s!"x{k}" = some k := by
  decide

theorem callee_names : ∀ r ∈ Isa.aarch64.calleeSaved,
    r ≠ "sp" ∧ r ≠ dataRegister ∧
      (regOfName r = none ∨ ∃ j, j < 11 ∧ regOfName r = some (19 + j)) := by
  decide

theorem regionFacts_sound (env : Env) {r : Region} (hw : Contract.Region.WellPlaced env.θ r) :
    AllNonneg env (regionFacts r) := by
  obtain ⟨hsyms, hname, hlen⟩ := hw
  intro f hf
  unfold regionFacts at hf
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hf
  rcases hf with (rfl | ⟨s, hs, rfl⟩) | hf
  · rw [Lin.eval_atom]; exact hname
  · rw [Lin.eval_atom]; exact hsyms s hs
  · split at hf
    · rename_i L hL
      have e := termLin_sound env r.length hL
      obtain ⟨h1, h2, _⟩ := hlen _ e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;>
        simp only [Lin.eval_sub, Lin.eval_ofConst, Lin.eval_atom, Atom.eval] <;> omega
    · simp at hf

theorem cmpFacts_sound (env : Env) {c : Cmp} (ha : c.Assumed env.θ) : AllNonneg env (cmpFacts c) := by
  intro f hf
  unfold cmpFacts at hf
  split at hf
  · rename_i a b hla hlb
    have ea := termLin_sound env c.left hla
    have eb := termLin_sound env c.right hlb
    unfold Cmp.Assumed Cmp.eval at ha
    rw [ea, eb] at ha
    simp only [Option.bind_eq_bind, Option.bind_some, ne_eq, Option.some.injEq] at ha
    cases hr : c.rel <;> rw [hr] at hf ha <;>
      simp only [Rel.holds, decide_eq_false_iff_not, Classical.not_not] at ha <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
      (try rcases hf with rfl | rfl) <;>
      (try simp only [Lin.eval_sub, Lin.eval_addConst]) <;> omega
  · simp at hf

theorem contractFacts_sound (env : Env) {c : Contract} (hw : ∀ r ∈ c.regions, Contract.Region.WellPlaced env.θ r)
    (hi : ∀ i ∈ c.invariants, i.Assumed env.θ) : AllNonneg env (contractFacts c) := by
  have base : AllNonneg env (baseFacts c) := by
    intro f hf
    unfold baseFacts at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨r, hr, hf⟩ := List.mem_flatMap.mp hf
      exact regionFacts_sound env (hw r hr) f hf
    · obtain ⟨i, hi', hf⟩ := List.mem_flatMap.mp hf
      exact cmpFacts_sound env (hi i hi') f hf
  intro f hf
  unfold contractFacts at hf
  rcases List.mem_append.mp hf with hf | hf
  · exact base f hf
  · unfold mappedFacts at hf
    obtain ⟨r, hr, hf⟩ := List.mem_filterMap.mp hf
    split at hf
    · rename_i len hlen
      split at hf
      · rename_i he
        simp only [Option.some.injEq] at hf
        subst hf
        have g := entails_sound env he base
        rw [Lin.eval_addConst] at g
        have hv := termLin_sound env r.length hlen
        obtain ⟨-, -, hplace⟩ := hw r hr
        have := (hplace _ hv).2.2 (by omega)
        rw [Lin.eval_addConst, Lin.eval_atom]
        simp only [Atom.eval]
        omega
      · cases hf
    · cases hf

def seenOf (view : ReturnView) (returned : Int) : Int :=
  match view with
  | .whole => returned
  | .unsigned bits => Bits.zext bits returned
  | .signed bits => Bits.sext bits returned

theorem x0Within_sound {R : Nat} (h : Rel R env σ s) {view : ReturnView} {lo hi : Int}
    (hw : x0Within σ view lo hi = true) :
    lo ≤ seenOf view (s.x 0).toNat ∧ seenOf view (s.x 0).toNat ≤ hi := by
  have hpos : ∀ bits : Nat, (0 : Int) < 2 ^ bits := fun bits => Int.pow_pos (by decide)
  have zle : ∀ (bits : Nat) (a : Int), 0 ≤ a → 0 ≤ Bits.zext bits a ∧ Bits.zext bits a ≤ a := by
    intro bits a ha
    unfold Bits.zext
    have e := Int.emod_def a (2 ^ bits)
    have q := Int.ediv_nonneg ha (Int.le_of_lt (hpos bits))
    have m := Int.mul_nonneg (Int.le_of_lt (hpos bits)) q
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt (hpos bits)), by omega⟩
  unfold x0Within at hw
  simp only [Bool.or_eq_true] at hw
  rcases hw with (hb | hc) | hd
  rotate_left 2
  · cases hr : σ.regs 0 with
    | none => simp [hr] at hd
    | some l =>
      have hv := h.regs 0 l (by omega) hr
      cases view with
      | whole =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨⟨⟨h0, hW⟩, hlo⟩, hhi⟩ := hd
        have g1 := entails_sound env hlo h.facts
        have g2 := entails_sound env hhi h.facts
        rw [Lin.eval_addConst] at g1
        rw [Lin.eval_sub, Lin.eval_ofConst] at g2
        have hWW : wordModulus = W := rfl
        have e := exact_of_range hv (by omega) (by omega)
        simp only [seenOf]; omega
      | unsigned bits =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨⟨⟨⟨h0, hW⟩, hb⟩, hlo⟩, hhi⟩ := hd
        have g1 := entails_sound env hlo h.facts
        have g2 := entails_sound env hhi h.facts
        rw [Lin.eval_addConst] at g1
        rw [Lin.eval_sub, Lin.eval_ofConst] at g2
        have hWW : wordModulus = W := rfl
        have e := exact_of_range hv (by omega) (by omega)
        simp only [seenOf, Bits.zext]
        rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      | signed bits => simp [hr] at hd
  · cases hbd : σ.bound 0 with
    | none => simp [hbd] at hb
    | some c =>
      have hx := h.bound 0 c (by omega) hbd
      cases view with
      | whole =>
        simp only [hbd, Bool.and_eq_true, decide_eq_true_eq] at hb
        simp only [seenOf]; omega
      | unsigned bits =>
        simp only [hbd, Bool.and_eq_true, decide_eq_true_eq] at hb
        have := zle bits ((s.x 0).toNat) (by omega)
        simp only [seenOf]; omega
      | signed bits => simp [hbd] at hb
  · cases hr : σ.regs 0 with
    | none => simp [hr] at hc
    | some l =>
      cases hk : l.constant? with
      | none => simp [hr, hk] at hc
      | some c =>
        simp only [hr, hk, Option.bind_some, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨h0, hW⟩, hseen⟩ := hc
        have hv := h.regs 0 l (by omega) hr
        rw [Lin.eval_constant env l c hk] at hv
        have e := exact_of_range hv h0 hW
        cases view with
        | whole =>
          simp only [seenAs, Bool.and_eq_true, decide_eq_true_eq] at hseen
          simp only [seenOf]; omega
        | unsigned bits =>
          simp only [seenAs, Bool.and_eq_true, decide_eq_true_eq] at hseen
          simp only [seenOf, e]; exact hseen
        | signed bits => simp [seenAs] at hseen

theorem good_ret {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {p : Program} {cuts : List (Nat × Inv)} (hcuts : CutsOk setup p cuts) {s : State}
    (hg : Good setup p cuts θ s₀ s) (hi : p[s.pc]? = some .ret)
    (hout : ReturnsOutside p s) :
    setup.contract.Returns θ (ClamsArm.view s₀) (ClamsArm.view s) := by
  replace hg := hg.resolve_right (by intro hdead; rw [hdead] at hi; cases hi)
  obtain ⟨vs, f, σ, hw, hrel⟩ := good_start hcuts hg
  rcases walk_unfold hi hw with ⟨_, k, hk, _⟩ | ⟨_, _, _, hok⟩ | ⟨hr, _⟩
  · obtain ⟨hidx, hlt⟩ := returnPc_sound hrel hk
    have := hout k hidx
    omega
  · unfold returnsOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hok
    obtain ⟨hconds, hsaved⟩ := hok
    refine ⟨?_, ?_⟩
    rotate_left
    · intro r hr
      rw [ctx.isa] at hr
      obtain ⟨hsp, hdr, hname⟩ := callee_names r hr
      simp only [ClamsArm.view, hsp, hdr, ite_false]
      rcases hname with hn | ⟨j, hj, hn⟩
      · rw [hn]
      · rw [hn]
        have hc := hrel.regs (19 + j) _ (by omega) (hsaved j hj)
        rw [Lin.eval_atom] at hc
        simp only [Atom.eval, envOf] at hc
        have := Cg.eq hc (by omega) (toNat_lt _) (by omega) (toNat_lt _)
        show ((s.x (19 + j)).toNat : Int) = (s₀.x (19 + j)).toNat
        exact this
    · intro r hr
      have hrc := hconds r hr
      unfold returnConditionOk at hrc
      obtain ⟨bounds, hb, hbok⟩ := List.any_eq_true.mp hrc
      refine ⟨bounds, hb, fun low high hl hh => ?_⟩
      obtain ⟨t1, t2⟩ := bounds
      cases t1 <;> cases t2 <;> simp only at hbok <;> try cases hbok
      simp only [Term.eval, Option.some.injEq] at hl hh
      subst hl hh
      have hx0 : (ClamsArm.view s).reg setup.contract.isa.returnRegister = (s.x 0).toNat := by
        rw [ctx.isa]; rfl
      rw [hx0]
      exact x0Within_sound hrel hbok
  · exact absurd rfl hr

theorem initialCells_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀) :
    ∀ mc ∈ initialCells setup.contract, CellOk setup.reserve (envOf setup.image θ s₀ vs) s₀.mem mc := by
  intro mc hmc
  unfold initialCells at hmc
  obtain ⟨cell, hcell, hmk⟩ := List.mem_filterMap.mp hmc
  split at hmk
  · rename_i r v hr hv
    split at hmk
    · rename_i len hlen
      split at hmk
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨hoff, hwid⟩, hent⟩ := hcond
        simp only [Option.some.injEq] at hmk
        subst hmk
        have hrm := List.mem_of_find?_eq_some hr
        have hrn := List.find?_some hr
        simp only [decide_eq_true_eq] at hrn
        have g := entails_sound _ hent (contractFacts_sound (envOf setup.image θ s₀ vs) ctx.describes.1 ctx.describes.2.1)
        rw [Lin.eval_addConst] at g
        have hlv := termLin_sound (envOf setup.image θ s₀ vs) r.length hlen
        obtain ⟨-, hname, hplace⟩ := ctx.describes.1 r hrm
        obtain ⟨-, hend, -⟩ := hplace _ hlv
        have hclear := ctx.clear
        unfold Contract.StackClear at hclear
        rw [ctx.isa, view_sp] at hclear
        obtain ⟨-, -, hdisj⟩ := hclear
        have hd := hdisj _ (declared_mem ctx hrm hlv) (by simp only; omega)
        simp only at hd
        have hcellHolds : Contract.CellHolds θ (ClamsArm.view s₀) cell := by
          rcases List.mem_append.mp hcell with hc | hc
          · obtain ⟨hc, hlast⟩ := List.mem_filter.mp hc
            simp only [decide_eq_true_eq] at hlast
            exact ctx.describes.2.2.2.2.1 cell hc hlast
          · exact ctx.describes.2.2.2.2.2.1 cell hc
        have hval := termLin_sound (envOf setup.image θ s₀ vs) cell.value hv
        have hload := hcellHolds _ hval
        have hWv : W = wordModulus := rfl
        unfold wordModulus at hWv
        rw [hrn] at hname hend hd
        unfold CellOk
        simp only [Lin.eval_addConst, Lin.eval_atom, Atom.eval]
        simp only [envOf] at hname hend hd g ⊢
        refine ⟨by omega, by rw [hWv]; unfold wordModulus at hend; omega, by omega, fun A hA => ?_⟩
        simp only [ClamsArm.view, Bits.zext] at hload
        have hAo : BitVec.ofInt 64 (θ cell.region + cell.offset) = A := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofInt, ← hA]
          have := A.isLt
          omega
        rw [hAo] at hload
        exact hload
      · cases hmk
    · cases hmk
  · cases hmk

theorem spAlignFact_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀) :
    0 ≤ spAlignFact.eval (envOf setup.image θ s₀ vs) := by
  have ha := ctx.spAligned
  simp only [spAlignFact, atomAlignFact, Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Atom.eval, envOf]
  have : ((s₀.sp.toNat : Int) / ((2 ^ 4 : Nat) : Int)) * ((2 ^ 4 : Nat) : Int) = s₀.sp.toNat := by
    rw [← Int.natCast_ediv, ← Int.natCast_mul]; congr 1; rw [Nat.mul_comm]; omega
  push_cast at this ⊢
  omega

theorem alignFacts_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀) :
    AllNonneg (envOf setup.image θ s₀ vs) (alignFacts setup.dataAlign) := by
  intro f hf
  unfold alignFacts at hf
  split at hf
  · simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    have ha := ctx.aligned
    simp only [alignFact, Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Atom.eval, envOf]
    have hk := Nat.div_add_mod s₀.dataBase.toNat (2 ^ setup.dataAlign)
    rw [ha] at hk
    have : ((s₀.dataBase.toNat : Int) / ((2 ^ setup.dataAlign : Nat) : Int)) * ((2 ^ setup.dataAlign : Nat) : Int)
        = s₀.dataBase.toNat := by
      rw [← Int.natCast_ediv, ← Int.natCast_mul]; congr 1; rw [Nat.mul_comm]; omega
    push_cast at this ⊢
    omega

theorem dataFacts_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀) :
    AllNonneg (envOf setup.image θ s₀ vs) (dataFacts setup.dataSize) := by
  intro f hf
  unfold dataFacts at hf
  split at hf
  · simp at hf
  · have hfit := ctx.dataFits
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · simp only [Lin.eval_atom, Atom.eval, envOf]; omega
    · simp only [Lin.eval_sub, Lin.eval_atom, Lin.eval_ofConst, Atom.eval, envOf]
      unfold W at hfit
      simp only [wordModulus]
      omega

theorem initial_rel {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀) :
    Rel setup.reserve (envOf setup.image θ s₀ vs) (initial setup) s₀ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, cmpOk_none _ _, ?_, ?_, ?_, ctx.loaded⟩
  · intro k l hk hl
    simp only [initial, hk, ite_true, Option.some.injEq] at hl
    subst hl
    unfold entryValue
    split
    · rename_i t hb
      cases hL : termLin t with
      | none => simp only [Option.getD_none, Lin.eval_atom]; exact Cg.refl _
      | some L =>
        simp only [Option.getD_some]
        have hv := termLin_sound (envOf setup.image θ s₀ vs) t hL
        have hentry := ctx.describes.2.2.2.1 _ _ hb _ hv
        obtain ⟨hsp, hdr, hreg⟩ := x_names k hk
        simp only [MachineView.at, ClamsArm.view, hsp, hdr, ite_false, hreg, Bits.zext] at hentry
        rw [hentry]
        show L.eval (envOf setup.image θ s₀ vs) % W % W = L.eval (envOf setup.image θ s₀ vs) % W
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
  · intro f hf
    simp only [initial, List.mem_cons, List.mem_append] at hf
    rcases hf with hf | (hf | hf) | hf
    · subst hf
      exact spAlignFact_sound ctx
    · exact alignFacts_sound ctx f hf
    · exact dataFacts_sound ctx f hf
    · exact contractFacts_sound (envOf setup.image θ s₀ vs) ctx.describes.1 ctx.describes.2.1 f hf
  · intro k c _ hb
    simp [initial] at hb
  · intro k c _ hb
    simp [initial] at hb
  · exact initialCells_sound ctx

theorem good_havoc {setup : Setup} {θ : Valuation} {s₀ : State}
    {p : Program} {cuts : List (Nat × Inv)} (hcuts : CutsOk setup p cuts) {s : State}
    (hg : Good setup p cuts θ s₀ s) {i : Instr} (hi : p[s.pc]? = some i) {s' : State}
    (hh : Havocs i s s') : Good setup p cuts θ s₀ s' := by
  replace hg := hg.resolve_right (by intro hdead; rw [hdead] at hi; cases hi)
  obtain ⟨vs, f, σ, hw, hrel⟩ := good_start hcuts hg
  cases hh with
  | compute text v =>
    rcases walk_unfold hi hw with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, next, hnext, hall⟩
    · cases hr
    · cases hr
    · simp only [astep, symStep, Option.map_some, Option.some.injEq] at hnext
      subst hnext
      exact Or.inl ⟨vs, f, false, σ, hall _ (List.mem_singleton_self _),
        hrel.frame (u := { s with v, pc := s.pc + 1 }) rfl rfl rfl⟩
  | toGpr rd text x =>
    rcases walk_unfold hi hw with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, next, hnext, hall⟩
    · cases hr
    · cases hr
    · simp only [astep, symStep, Option.map_some, Option.some.injEq] at hnext
      subst hnext
      have hpc : (s.writeX rd x).next.pc = s.pc + 1 := by simp [State.next]
      exact Or.inl ⟨vs, f, false, _, hpc ▸ hall _ (List.mem_singleton_self _),
        (writeX_sound hrel rd Value.ofNone).next⟩
  | sysRead rd text x fl =>
    rcases walk_unfold hi hw with ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, next, hnext, hall⟩
    · cases hr
    · cases hr
    · simp only [astep, symStep, Option.map_some, Option.some.injEq] at hnext
      subst hnext
      have hpc : { s.writeX rd x with flags := fl }.next.pc = s.pc + 1 := by simp [State.next]
      exact Or.inl ⟨vs, f, false, _, hpc ▸ hall _ (List.mem_singleton_self _),
        ((writeX_sound hrel rd Value.ofNone).reflag (u := { s.writeX rd x with flags := fl })
          rfl rfl rfl (cmpOk_none _ _)).next⟩

theorem steps_sound {setup : Setup} {θ : Valuation} {s₀ : State} (ctx : Ctx setup θ s₀)
    {p : Program} {cuts : List (Nat × Inv)} (hcuts : CutsOk setup p cuts)
    (hout : ReturnsOutside p s₀) {s s'' : State}
    {acc : List Contract.Access} (hsteps : Steps p s acc s'')
    (hg : Good setup p cuts θ s₀ s) :
    (∀ a ∈ acc, setup.contract.Allows θ (ClamsArm.view s₀) (staticsOf setup θ s₀) a) ∧
      Good setup p cuts θ s₀ s'' := by
  induction hsteps with
  | refl => exact ⟨by simp, hg⟩
  | step hi hexec _ ih =>
    obtain ⟨hal, hg'⟩ := good_step ctx hcuts hout hg hi hexec
    obtain ⟨hal', hg''⟩ := ih hg'
    refine ⟨fun a ha => ?_, hg''⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hal a ha
    · exact hal' a ha
  | havoc hi hh _ ih => exact ih (good_havoc hcuts hg hi hh)

theorem check_sound {setup : Setup} {p : Program} {entry : Nat} {cuts : List (Nat × Inv)}
    (hcheck : check setup p entry cuts = true) :
    SafeWithImage setup.contract setup.reserve setup.image.length (programData setup.dataSize)
      (Runs p setup.dataSize setup.dataAlign setup.image entry) := by
  intro θ m hdesc hclear himage b hrun
  obtain ⟨s₀, s, hview, hpc, hout, hdata, halign, hsp, hloaded, hsteps, hexit⟩ := hrun
  subst hview
  unfold check at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨hisa, hrows⟩, hwalk⟩, hcuts⟩ := hcheck
  have ctx : Ctx setup θ s₀ := ⟨hdata, halign, hsp, hisa, hrows, hdesc, hclear, himage, hloaded⟩
  have hg0 : Good setup p cuts θ s₀ s₀ :=
    Or.inl ⟨fun _ => 0, walkFuel p, false, initial setup, by rw [hpc]; exact hwalk,
      initial_rel ctx⟩
  obtain ⟨hacc, hg⟩ := steps_sound ctx hcuts hout hsteps hg0
  refine ⟨hacc, ?_⟩
  intro exit hex
  rcases hexit with hnone | ⟨hret, hout', hsome⟩
  · rw [hnone] at hex; cases hex
  · rw [hsome] at hex
    cases hex
    exact good_ret ctx hcuts hg hret hout'

theorem check_sound_without_image {setup : Setup} {p : Program} {entry : Nat}
    {cuts : List (Nat × Inv)} (hcheck : check setup p entry cuts = true) (hempty : setup.image = []) :
    setup.contract.SafeOnStack setup.reserve (programData setup.dataSize)
      (Runs p setup.dataSize setup.dataAlign [] entry) := by
  intro θ m hdesc hclear b hrun
  rw [← hempty] at hrun
  exact check_sound hcheck θ m hdesc hclear (Or.inl (by rw [hempty]; rfl)) b hrun

theorem all_append_of {α : Type} {l₁ l₂ : List α} {f : α → Bool} (h₁ : l₁.all f = true)
    (h₂ : l₂.all f = true) : (l₁ ++ l₂).all f = true := by
  rw [List.all_append, h₁, h₂]; rfl

theorem check_of_parts {setup : Setup} {p : Program} {entry : Nat} {cuts : List (Nat × Inv)}
    (hshape : (decide (setup.contract.isa = .aarch64) && setup.contract.pointerElements.isEmpty) = true)
    (hentry : walk setup p cuts (walkFuel p) false (initial setup) entry = true)
    (hcuts : cuts.all (fun q => walk setup p cuts (walkFuel p) true q.2.toState q.1) = true) :
    check setup p entry cuts = true := by
  unfold check
  rw [hshape, hentry, hcuts]; rfl

end ClamsCert
