import ClamsCert.Lin

namespace ClamsCert

def coeffIn (a : Atom) : List (Atom × Int) → Int
  | [] => 0
  | (b, k) :: rest => (if b = a then k else 0) + coeffIn a rest

def Lin.coeff (l : Lin) (a : Atom) : Int := coeffIn a l.terms

def Lin.norm (l : Lin) : Lin :=
  ⟨l.const, (l.terms.foldl (fun acc (p : Atom × Int) => insertTerm p.1 p.2 acc) []).filter
    fun p => p.2 != 0⟩

def Lin.eqv (l m : Lin) : Bool := (l.sub m).norm == Lin.ofConst 0

def Lin.atoms (l : Lin) : List Atom := l.norm.terms.map (·.1)

def AllNonneg (env : Env) (fs : List Lin) : Prop := ∀ f ∈ fs, 0 ≤ f.eval env

def gcdOf (ts : List (Atom × Int)) : Nat := ts.foldl (fun g p => Nat.gcd g p.2.natAbs) 0

def Lin.tighten (l : Lin) : Lin :=
  let n := l.norm
  let g : Int := gcdOf n.terms
  if 1 < g ∧ n.terms.all (fun p => p.2 % g == 0) then
    ⟨n.const / g, n.terms.map fun p => (p.1, p.2 / g)⟩
  else n

def combine (a : Atom) (p n : Lin) : Lin :=
  ((p.scale (n.coeff a).natAbs).add (n.scale (p.coeff a).natAbs)).tighten

def elimStep (a : Atom) (fs : List Lin) : List Lin :=
  let pos := fs.filter (0 < ·.coeff a)
  let neg := fs.filter (·.coeff a < 0)
  fs.filter (·.coeff a = 0) ++ pos.flatMap fun p => neg.map fun n => combine a p n

def quotFacts : Atom → List Lin
  | .quot a d =>
    if 0 < d then
      [(Lin.atom a).sub ((Lin.atom (.quot a d)).scale d),
       (((Lin.atom (.quot a d)).scale d).addConst (d - 1)).sub (Lin.atom a)]
    else []
  | .quotOff a c d =>
    if 0 < d then
      [((Lin.atom a).addConst c).sub ((Lin.atom (.quotOff a c d)).scale d),
       (((Lin.atom (.quotOff a c d)).scale d).addConst (d - 1)).sub ((Lin.atom a).addConst c)]
    else []
  | _ => []

def contradicts (f : Lin) : Bool :=
  match f.norm.constant? with
  | some c => decide (c < 0)
  | none => false

def fmLimit : Nat := 256

def eliminate (atoms : List Atom) (fs : List Lin) : List Lin :=
  atoms.foldl (fun acc a => if acc.length ≤ fmLimit then elimStep a acc else acc) fs

def Lin.shape (l : Lin) : Nat × Int := (l.terms.length, l.terms.foldl (fun s p => s + p.2) 0)

def tightest (fs : List Lin) : List Lin :=
  let keyed := fs.zipIdx.map fun (f, i) => (f, i, f.shape)
  (keyed.filter fun (f, i, k) => keyed.all fun (g, j, k') =>
    k != k' || g.terms != f.terms || decide (f.const < g.const) || (f.const == g.const && decide (i ≤ j))).map (·.1)

theorem mem_tightest {fs : List Lin} {f : Lin} (h : f ∈ tightest fs) : f ∈ fs := by
  unfold tightest at h
  rcases List.mem_map.mp h with ⟨⟨f', i, k⟩, hf, rfl⟩
  rcases List.mem_map.mp (List.mem_filter.mp hf).1 with ⟨⟨f'', i'⟩, hz, he⟩
  cases he
  rw [List.mem_zipIdx_iff_getElem?] at hz
  exact List.mem_of_getElem? hz

def entailsByElimination (fs : List Lin) (g : Lin) : Bool :=
  let negated := ((g.scale (-1)).addConst (-1)) :: fs
  let atoms := (negated.flatMap Lin.atoms).eraseDups
  let start := tightest ((negated ++ atoms.flatMap quotFacts).map Lin.tighten)
  let atoms' := (start.flatMap Lin.atoms).eraseDups
  let opposed := start.filter fun f => start.any fun g => g.norm == (f.scale (-1)).norm
  let pinned := fun a => opposed.any (·.coeff a = 1)
  let isVar := fun (a : Atom) => match a with
    | .var _ => true
    | _ => false
  let order := atoms'.filter pinned ++ atoms'.filter (!pinned ·)
  let varsLast := order.filter (!isVar ·) ++ order.filter isVar
  (eliminate order start).any contradicts ||
    (varsLast != order && (eliminate varsLast start).any contradicts)

def Atom.withBases : Atom → List Atom
  | .quot a d => .quot a d :: a.withBases
  | .quotOff a c d => .quotOff a c d :: a.withBases
  | a => [a]

def Lin.scopeAtoms (l : Lin) : List Atom := l.atoms.flatMap Atom.withBases

def growScope (fs : List Lin) : Nat → List Atom → List Atom
  | 0, scope => scope
  | n + 1, scope =>
    let touching := fs.filter fun f => f.scopeAtoms.any scope.contains
    let next := (scope ++ touching.flatMap Lin.scopeAtoms).eraseDups
    if next.length = scope.length then scope else growScope fs n next

def relevantFacts (fs : List Lin) (g : Lin) : List Lin :=
  let scope := growScope fs 8 g.scopeAtoms.eraseDups
  fs.filter fun f => f.scopeAtoms.all scope.contains

def entails (fs : List Lin) (g : Lin) : Bool :=
  fs.contains g ||
  (match g.norm.constant? with
    | some c => decide (0 ≤ c)
    | none => false) ||
  fs.any (fun f => match (g.sub f).norm.constant? with
    | some c => decide (0 ≤ c)
    | none => false) ||
  entailsByElimination (relevantFacts fs g) g ||
  entailsByElimination fs g

theorem Lin.eval_norm (env : Env) (l : Lin) : l.norm.eval env = l.eval env := by
  unfold Lin.norm Lin.eval
  have h1 := sumTerms_foldl env l.terms []
  have h2 := sumTerms_nonzero env
    (l.terms.foldl (fun acc (p : Atom × Int) => insertTerm p.1 p.2 acc) [])
  simp only [sumTerms] at h1
  simp only
  rw [h2, h1]
  omega

theorem Lin.eval_eqv (env : Env) {l m : Lin} (h : l.eqv m = true) : l.eval env = m.eval env := by
  unfold Lin.eqv at h
  have e := congrArg (fun x => Lin.eval env x) (eq_of_beq h)
  simp only [Lin.eval_norm, Lin.eval_sub, Lin.eval_ofConst] at e
  omega

theorem sumTerms_map_div (env : Env) (g : Int) (hg : g ≠ 0) :
    ∀ ts : List (Atom × Int), ts.all (fun p => p.2 % g == 0) = true →
      sumTerms env ts = g * sumTerms env (ts.map fun p => (p.1, p.2 / g)) := by
  intro ts
  induction ts with
  | nil => intro _; simp [sumTerms]
  | cons head rest ih =>
    intro h
    obtain ⟨a, k⟩ := head
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hk, hrest⟩ := h
    obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero hk
    simp only [List.map_cons, sumTerms, ih hrest, Int.mul_ediv_cancel_left _ hg, Int.mul_add,
      Int.mul_assoc]

theorem tighten_floor {g c x : Int} (hg : 0 < g) (h : 0 ≤ c + g * x) : 0 ≤ c / g + x := by
  have hdiv := Int.mul_ediv_add_emod c g
  have hlo := Int.emod_nonneg c (Int.ne_of_gt hg)
  have hhi := Int.emod_lt_of_pos c hg
  apply Int.not_lt.mp
  intro hneg
  have hle : c / g + x + 1 ≤ 0 := by omega
  have hmul : g * (c / g + x + 1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hg) hle
  have hexp : g * (c / g + x + 1) = g * (c / g) + g * x + g := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one]
  omega

theorem tighten_nonneg (env : Env) (l : Lin) (h : 0 ≤ l.eval env) : 0 ≤ l.tighten.eval env := by
  unfold Lin.tighten
  simp only
  split
  · rename_i hcond
    obtain ⟨hg, hall⟩ := hcond
    rw [← Lin.eval_norm] at h
    have hs := sumTerms_map_div env _ (by omega) _ hall
    unfold Lin.eval at h ⊢
    rw [hs] at h
    exact tighten_floor (by omega) h
  · rw [Lin.eval_norm]; exact h

theorem combine_nonneg (env : Env) (a : Atom) {p n : Lin} (hp : 0 ≤ p.eval env)
    (hn : 0 ≤ n.eval env) : 0 ≤ (combine a p n).eval env := by
  unfold combine
  apply tighten_nonneg
  rw [Lin.eval_add, Lin.eval_scale, Lin.eval_scale]
  exact Int.add_nonneg (Int.mul_nonneg hp (Int.natCast_nonneg _))
    (Int.mul_nonneg hn (Int.natCast_nonneg _))

theorem elimStep_nonneg (env : Env) (a : Atom) {fs : List Lin} (h : AllNonneg env fs) :
    AllNonneg env (elimStep a fs) := by
  intro f hf
  unfold elimStep at hf
  rcases List.mem_append.mp hf with hz | hc
  · exact h f (List.mem_filter.mp hz).1
  · rcases List.mem_flatMap.mp hc with ⟨p, hp, hpf⟩
    rcases List.mem_map.mp hpf with ⟨n, hn, rfl⟩
    exact combine_nonneg env a (h p (List.mem_filter.mp hp).1) (h n (List.mem_filter.mp hn).1)

theorem eliminate_nonneg (env : Env) :
    ∀ (atoms : List Atom) (fs : List Lin), AllNonneg env fs → AllNonneg env (eliminate atoms fs) := by
  intro atoms
  induction atoms with
  | nil => intro fs h; exact h
  | cons a rest ih =>
    intro fs h
    unfold eliminate at ih ⊢
    simp only [List.foldl_cons]
    apply ih
    split
    · exact elimStep_nonneg env a h
    · exact h

theorem quotFacts_nonneg (env : Env) (a : Atom) : AllNonneg env (quotFacts a) := by
  intro f hf
  cases a with
  | quot b d =>
    by_cases hd : 0 < d
    · simp only [quotFacts, hd, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hf
      have hdi : (0 : Int) < d := by omega
      have e1 := Int.mul_ediv_add_emod (b.eval env) d
      have e2 := Int.emod_nonneg (b.eval env) (Int.ne_of_gt hdi)
      have e3 := Int.emod_lt_of_pos (b.eval env) hdi
      rcases hf with rfl | rfl
      · simp only [Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Atom.eval]
        rw [Int.mul_comm]; omega
      · simp only [Lin.eval_sub, Lin.eval_addConst, Lin.eval_scale, Lin.eval_atom, Atom.eval]
        rw [Int.mul_comm]; omega
    · simp [quotFacts, hd] at hf
  | quotOff b c d =>
    by_cases hd : 0 < d
    · simp only [quotFacts, hd, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hf
      have hdi : (0 : Int) < d := by omega
      have e1 := Int.mul_ediv_add_emod (b.eval env + c) d
      have e2 := Int.emod_nonneg (b.eval env + c) (Int.ne_of_gt hdi)
      have e3 := Int.emod_lt_of_pos (b.eval env + c) hdi
      rcases hf with rfl | rfl
      · simp only [Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, Lin.eval_addConst, Atom.eval]
        rw [Int.mul_comm]; omega
      · simp only [Lin.eval_sub, Lin.eval_addConst, Lin.eval_scale, Lin.eval_atom, Atom.eval]
        rw [Int.mul_comm]; omega
    · simp [quotFacts, hd] at hf
  | _ => simp [quotFacts] at hf

theorem contradicts_false (env : Env) {f : Lin} (hc : contradicts f = true) (h : 0 ≤ f.eval env) :
    False := by
  unfold contradicts at hc
  split at hc
  · rename_i c hcst
    have := Lin.eval_constant env _ c hcst
    rw [Lin.eval_norm] at this
    simp only [decide_eq_true_eq] at hc
    omega
  · cases hc

theorem entailsByElimination_sound (env : Env) {fs : List Lin} {g : Lin}
    (he : entailsByElimination fs g = true) (h : AllNonneg env fs) : 0 ≤ g.eval env := by
  apply Int.not_lt.mp
  intro hneg
  unfold entailsByElimination at he
  simp only at he
  simp only [Bool.or_eq_true, Bool.and_eq_true] at he
  obtain ⟨atomOrder, he⟩ : ∃ atomOrder : List Atom, (eliminate atomOrder _).any contradicts = true := by
    rcases he with he | ⟨_, he⟩
    · exact ⟨_, he⟩
    · exact ⟨_, he⟩
  rcases List.any_eq_true.mp he with ⟨f, hf, hc⟩
  refine contradicts_false env hc (eliminate_nonneg env _ _ ?_ f hf)
  intro y hy
  rcases List.mem_map.mp (mem_tightest hy) with ⟨x, hx, rfl⟩
  apply tighten_nonneg
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · rw [Lin.eval_addConst, Lin.eval_scale]; omega
    · exact h x hx
  · rcases List.mem_flatMap.mp hx with ⟨a, _, hxa⟩
    exact quotFacts_nonneg env a x hxa

theorem entails_sound (env : Env) {fs : List Lin} {g : Lin} (he : entails fs g = true)
    (h : AllNonneg env fs) : 0 ≤ g.eval env := by
  unfold entails at he
  simp only [Bool.or_eq_true] at he
  rcases he with (((hm | hc) | hf) | hr) | he
  · exact h g (List.mem_of_elem_eq_true hm)
  · split at hc
    · rename_i c hcst
      have := Lin.eval_constant env _ c hcst
      rw [Lin.eval_norm] at this
      simp only [decide_eq_true_eq] at hc
      omega
    · cases hc
  · rcases List.any_eq_true.mp hf with ⟨f, hfm, hc⟩
    split at hc
    · rename_i c hcst
      have := Lin.eval_constant env _ c hcst
      rw [Lin.eval_norm, Lin.eval_sub] at this
      simp only [decide_eq_true_eq] at hc
      have := h f hfm
      omega
    · cases hc
  · exact entailsByElimination_sound env hr fun f hf => h f (List.mem_filter.mp hf).1
  · exact entailsByElimination_sound env he h

def Lin.asAtom? (l : Lin) : Option Atom :=
  match l.norm with
  | ⟨c, [(a, k)]⟩ => if c = 0 ∧ k = 1 then some a else none
  | _ => none

theorem Lin.eval_asAtom (env : Env) {l : Lin} {a : Atom} (h : l.asAtom? = some a) :
    l.eval env = a.eval env := by
  unfold Lin.asAtom? at h
  rw [← Lin.eval_norm]
  split at h
  · rename_i c b k hn
    split at h
    · rename_i hck
      obtain ⟨rfl, rfl⟩ := hck
      cases h
      rw [hn]
      simp [Lin.eval, sumTerms]
    · cases h
  · cases h

def substAtom (inst : List Lin) : Atom → Option Lin
  | .var j => inst[j]?
  | .quot a d => do
    let m ← substAtom inst a
    let b ← m.asAtom?
    pure (Lin.atom (.quot b d))
  | .quotOff a c d => do
    let m ← substAtom inst a
    let b ← m.asAtom?
    pure (Lin.atom (.quotOff b c d))
  | a => some (Lin.atom a)

def substTerms (inst : List Lin) : List (Atom × Int) → Option Lin
  | [] => some (Lin.ofConst 0)
  | (a, k) :: rest => do
    let m ← substAtom inst a
    let r ← substTerms inst rest
    pure ((m.scale k).add r)

def Lin.subst (inst : List Lin) (l : Lin) : Option Lin :=
  (substTerms inst l.terms).map (·.addConst l.const)

def Env.instantiate (env : Env) (inst : List Lin) : Env :=
  { env with vars := fun j => (inst[j]?.getD (Lin.ofConst 0)).eval env }

theorem substAtom_eval (env : Env) (inst : List Lin) :
    ∀ (a : Atom) {m : Lin}, substAtom inst a = some m → m.eval env = a.eval (env.instantiate inst) := by
  intro a
  induction a with
  | var j =>
    intro m h
    simp only [substAtom] at h
    simp [Atom.eval, Env.instantiate, h]
  | quot b d ih =>
    intro m h
    simp only [substAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨m', hm', b', hb', rfl⟩ := h
    rw [Lin.eval_atom]
    simp only [Atom.eval]
    rw [← Lin.eval_asAtom env hb', ih hm']
  | quotOff b c d ih =>
    intro m h
    simp only [substAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨m', hm', b', hb', rfl⟩ := h
    rw [Lin.eval_atom]
    simp only [Atom.eval]
    rw [← Lin.eval_asAtom env hb', ih hm']
  | _ =>
    intro m h
    simp only [substAtom, Option.some.injEq] at h
    subst h
    rw [Lin.eval_atom]
    rfl

theorem substTerms_eval (env : Env) (inst : List Lin) :
    ∀ (ts : List (Atom × Int)) {m : Lin}, substTerms inst ts = some m →
      m.eval env = sumTerms (env.instantiate inst) ts := by
  intro ts
  induction ts with
  | nil => intro m h; simp only [substTerms, Option.some.injEq] at h; subst h; simp [Lin.eval_ofConst, sumTerms]
  | cons head rest ih =>
    intro m h
    obtain ⟨a, k⟩ := head
    simp only [substTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ma, ha, r, hr, rfl⟩ := h
    rw [Lin.eval_add, Lin.eval_scale, substAtom_eval env inst a ha, ih hr]
    simp only [sumTerms]
    rw [Int.mul_comm]

theorem Lin.eval_subst (env : Env) {inst : List Lin} {l m : Lin} (h : l.subst inst = some m) :
    m.eval env = l.eval (env.instantiate inst) := by
  unfold Lin.subst at h
  rcases Option.map_eq_some_iff.mp h with ⟨r, hr, rfl⟩
  rw [Lin.eval_addConst, substTerms_eval env inst _ hr]
  simp only [Lin.eval]
  omega

end ClamsCert
