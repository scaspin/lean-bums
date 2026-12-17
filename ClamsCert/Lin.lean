import ClamsSpec

namespace ClamsCert

inductive Atom where
  | sym (name : String)
  | entryReg (index : Nat)
  | entrySp
  | codeBase
  | dataBase
  | dataPage (offset : Int)
  | var (index : Nat)
  | quot (a : Atom) (divisor : Nat)
  | quotOff (a : Atom) (offset : Int) (divisor : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Env where
  θ : Clams.Valuation
  reg : Nat → Int
  sp : Int
  code : BitVec 64
  data : BitVec 64
  vars : Nat → Int
  image : List UInt8

def pageBytes : Nat := 4096

def Atom.eval (env : Env) : Atom → Int
  | .sym name => env.θ name
  | .entryReg k => env.reg k
  | .entrySp => env.sp
  | .codeBase => env.code.toNat
  | .dataBase => env.data.toNat
  | .dataPage o => ((env.data + BitVec.ofInt 64 o).toNat / pageBytes * pageBytes : Nat)
  | .var j => env.vars j
  | .quot a d => a.eval env / (d : Int)
  | .quotOff a c d => (a.eval env + c) / (d : Int)

structure Lin where
  const : Int
  terms : List (Atom × Int)
  deriving DecidableEq, Repr, Inhabited

def sumTerms (env : Env) : List (Atom × Int) → Int
  | [] => 0
  | (a, k) :: rest => k * a.eval env + sumTerms env rest

def Lin.eval (env : Env) (l : Lin) : Int := l.const + sumTerms env l.terms

def insertTerm (a : Atom) (k : Int) : List (Atom × Int) → List (Atom × Int)
  | [] => [(a, k)]
  | (b, j) :: rest => if a = b then (b, j + k) :: rest else (b, j) :: insertTerm a k rest

def Lin.ofConst (c : Int) : Lin := ⟨c, []⟩

def Lin.atom (a : Atom) : Lin := ⟨0, [(a, 1)]⟩

def Lin.addConst (l : Lin) (c : Int) : Lin := { l with const := l.const + c }

def Lin.add (l m : Lin) : Lin :=
  ⟨l.const + m.const, m.terms.foldl (fun acc (a, k) => insertTerm a k acc) l.terms⟩

def Lin.scale (l : Lin) (c : Int) : Lin :=
  ⟨l.const * c, l.terms.map fun (a, k) => (a, k * c)⟩

def Lin.sub (l m : Lin) : Lin := l.add (m.scale (-1))

def Lin.nonzero (l : Lin) : List (Atom × Int) := l.terms.filter fun (_, k) => k != 0

def Lin.offsetFrom (l : Lin) (a : Atom) : Option Int :=
  if l.nonzero = [(a, 1)] then some l.const else none

def Lin.constant? (l : Lin) : Option Int :=
  if l.nonzero = [] then some l.const else none

theorem sumTerms_insert (env : Env) (a : Atom) (k : Int) :
    ∀ ts, sumTerms env (insertTerm a k ts) = k * a.eval env + sumTerms env ts := by
  intro ts
  induction ts with
  | nil => simp [insertTerm, sumTerms]
  | cons head rest ih =>
    obtain ⟨b, j⟩ := head
    by_cases h : a = b
    · subst h; simp [insertTerm, sumTerms, Int.add_mul]; omega
    · simp [insertTerm, h, sumTerms, ih]; omega

theorem sumTerms_foldl (env : Env) :
    ∀ (ms ts : List (Atom × Int)),
      sumTerms env (ms.foldl (fun acc (p : Atom × Int) => insertTerm p.1 p.2 acc) ts) =
        sumTerms env ts + sumTerms env ms := by
  intro ms
  induction ms with
  | nil => intro ts; simp [sumTerms]
  | cons head rest ih =>
    intro ts
    obtain ⟨a, k⟩ := head
    simp only [List.foldl_cons]
    rw [ih, sumTerms_insert]
    simp [sumTerms]; omega

theorem Lin.eval_add (env : Env) (l m : Lin) : (l.add m).eval env = l.eval env + m.eval env := by
  simp only [Lin.add, Lin.eval]
  rw [sumTerms_foldl]
  omega

theorem sumTerms_scale (env : Env) (c : Int) :
    ∀ ts, sumTerms env (ts.map fun (p : Atom × Int) => (p.1, p.2 * c)) = sumTerms env ts * c := by
  intro ts
  induction ts with
  | nil => simp [sumTerms]
  | cons head rest ih =>
    obtain ⟨a, k⟩ := head
    simp only [List.map_cons, sumTerms, ih, Int.add_mul]
    rw [Int.mul_assoc, Int.mul_comm c, ← Int.mul_assoc]

theorem Lin.eval_scale (env : Env) (l : Lin) (c : Int) : (l.scale c).eval env = l.eval env * c := by
  simp only [Lin.scale, Lin.eval]
  rw [sumTerms_scale, Int.add_mul]

theorem Lin.eval_sub (env : Env) (l m : Lin) : (l.sub m).eval env = l.eval env - m.eval env := by
  simp only [Lin.sub, Lin.eval_add, Lin.eval_scale]; omega

theorem Lin.eval_addConst (env : Env) (l : Lin) (c : Int) :
    (l.addConst c).eval env = l.eval env + c := by
  simp [Lin.addConst, Lin.eval]; omega

theorem Lin.eval_ofConst (env : Env) (c : Int) : (Lin.ofConst c).eval env = c := by
  simp [Lin.ofConst, Lin.eval, sumTerms]

theorem Lin.eval_atom (env : Env) (a : Atom) : (Lin.atom a).eval env = a.eval env := by
  simp [Lin.atom, Lin.eval, sumTerms]

def Lin.atomPlus (a : Atom) (c : Int) : Lin := ⟨c, [(a, 1)]⟩

theorem Lin.eval_atomPlus (env : Env) (a : Atom) (c : Int) :
    (Lin.atomPlus a c).eval env = a.eval env + c := by
  simp [Lin.atomPlus, Lin.eval, sumTerms]; omega

theorem sumTerms_nonzero (env : Env) :
    ∀ ts : List (Atom × Int), sumTerms env (ts.filter fun (p : Atom × Int) => p.2 != 0) =
      sumTerms env ts := by
  intro ts
  induction ts with
  | nil => simp [sumTerms]
  | cons head rest ih =>
    obtain ⟨a, k⟩ := head
    by_cases h : k = 0
    · subst h; simp [sumTerms, ih]
    · simp [h, sumTerms, ih]

theorem Lin.eval_offsetFrom (env : Env) (l : Lin) (a : Atom) (c : Int)
    (h : l.offsetFrom a = some c) : l.eval env = a.eval env + c := by
  unfold Lin.offsetFrom at h
  split at h
  · rename_i hz
    cases h
    have := sumTerms_nonzero env l.terms
    simp only [Lin.nonzero] at hz
    rw [hz] at this
    simp [sumTerms] at this
    simp [Lin.eval, ← this]; omega
  · cases h

theorem Lin.eval_constant (env : Env) (l : Lin) (c : Int)
    (h : l.constant? = some c) : l.eval env = c := by
  unfold Lin.constant? at h
  split at h
  · rename_i hz
    cases h
    have := sumTerms_nonzero env l.terms
    simp only [Lin.nonzero] at hz
    rw [hz] at this
    simp [sumTerms] at this
    simp [Lin.eval, ← this]
  · cases h

end ClamsCert
