namespace Clams

inductive Op where
  | add | sub | mul | div | mod
  | lsl | lsr | asr
  | and | or | xor | andNot
  | zext | sext | clz
  | atleast | atmost | umulh
  deriving DecidableEq, Repr, Inhabited

inductive Term where
  | empty
  | imm (value : Int)
  | sym (name : String)
  | bin (op : Op) (left right : Term)
  deriving DecidableEq, Repr, Inhabited

inductive Rel where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr, Inhabited

structure Cmp where
  rel : Rel
  left : Term
  right : Term
  deriving DecidableEq, Repr, Inhabited

abbrev Valuation := String → Int

namespace Bits

def land : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (m - (m &&& n))
  | .negSucc m, .ofNat n => .ofNat (n - (n &&& m))
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

def lnot (a : Int) : Int := -a - 1

def lor (a b : Int) : Int := lnot (land (lnot a) (lnot b))

def lxor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

def zext (bits : Nat) (a : Int) : Int := a % (2 ^ bits : Int)

def sext (bits : Nat) (a : Int) : Int :=
  let u := zext bits a
  if bits = 0 then 0 else if u ≥ (2 ^ (bits - 1) : Int) then u - 2 ^ bits else u

def clz (bits : Nat) (a : Int) : Int :=
  let u := (zext bits a).toNat
  if u = 0 then bits else (bits : Int) - (Nat.log2 u + 1 : Nat)

end Bits

def Op.apply : Op → Int → Int → Option Int
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => some (a / b)
  | .mod, a, b => some (a % b)
  | .lsl, a, k => if k < 0 then none else some (a * 2 ^ k.toNat)
  | .lsr, a, k => if k < 0 then none else some (Bits.zext 64 a / 2 ^ k.toNat)
  | .asr, a, k => if k < 0 then none else some (Bits.sext 64 a / 2 ^ k.toNat)
  | .and, a, b => some (Bits.land a b)
  | .or, a, b => some (Bits.lor a b)
  | .xor, a, b => some (Bits.lxor a b)
  | .andNot, a, b => some (Bits.land a (Bits.lnot b))
  | .zext, a, w => if 0 < w ∧ w ≤ 64 then some (Bits.zext w.toNat a) else none
  | .sext, a, w => if 0 < w ∧ w ≤ 64 then some (Bits.sext w.toNat a) else none
  | .clz, a, w => if w = 32 ∨ w = 64 then some (Bits.clz w.toNat a) else none
  | .atleast, a, b => some (max a b)
  | .atmost, a, b => some (min a b)
  | .umulh, a, b => some (Bits.zext 64 a * Bits.zext 64 b / 2 ^ 64)

def Term.eval (θ : Valuation) : Term → Option Int
  | .empty => some 0
  | .imm n => some n
  | .sym s => some (θ s)
  | .bin op l r => do op.apply (← l.eval θ) (← r.eval θ)

def Term.symbols : Term → List String
  | .empty | .imm _ => []
  | .sym s => [s]
  | .bin _ l r => l.symbols ++ r.symbols

def Rel.holds : Rel → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)

def Rel.negate : Rel → Rel
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne | .ne => .eq

def Cmp.eval (θ : Valuation) (c : Cmp) : Option Bool := do
  some (c.rel.holds (← c.left.eval θ) (← c.right.eval θ))

def Cmp.Holds (θ : Valuation) (c : Cmp) : Prop := c.eval θ = some true

def Cmp.Assumed (θ : Valuation) (c : Cmp) : Prop := c.eval θ ≠ some false

instance (θ : Valuation) (c : Cmp) : Decidable (c.Holds θ) :=
  inferInstanceAs (Decidable (_ = _))

instance (θ : Valuation) (c : Cmp) : Decidable (c.Assumed θ) :=
  inferInstanceAs (Decidable (¬ _ = _))

def Cmp.negate (c : Cmp) : Cmp := { c with rel := c.rel.negate }

instance : OfNat Term n := ⟨.imm n⟩
instance : Coe String Term := ⟨.sym⟩
instance : Add Term := ⟨.bin .add⟩
instance : Sub Term := ⟨.bin .sub⟩
instance : Mul Term := ⟨.bin .mul⟩
instance : Div Term := ⟨.bin .div⟩
instance : Mod Term := ⟨.bin .mod⟩

def Term.lt (a b : Term) : Cmp := ⟨.lt, a, b⟩
def Term.le (a b : Term) : Cmp := ⟨.le, a, b⟩
def Term.gt (a b : Term) : Cmp := ⟨.gt, a, b⟩
def Term.ge (a b : Term) : Cmp := ⟨.ge, a, b⟩
def Term.eq (a b : Term) : Cmp := ⟨.eq, a, b⟩
def Term.ne (a b : Term) : Cmp := ⟨.ne, a, b⟩

end Clams
