import ClamsArm.Semantics

namespace ClamsCert

open ClamsArm

def W : Int := 2 ^ 64

def Cg (x y : Int) : Prop := x % W = y % W

theorem W_pos : (0 : Int) < W := by decide

theorem Cg.refl (x : Int) : Cg x x := rfl

theorem Cg.symm {x y : Int} (h : Cg x y) : Cg y x := Eq.symm h

theorem Cg.trans {x y z : Int} (h₁ : Cg x y) (h₂ : Cg y z) : Cg x z := Eq.trans h₁ h₂

theorem Cg.mul_const {a b : Int} (h : Cg a b) (c : Int) : Cg (a * c) (b * c) := by
  unfold Cg at *
  rw [Int.mul_emod, h, ← Int.mul_emod]

theorem toNat_shiftLeft (x : BitVec 64) (n : Nat) :
    Cg ((x <<< n).toNat) (x.toNat * 2 ^ n) := by
  unfold Cg W
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hp : ((x.toNat * 2 ^ n : Nat) : Int) = (x.toNat : Int) * 2 ^ n := by norm_cast
  rw [Int.natCast_emod, hp]
  exact Int.emod_emod_of_dvd _ (by simp)

theorem Cg.add {a b c d : Int} (h₁ : Cg a b) (h₂ : Cg c d) : Cg (a + c) (b + d) := by
  unfold Cg at *
  rw [Int.add_emod, h₁, h₂, ← Int.add_emod]

theorem Cg.sub {a b c d : Int} (h₁ : Cg a b) (h₂ : Cg c d) : Cg (a - c) (b - d) := by
  unfold Cg at *
  rw [Int.sub_emod, h₁, h₂, ← Int.sub_emod]

theorem Cg.neg {a b : Int} (h : Cg a b) : Cg (-a) (-b) := by
  simpa using (Cg.refl 0).sub h

theorem Cg.add_W (a : Int) : Cg (a + W) a := by
  unfold Cg; simp

theorem Cg.eq {x y : Int} (h : Cg x y) (hx : 0 ≤ x) (hx' : x < W) (hy : 0 ≤ y) (hy' : y < W) :
    x = y := by
  unfold Cg at h
  rwa [Int.emod_eq_of_lt hx hx', Int.emod_eq_of_lt hy hy'] at h

theorem toNat_lt (v : BitVec 64) : (v.toNat : Int) < W := by
  have := v.isLt
  unfold W; omega

theorem toNat_add (a b : BitVec 64) : Cg ((a + b).toNat) (a.toNat + b.toNat) := by
  unfold Cg W
  rw [BitVec.toNat_add]
  omega

theorem toNat_sub (a b : BitVec 64) : Cg ((a - b).toNat) ((a.toNat : Int) - b.toNat) := by
  unfold Cg W
  rw [BitVec.toNat_sub]
  have hb := b.isLt
  omega

theorem toNat_ofNat (n : Nat) : Cg ((BitVec.ofNat 64 n).toNat) n := by
  unfold Cg W
  simp only [BitVec.toNat_ofNat]
  omega

theorem toNat_ofInt (i : Int) : Cg ((BitVec.ofInt 64 i).toNat) i := by
  unfold Cg W
  rw [BitVec.toNat_ofInt]
  have h : (0 : Int) ≤ i % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  simp only [Int.natCast_pow]
  rw [Int.toNat_of_nonneg (by simpa using h)]
  simp

theorem toNat_not (a : BitVec 64) : Cg ((~~~a).toNat) (-(a.toNat : Int) - 1) := by
  unfold Cg W
  rw [BitVec.toNat_not]
  have := a.isLt
  omega

theorem readBytes_congr (mem mem' : BitVec 64 → BitVec 8) :
    ∀ (n : Nat) (a : BitVec 64), (∀ i < n, mem' (a + BitVec.ofNat 64 i) = mem (a + BitVec.ofNat 64 i)) →
      readBytes mem' a n = readBytes mem a n := by
  intro n
  induction n with
  | zero => intro a _; rfl
  | succ k ih =>
    intro a h
    simp only [readBytes]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    rw [h0, ih (a + 1)]
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) by
      rw [BitVec.ofNat_add, BitVec.add_comm]; rfl]

theorem writeBytes_other (mem : BitVec 64 → BitVec 8) (v : BitVec 64) :
    ∀ (n : Nat) (a b : BitVec 64), (∀ i < n, b ≠ a + BitVec.ofNat 64 i) →
      writeBytes mem a v n b = mem b := by
  intro n
  induction n generalizing v with
  | zero => intro a b _; rfl
  | succ k ih =>
    intro a b h
    simp only [writeBytes]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ih]
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) by
      rw [BitVec.ofNat_add, BitVec.add_comm]; rfl]

theorem read_write_same (mem : BitVec 64 → BitVec 8) (a v : BitVec 64) :
    readBytes (writeBytes mem a v 8) a 8 = v := by
  simp only [readBytes, writeBytes, BitVec.add_assoc]
  simp (config := {decide := true})
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have k1 : i - 8 < 64 := by omega
  have k2 : i - 8 - 8 < 64 := by omega
  have k3 : i - 8 - 8 - 8 < 64 := by omega
  have k4 : i - 8 - 8 - 8 - 8 < 64 := by omega
  have k5 : i - 8 - 8 - 8 - 8 - 8 < 64 := by omega
  have k6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 64 := by omega
  by_cases h0 : i < 8
  · simp [hi, k1, k2, k3, k4, k5, k6, h0]
  by_cases h1 : i < 16
  · simp [hi, k1, k2, k3, k4, k5, k6, h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h2 : i < 24
  · simp [hi, k1, k2, k3, k4, k5, k6, h0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  by_cases h3 : i < 32
  · simp [hi, k1, k2, k3, k4, k5, k6, h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 < 8 by omega,
      show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases h4 : i < 40
  · simp [hi, k1, k2, k3, k4, k5, k6, h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 < 8 by omega, show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases h5 : i < 48
  · simp [hi, k1, k2, k3, k4, k5, k6, h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases h6 : i < 56
  · simp [hi, k1, k2, k3, k4, k5, k6, h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [hi, k1, k2, k3, k4, k5, k6, h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 64 by omega]

end ClamsCert
