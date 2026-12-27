module

public import Paper.Levels

/-!
# Separated points on a circle

Use the representative in [0,1) of a directed difference. On each
side of a fixed point we majorize by a telescoping reciprocal sum.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve.Spacing

variable {M : ℕ} [NeZero M] {H T A : ℝ}

def posn (k : ZMod M) : ℝ := (k.val : ℝ) / M

omit [NeZero M] in
theorem posn_nonneg (k : ZMod M) : 0 ≤ posn k := by unfold posn; positivity

theorem posn_pos {k : ZMod M} (hk : k ≠ 0) : 0 < posn k :=
  div_pos (Nat.cast_pos.mpr (ZMod.val_pos.mpr hk)) (Nat.cast_pos.mpr (NeZero.pos _))

theorem posn_lt_one (k : ZMod M) : posn k < 1 := by
  rw [posn, div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)), one_mul]
  exact_mod_cast k.val_lt

theorem posn_neg {k : ZMod M} (hk : k ≠ 0) : posn (-k) = 1 - posn k := by
  let _ : NeZero k := ⟨hk⟩
  rw [posn, posn, ZMod.val_neg_of_ne_zero, Nat.cast_sub (k.val_lt.le), sub_div,
    div_self (Nat.cast_ne_zero.mpr (NeZero.ne M))]

theorem posn_sub {j k : ZMod M} (h : posn j ≤ posn k) :
    posn (k-j) = posn k - posn j := by
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold posn at *
  rw [div_le_div_iff_of_pos_right hM] at h
  have he : j.val ≤ k.val := by exact_mod_cast h
  rw [ZMod.val_sub he, Nat.cast_sub he, sub_div]

/-- A nonzero point annihilated by n has directed distance at least 1/n. -/
theorem posn_lower {k : ZMod M} (hk : k ≠ 0) {n : ℕ} (hn : 0 < n) (h : n • k = 0) :
    1 ≤ (n:ℝ) * posn k := by
  have hd : M ∣ n * k.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact h
  have he := Nat.le_of_dvd (Nat.mul_pos hn (ZMod.val_pos.mpr hk)) hd
  rw [posn, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)), one_mul]
  exact_mod_cast he

def band (M : ℕ) [NeZero M] (T : ℝ) := univ.filter fun k : ZMod M => (addOrderOf k:ℝ) ≤ T

@[simp] theorem mem_band {k : ZMod M} : k ∈ band M T ↔ (addOrderOf k:ℝ) ≤ T := by
  simp [band]

theorem from_zero {k : ZMod M} (hk : k ≠ 0) (ht : k ∈ band M T) (h : T^2 ≤ H) :
    T ≤ H * posn k := by
  have ht' := mem_band.mp ht
  have ht0 := (Nat.cast_pos.mpr (order_pos k)).le.trans ht'
  have hd := (posn_lower hk (order_pos k) (addOrderOf_nsmul_eq_zero k)).trans
    (mul_le_mul_of_nonneg_right ht' (posn_nonneg _))
  calc
    T = T * 1 := (mul_one _).symm
    _ ≤ T * (T * posn k) := mul_le_mul_of_nonneg_left hd ht0
    _ ≤ H * posn k := by
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right h (posn_nonneg _)

theorem apart {k j : ZMod M} (hk : k ∈ band M T) (hj : j ∈ band M T) (hne : k ≠ j)
    (h : T^2 ≤ H) : 1 ≤ H * posn (k-j) := by
  have ht := mem_band.mp hk
  have hp : 0 ≤ T := (Nat.cast_pos.mpr (order_pos k)).le.trans ht
  have hm : (addOrderOf k * addOrderOf j) • (k-j) = 0 := by
    rw [smul_sub, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero,
      mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero, sub_zero]
  have hl : ((addOrderOf k * addOrderOf j : ℕ) : ℝ) ≤ H := by
    rw [Nat.cast_mul]
    exact (mul_le_mul ht (mem_band.mp hj) (by positivity) hp).trans ((sq T).ge.trans h)
  exact (posn_lower (sub_ne_zero.mpr hne) (Nat.mul_pos (order_pos k) (order_pos j)) hm).trans
    (mul_le_mul_of_nonneg_right hl (posn_nonneg _))

def recipDiff (t : ℝ) := 1 / t - 1 / (t+1)

theorem recipDiff_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ recipDiff t :=
  sub_nonneg.mpr (one_div_le_one_div_of_le ht (by linarith))

theorem recipDiff_lower {t : ℝ} (ht : 1 ≤ t) : 1 / (4*t^2) ≤ recipDiff t := by
  have ht' : 0 < t := by linarith
  rw [recipDiff, div_sub_div _ _ ht'.ne' (by positivity)]
  field_simp
  nlinarith

theorem telescope {ι : Type*} (S : Finset ι) (f : ι → ℝ) (ha : 0 < A)
    (hA : ∀ i ∈ S, A ≤ f i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i ≤ f j → f i + 1 ≤ f j) :
    ∑ i ∈ S, recipDiff (f i) ≤ 1 / A := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := S.exists_min_image f h
      have hp := ha.trans_le (hA i hi)
      rw [← sum_erase_add _ _ hi]
      have he : ∀ j ∈ S.erase i, f i + 1 ≤ f j := fun j hj =>
        hsep i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm (hmin j (mem_erase.mp hj).2)
      have hs := ih _ (erase_ssubset hi) (by linarith : 0 < f i + 1) he
        fun a h1 b h2 => hsep a (mem_erase.mp h1).2 b (mem_erase.mp h2).2
      unfold recipDiff at *
      linarith [one_div_le_one_div_of_le ha (hA i hi)]
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      positivity

theorem recipSum {ι : Type*} (S : Finset ι) (f : ι → ZMod M) (hh : 0 < H) (ha : 0 < A)
    (hA : ∀ i ∈ S, A ≤ H * posn (f i))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ H * posn (f i - f j)) :
    ∑ i ∈ S, recipDiff (H * posn (f i)) ≤ 1 / A := by
  refine telescope S _ ha hA fun i hi j hj hn hle => ?_
  have h := hsep j hj i hi hn.symm
  rw [posn_sub ((mul_le_mul_iff_right₀ hh).mp hle), mul_sub] at h
  linarith

end HypercubeSieve.Spacing
