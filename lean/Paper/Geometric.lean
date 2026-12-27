module

public import Paper.Arcs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Geometric sums, with separate estimates for a general row and the row at zero. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators ComplexConjugate Real

namespace HypercubeSieve.Spacing

open Cyclic

variable {M : ℕ} [NeZero M] {H T A : ℝ}

def geom (k : ZMod M) (X : ℕ) := ∑ j ∈ range X, wave k j

@[simp] theorem geom_zero (X : ℕ) : geom (0 : ZMod M) X = X := by
  simp [geom]

theorem geom_neg (k : ZMod M) (X : ℕ) : geom (-k) X = conj (geom k X) := by
  simp [geom, neg_wave]

theorem phase (k : ZMod M) :
    wave k 1 = Complex.exp (Complex.I * ((2 * π * posn k:ℝ):ℂ)) := by
  rw [wave, mul_one, ZMod.stdAddChar_apply, ZMod.toCircle_apply, posn]
  push_cast
  congr 1
  ring

theorem chord (k : ZMod M) :
    ‖wave k 1 - 1‖ = |2 * Real.sin (π * posn k)| := by
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show (2:ℝ) * π * posn k / 2 = π * posn k by ring]

theorem chord_lower {k : ZMod M} (h : posn k ≤ 1/2) :
    4 * posn k ≤ ‖wave k 1 - 1‖ := by
  rw [chord]
  have he := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  have hs := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (posn_nonneg k))
    (by linarith : π * posn k ≤ π/2)
  rw [show 2/π * (π * posn k) = 2 * posn k by field_simp] at hs
  exact (show 4 * posn k ≤ 2 * Real.sin (π * posn k) by linarith).trans (le_abs_self _)

theorem geom_identity (k : ZMod M) (X : ℕ) :
    geom k X * (wave k 1 - 1) = wave k X - 1 := by
  have he (j : ℕ) : wave k j = wave k 1 ^ j := by
    rw [wave, wave, mul_one, mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [geom, he, geom_sum_mul]

theorem geom_half {k : ZMod M} (hk : k ≠ 0) (h : posn k ≤ 1/2) (X : ℕ) :
    ‖geom k X‖ ≤ 1 / (2 * posn k) := by
  have hp := posn_pos hk
  have he : ‖geom k X‖ * (4 * posn k) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (chord_lower h) (norm_nonneg _)).trans ?_
    rw [← norm_mul, geom_identity]
    simpa [one_add_one_eq_two] using (norm_sub_le (wave k X) 1)
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem pair_half {k : ZMod M} (hh : 0 < H) (h : 1 ≤ H * posn k) (he : posn k ≤ 1/2)
    (X Y : ℕ) :
    ‖geom k X‖ * ‖geom k Y‖ ≤ H^2 * recipDiff (H * posn k) := by
  have hk : k ≠ 0 := by
    intro h0
    norm_num [h0, posn] at h
  have hk' := posn_pos hk
  refine (mul_le_mul (geom_half hk he X) (geom_half hk he Y) (norm_nonneg _)
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (recipDiff_lower h) (sq_nonneg H))
  field_simp
  norm_num

theorem pair {k : ZMod M} (hh : 0 < H) (hp : 1 ≤ H * posn k)
    (hn : 1 ≤ H * posn (-k)) (X Y : ℕ) :
    ‖geom k X‖ * ‖geom k Y‖ ≤ H^2 * (recipDiff (H * posn k) + recipDiff (H * posn (-k))) := by
  rw [mul_add]
  by_cases he : posn k ≤ 1/2
  · exact (pair_half hh hp he X Y).trans (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (recipDiff_nonneg (by linarith))))
  · have hk : k ≠ 0 := by
      intro h0
      norm_num [h0, posn] at hp
    have hne : posn (-k) ≤ 1/2 := by rw [posn_neg hk]; linarith
    have h := pair_half hh hn hne X Y
    rw [geom_neg, geom_neg, Complex.norm_conj, Complex.norm_conj] at h
    exact h.trans (le_add_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (recipDiff_nonneg (by linarith))))

/-- A row of the doubly averaged Gram matrix. A is the scaled initial gap. -/
theorem row (k : ZMod M) (hh : 0 < H) (ht : T^2 ≤ H) (ha : 1 ≤ A)
    (hp : ∀ j ∈ (band M T).erase k, A ≤ H * posn (j-k))
    (hn : ∀ j ∈ (band M T).erase k, A ≤ H * posn (k-j)) (X Y : ℕ) :
    ∑ j ∈ (band M T).erase k, ‖geom (j-k) X‖ * ‖geom (j-k) Y‖ ≤ 2 * H^2 / A := by
  let S := (band M T).erase k
  have h1 := recipSum S (fun j => j-k) hh (zero_lt_one.trans_le ha) hp
    (fun i hi j hj ne => by
      rw [sub_sub_sub_cancel_right]
      exact apart (mem_erase.mp hi).2 (mem_erase.mp hj).2 ne ht)
  have h2 := recipSum S (fun j => k-j) hh (zero_lt_one.trans_le ha) hn
    (fun i hi j hj ne => by
      rw [sub_sub_sub_cancel_left]
      exact apart (mem_erase.mp hj).2 (mem_erase.mp hi).2 ne.symm ht)
  calc
    _ ≤ ∑ j ∈ S, H^2 * (recipDiff (H * posn (j-k)) + recipDiff (H * posn (k-j))) :=
      sum_le_sum fun j hj => by
        simpa only [neg_sub] using pair hh (ha.trans (hp j hj))
          (by rw [neg_sub]; exact ha.trans (hn j hj)) X Y
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg _)).trans_eq ?_
      ring

theorem row_general {k : ZMod M} (hk : k ∈ band M T) (hh : 0 < H)
    (ht : T^2 ≤ H) (X Y : ℕ) :
    ∑ j ∈ (band M T).erase k, ‖geom (j-k) X‖ * ‖geom (j-k) Y‖ ≤ 2 * H^2 := by
  simpa using row k hh ht le_rfl
    (fun _ hj => apart (mem_erase.mp hj).2 hk (mem_erase.mp hj).1 ht)
    (fun _ hj => apart hk (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm ht) X Y

theorem row_origin (ht : 1 ≤ T) (h : T^2 ≤ H) (X : ℕ) :
    ∑ j ∈ (band M T).erase 0, ‖geom j X‖^2 ≤ 2 * H^2 / T := by
  have hh : 0 < H := lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le ht) _) h
  have hp (j : ZMod M) (hj : j ∈ (band M T).erase 0) : T ≤ H * posn (j-0) := by
    rw [sub_zero]
    exact from_zero (mem_erase.mp hj).1 (mem_erase.mp hj).2 h
  have hn (j : ZMod M) (hj : j ∈ (band M T).erase 0) : T ≤ H * posn (0-j) := by
    rw [zero_sub]
    exact from_zero (neg_ne_zero.mpr (mem_erase.mp hj).1)
      (by simpa [addOrderOf_neg] using (mem_erase.mp hj).2) h
  simpa only [sub_zero, ← sq] using row 0 hh h ht hp hn X X

end HypercubeSieve.Spacing
