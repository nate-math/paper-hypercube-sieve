module

public import Paper.Windows
public import Paper.Envelope

/-! Saving a square root of the maximum order in a linear average. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve.Spacing

open Cyclic

variable {M H X : ℕ} [NeZero M] {T : ℝ} {P : ZMod M → ℝ}

theorem linear_expand (hp : Band T (embed P)) (ht : 1 ≤ T) (X : ℕ) (a : ZMod M) :
    ((total X a P - (X:ℝ) * (𝔼 x, P x) : ℝ) : ℂ) =
      ∑ k ∈ (band M T).erase 0, geom k X * (wave k a * coef (embed P) k) := by
  have he : (total X a P:ℂ) =
      ∑ k ∈ band M T, geom k X * (wave k a * coef (embed P) k) := by
    unfold total
    rw [Complex.ofReal_sum]
    calc
      _ = ∑ t ∈ range X, ∑ k ∈ band M T, wave k (a+t) • coef (embed P) k :=
        sum_congr rfl fun t _ => (expand hp _).symm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [geom, sum_mul]
        exact sum_congr rfl fun t _ => by rw [smul_eq_mul, wave_add]; ring
  have h0 : (0:ZMod M) ∈ band M T := by simpa using ht
  rw [Complex.ofReal_sub, he, sum_erase_eq_sub h0, zero_wave,
    geom_zero, coef_embed_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Squared version of the linear estimate, valid with no lower bound on the mass. -/
theorem linear_square (hp : Band T (embed P)) (ht : 1 ≤ T)
    (h : T^2 ≤ (H:ℝ)) (X : ℕ) (a : ZMod M) :
    |total X a P - (X:ℝ) * (𝔼 x, P x)|^2 ≤
      (2 * (H:ℝ)^2 / T) * 𝔼 x, (P x)^2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, linear_expand hp ht X a]
  have ha : ∑ k ∈ (band M T).erase 0, ‖coef (embed P) k‖^2 ≤ 𝔼 x, (P x)^2 := by
    rw [parseval_real]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, wave_norm, one_mul]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (row_origin ht h X) ha (sum_nonneg fun _ _ => sq_nonneg _)
      (by have := zero_lt_one.trans_le ht; positivity))

theorem linear (hp : Band T (embed P)) (ht : 1 ≤ T) (h : T^2 ≤ (H:ℝ)) (hx : 0 < X)
    (a : ZMod M) (hm : 1/T ≤ 𝔼 x, (P x)^2) :
    |window X a P - (𝔼 x, P x)| ≤ (3 * (H:ℝ) / X) * 𝔼 x, (P x)^2 := by
  have hx' := (Nat.cast_pos.mpr hx : (0:ℝ) < X)
  rw [window_div, div_sub' hx'.ne', abs_div, abs_of_pos hx',
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right hx']
  have hn : 0 ≤ 𝔼 x, (P x)^2 := expect_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  refine (linear_square hp ht h _ _).trans ?_
  rw [div_eq_mul_one_div]
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*(H:ℝ)^2 by positivity)) hn
  exact hb.trans (by nlinarith [sq_nonneg ((H:ℝ) * (𝔼 x, (P x)^2))])

end HypercubeSieve.Spacing
