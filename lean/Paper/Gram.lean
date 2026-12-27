module

public import Paper.Geometric
public import Paper.Polynomials

/-!
# The squared norm with averaged endpoints

We estimate the diagonal and the off-diagonal part separately.
All sums are finite. The sample may cross the period boundary.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators InnerProductSpace

namespace HypercubeSieve.Spacing

open Cyclic

section Matrix

variable {ι : Type*} [DecidableEq ι]

theorem off_diag (S : Finset ι) (f : ι → ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j =
      (∑ i ∈ S, ∑ j ∈ S, f i j) - ∑ i ∈ S, f i i := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ hi => sum_erase_eq_sub hi

theorem off_swap (S : Finset ι) (f : ι → ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i := by
  rw [off_diag S f, off_diag S (fun i j => f j i), sum_comm]

theorem gram_bound (S : Finset ι) (v : ι → ℝ) (m a : ι → ι → ℝ) {R : ℝ}
    (hs : ∀ i j, m i j = m j i) (hr : ∀ i ∈ S, ∑ j ∈ S.erase i, m i j ≤ R)
    (ha : ∀ i j, |a i j| ≤ (m i j * (v i)^2 + m i j * (v j)^2)/2) :
    |(∑ i ∈ S, ∑ j ∈ S, a i j) - ∑ i ∈ S, a i i| ≤ R * ∑ i ∈ S, (v i)^2 := by
  have hrow : ∑ i ∈ S, ∑ j ∈ S.erase i, m i j * (v i)^2 ≤ R * ∑ i ∈ S, (v i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr _ hi) (sq_nonneg _)
  have hcol : ∑ i ∈ S, ∑ j ∈ S.erase i, m i j * (v j)^2 ≤ R * ∑ i ∈ S, (v i)^2 := by
    rw [off_swap S (fun i j => m i j * (v j)^2)]
    exact le_trans (le_of_eq (sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => congrArg (· * (v i)^2) (hs j i))) hrow
  rw [← off_diag]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ha i j)).trans ?_)
  simp only [← sum_div, sum_add_distrib]
  linarith

end Matrix

variable {M : ℕ} [NeZero M] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : ℝ}

def kernel (a k : ZMod M) (H X : ℕ) : ℂ := wave k a * geom k H * geom k X

theorem norm_kernel (a k : ZMod M) (H X : ℕ) :
    ‖kernel a k H X‖ = ‖geom k H‖ * ‖geom k X‖ := by
  simp [kernel]

theorem kernel_symm (a k j : ZMod M) (H X : ℕ) :
    ‖kernel a (j-k) H X‖ = ‖kernel a (k-j) H X‖ := by
  rw [norm_kernel, norm_kernel, ← neg_sub j k, geom_neg, geom_neg,
    Complex.norm_conj, Complex.norm_conj]

theorem kernel_entry (a k j : ZMod M) (H X : ℕ) (u v : E) :
    |(kernel a (j-k) H X * ⟪u,v⟫_ℂ).re| ≤
      (‖kernel a (j-k) H X‖ * ‖u‖^2 + ‖kernel a (j-k) H X‖ * ‖v‖^2)/2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, ← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u‖-‖v‖)])) (norm_nonneg _)

theorem kernel_sum (a k : ZMod M) (H X : ℕ) (c : ℂ) :
    ∑ u ∈ range H, ∑ t ∈ range X, (wave k (a + u + t) * c).re =
      (kernel a k H X * c).re := by
  simp only [kernel, geom, wave_add, ← Complex.re_sum, ← sum_mul, ← mul_sum]

theorem kernel_diag (a : ZMod M) (H X : ℕ) (u : E) :
    (kernel a 0 H X * ⟪u,u⟫_ℂ).re = (H:ℝ)*X * ‖u‖^2 := by
  rw [← norm_sq_complex]
  simp only [kernel, zero_wave, geom_zero, one_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expand {P : ZMod M → E} (hp : Band T P) (a : ZMod M) :
    ∑ k ∈ band M T, wave k a • coef P k = P a := by
  refine (sum_subset (subset_univ _) ?_).trans (congrFun (inversion P) a)
  intro k _ hk
  rw [hp k (lt_of_not_ge (fun h => hk (mem_band.mpr h))), smul_zero]

theorem period_sum {P : ZMod M → E} (hp : Band T P) :
    ∑ k ∈ band M T, ‖coef P k‖^2 = 𝔼 x, ‖P x‖^2 := by
  rw [parseval]
  refine sum_subset (subset_univ _) fun k _ hk => ?_
  rw [hp k (lt_of_not_ge (fun h => hk (mem_band.mpr h)))]
  simp

theorem expand_sq {P : ZMod M → E} (hp : Band T P) (x : ZMod M) :
    ‖P x‖^2 = ∑ k ∈ band M T, ∑ j ∈ band M T,
      (wave (j-k) x * ⟪coef P k, coef P j⟫_ℂ).re := by
  rw [show ‖P x‖^2 = (⟪P x, P x⟫_ℂ).re by rw [← norm_sq_complex, Complex.ofReal_re],
    ← expand hp x, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.re_sum,
    sub_eq_add_neg, add_wave, neg_wave, mul_assoc]

theorem commute_four {ι κ α β : Type*} (s : Finset ι) (t : Finset κ)
    (u : Finset α) (v : Finset β) (f : ι → κ → α → β → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, ∑ l ∈ v, f i j k l =
      ∑ k ∈ u, ∑ l ∈ v, ∑ i ∈ s, ∑ j ∈ t, f i j k l := by
  simp_rw [sum_comm (s := t) (t := u)]
  rw [sum_comm (s := s) (t := u)]
  simp_rw [sum_comm (s := t) (t := v), sum_comm (s := s) (t := v)]

theorem averaged_square {P : ZMod M → E} (hp : Band T P) {H : ℕ} (hh : 0 < H)
    (ht : T^2 ≤ (H:ℝ)) (X : ℕ) (a : ZMod M) :
    |(∑ u ∈ range H, ∑ t ∈ range X, ‖P (a + u + t)‖^2) -
      (H:ℝ)*X * (𝔼 x, ‖P x‖^2)| ≤ 2*(H:ℝ)^2 * (𝔼 x, ‖P x‖^2) := by
  simp_rw [expand_sq hp (a + _ + _)]
  rw [commute_four]
  simp_rw [kernel_sum]
  have h := gram_bound (band M T) (fun i => ‖coef P i‖)
    (fun i j => ‖kernel a (j-i) H X‖)
    (fun i j => (kernel a (j-i) H X * ⟪coef P i, coef P j⟫_ℂ).re)
    (fun i j => kernel_symm a i j H X)
    (R := 2*(H:ℝ)^2)
    (fun i hi => by simp_rw [norm_kernel]; exact row_general hi (Nat.cast_pos.mpr hh) ht H X)
    (fun i j => kernel_entry a i j H X _ _)
  simpa only [sub_self, kernel_diag, ← mul_sum, period_sum hp] using h

end HypercubeSieve.Spacing
