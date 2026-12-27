module

public import Paper.Moment

/-!
# The optimal continuation budget at fixed rank

For nonnegative u_j with product of (1+u_j) fixed, the cost of a
failure is largest when the logarithmic costs are equal. Missing
entries are padded with ones in the product.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Cube

variable {ι : Type*} {r : ℕ} {x y : ℝ}

theorem stretch_log (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (2*x-1) * (Real.log (2*y-1) - Real.log (2*x-1)) ≤
      2*x * (Real.log y - Real.log x) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hx₂ : 0 < 2*x-1 := by linarith
  have hy₂ : 0 < 2*y-1 := by linarith
  have ha := Real.log_le_sub_one_of_pos (div_pos hx' hy')
  rw [Real.log_div hx'.ne' hy'.ne'] at ha
  have hb := Real.log_le_sub_one_of_pos (div_pos (mul_pos hy₂ hx') (mul_pos hx₂ hy'))
  rw [Real.log_div (mul_pos hy₂ hx').ne' (mul_pos hx₂ hy').ne',
      Real.log_mul hy₂.ne' hx'.ne', Real.log_mul hx₂.ne' hy'.ne'] at hb
  have hc := mul_le_mul_of_nonneg_left hb hx₂.le
  rw [show (2*x-1)*((2*y-1)*x/((2*x-1)*y)-1) = 1-x/y by field_simp; ring] at hc
  linarith

theorem stretch (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 1 ≤ f i)
    (hr : S.card ≤ r) (hx : 1 ≤ x) (ha : ∏ i ∈ S, f i ≤ x^r) :
    ∏ i ∈ S, (2*f i-1) ≤ (2*x-1)^r := by
  have hx' : 0 < x := by linarith
  have hx₂ : 0 < 2*x-1 := by linarith
  have hp (i) (hi : i ∈ S) : 0 < f i := zero_lt_one.trans_le (hf i hi)
  have hp' (i) (hi : i ∈ S) : 0 < 2*f i-1 := by linarith [hf i hi]
  rw [← Real.log_le_log_iff (prod_pos hp') (pow_pos hx₂ _),
    Real.log_prod (fun i hi => (hp' i hi).ne'), Real.log_pow]
  rw [← Real.log_le_log_iff (prod_pos hp) (pow_pos hx' _),
    Real.log_prod (fun i hi => (hp i hi).ne'), Real.log_pow] at ha
  have hb := sum_le_sum (s := S) (fun i hi => stretch_log hx (hf i hi))
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hb
  have hc := stretch_log hx (le_refl 1)
  norm_num at hc
  have hd := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (Nat.cast_le.mpr hr : (S.card:ℝ) ≤ r))
  apply le_of_mul_le_mul_left _ hx₂
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*x by linarith)]

theorem gap_mono (r : ℕ) (hx : 1 ≤ x) (hy : x ≤ y) :
    (2*x-1)^r - 2*x^r ≤ (2*y-1)^r - 2*y^r := by
  have ht : 0 ≤ x := by linarith
  have ht' : 0 ≤ y := by linarith
  have ha : (∑ i ∈ range r, y^i*x^(r-1-i)) ≤
      ∑ i ∈ range r, (2*y-1)^i*(2*x-1)^(r-1-i) := by
    exact sum_le_sum fun i _ => mul_le_mul
      (pow_le_pow_left₀ ht' (by linarith) _) (pow_le_pow_left₀ ht (by linarith) _)
      (by positivity) (pow_nonneg (by linarith) _)
  have hb := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ (2*y-1)-(2*x-1) by linarith)
  rw [geom_sum₂_mul,
    show 2*y-1-(2*x-1) = (y-x)*2 by ring, ← mul_assoc, geom_sum₂_mul] at hb
  linarith

def rankCost (r : ℕ) (x : ℝ) := (4*x-3)^r - 2*(2*x-1)^r + x^r

theorem rank_group (S : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hr : S.card ≤ r)
    (hr' : 0 < r) (hx : 1 ≤ x) (ha : gen u S 1 ≤ x^r) :
    gen u S 4 ≤ (4*x-3)^r ∧ failure u S ≤ rankCost r x := by
  have h₁ : 1 ≤ gen u S 2 :=
    one_le_prod₀ fun i _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (hu i))
  have h₂ : gen u S 2 ≤ (2*x-1)^r := by
    convert stretch S (fun i => 1+1*u i)
      (fun i _ => le_add_of_nonneg_right (by simpa using hu i)) hr hx ha using 1
    refine prod_congr rfl fun i _ => ?_
    ring
  let y := gen u S 2 ^ (r:ℝ)⁻¹
  have hy : 1 ≤ y := Real.one_le_rpow h₁ (by positivity)
  have he : y^r = gen u S 2 := Real.rpow_inv_natCast_pow (zero_le_one.trans h₁) hr'.ne'
  have h₃ : y ≤ 2*x-1 := (pow_le_pow_iff_left₀ (by linarith) (by linarith) hr'.ne').mp
    (he.trans_le h₂)
  have h₄ : gen u S 4 ≤ (2*y-1)^r := by
    convert stretch S (fun i => 1+2*u i)
      (fun i _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (hu i))) hr hy he.ge using 1
    refine prod_congr rfl fun i _ => ?_
    ring
  have hm := gap_mono r hy h₃
  rw [show 2*(2*x-1)-1 = 4*x-3 by ring, he] at hm
  refine ⟨h₄.trans (pow_le_pow_left₀ (by linarith) (by linarith) _), ?_⟩
  rw [failure, rankCost]
  linarith

end HypercubeSieve.Cube
