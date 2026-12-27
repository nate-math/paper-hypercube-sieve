module

public import Paper.Stack

/-! Lower bound for the complete Charlier kernel using a sum over neighbouring degrees. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

namespace Saddle
variable {r l i j : ℕ} (a : Saddle r l)

def peak : ℝ := (√r * (Real.exp (-a.x-3) * a.x^l * a.y^r))^2
def denom (r l : ℕ) : ℝ :=
  (l.factorial:ℝ)^2 * (2 * Real.exp 4 * (r.factorial * (r:ℝ)^r))

theorem span_term (hj : j+i=r) (hi : i ≤ span r l) :
    a.peak ≤ denom r l * term r l j := by
  have hr := a.hr
  have hx := a.hx
  have hy := a.ypos
  have huv := a.lower_value hj
    ((Real.le_sqrt (by positivity) (by positivity)).mpr (span_r hi))
  have he : a.y^(j+i) = a.y^r := by rw [hj]
  rw [pow_add] at he
  have hp : a.peak ≤ (l.factorial * value r l j * a.y^i)^2 := by
    unfold peak
    apply pow_le_pow_left₀ (by positivity)
    rw [← he, ← mul_assoc, ← mul_assoc]
    rw [mul_assoc (√r)]
    exact mul_le_mul_of_nonneg_right huv (by positivity)
  have h' : (a.y^i) ^ 2 * (j.factorial * (r:ℝ)^j) ≤ 2 * Real.exp 4 * (r.factorial * (r:ℝ)^r) := by
    have hm := factorial_stack hr hj (span_r hi)
    calc
      _ ≤ ((r:ℝ)^i * Real.exp 2)^2 * (j.factorial * (r:ℝ)^j) := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (a.span_pow hi) 2) (by positivity)
      _ = (r:ℝ)^i * j.factorial * (Real.exp 4 * (r:ℝ)^r) := by
        have hpow : (r:ℝ)^r = (r:ℝ)^j * (r:ℝ)^i := by rw [← pow_add,hj]
        rw [hpow,show Real.exp 4 = Real.exp 2 ^ 2 by
          rw [← Real.exp_nat_mul]; norm_num]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring)
  refine hp.trans ?_
  rw [denom,term_value]
  have ht := mul_le_mul_of_nonneg_left h' (sq_nonneg (value r l j))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_eq_of_le _ (le_trans (mul_le_mul_of_nonneg_left ht
    (sq_nonneg (l.factorial:ℝ))) (le_of_eq (by ring)))
  ring

theorem kernel_floor :
    √((r:ℝ)/(l+1)) * a.peak ≤ denom r l * kernel r l := by
  have hr := a.hr
  have hsr := span_le (show span r l ≤ span r l from le_rfl)
  have hs : √((r:ℝ)/(l+1)) ≤ ((span r l + 1 : ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  unfold kernel
  rw [← sum_range_reflect (term r l), mul_sum]
  calc
    _ ≤ ∑ _ ∈ range (span r l+1), a.peak := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ ≤ ∑ i ∈ range (span r l+1), denom r l * term r l (r+1-1-i) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ span r l := by simpa using hi
      exact a.span_term (by omega) h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun i _ _ => mul_nonneg (by unfold denom; positivity) (term_nn ..)

theorem kernel_scale :
    √r * r * (l:ℝ)^l * a.y^(l+2*r) ≤
      √((l:ℝ)+1) * Real.exp (2*a.x+6) * denom r l * kernel r l := by
  have hu := mul_le_mul_of_nonneg_left a.kernel_floor
    (show 0 ≤ √((l:ℝ)+1) * Real.exp (2*a.x+6) by positivity)
  rw [← mul_assoc _ (denom r l)] at hu
  refine le_trans ?_ hu
  have he : Real.exp (2*a.x+6) * Real.exp (-a.x-3)^2 = 1 := by
    rw [← exp_nat_mul,← exp_add]; push_cast; ring_nf; exact exp_zero
  rw [peak,Real.sqrt_div (by positivity)]
  have hx : (a.x^l)^2 = (l:ℝ)^l * a.y^l := by rw [← pow_mul,Nat.mul_comm,pow_mul,a.xsq,mul_pow]
  have h0 : 0 < √((l:ℝ)+1) := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,mul_pow,hx,
    pow_add,mul_comm 2 r,pow_mul]
  field_simp
  rw [mul_assoc _ (Real.exp (2*a.x+6)), he, mul_one]

end Saddle


end HypercubeSieve.Counts
