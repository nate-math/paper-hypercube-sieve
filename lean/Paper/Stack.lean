module

public import Paper.Saddle

/-! A uniform lower bound from the neighbouring degrees of the kernel. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

private theorem factorial_aux {i j r : ℕ} (h : j+i=r) :
    (r:ℝ)^i * (j.factorial:ℝ) * (2*r - i*(i-1:ℝ)) ≤ 2*r*(r.factorial:ℝ) := by
  induction i generalizing j with
  | zero => simp at h; subst j; simp [mul_comm]
  | succ i ih =>
    have hp := ih (j := j+1) (by omega)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hp
    refine le_trans ?_ hp
    rw [Nat.cast_succ,pow_succ]
    have hi : 0 ≤ i*(i-1:ℝ) := by
      cases i with
      | zero => simp
      | succ i => push_cast; nlinarith
    have he : (j:ℝ)+1 = r - i := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (show j+1+i = r from by omega)
    rw [he]
    linear_combination (r:ℝ)^i * (j.factorial:ℝ) * i * hi

theorem factorial_stack {i j r : ℕ} (hr : 0 < r) (h : j+i=r) (hi : (i:ℝ)^2 ≤ r) :
    (r:ℝ)^i * j.factorial ≤ 2 * r.factorial := by
  have u : (r:ℝ) ≤ 2*r-i*(i-1:ℝ) := by nlinarith
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < r by exact_mod_cast hr)
  exact (mul_le_mul_of_nonneg_left u (by positivity)).trans
    ((factorial_aux h).trans_eq (by ring))

namespace Saddle
variable {r l i j : ℕ} (a : Saddle r l)

def span (r l : ℕ) := ⌊√((r:ℝ)/(l+1))⌋₊

theorem span_sq (hi : i ≤ span r l) : (i:ℝ)^2 * (l+1:ℝ) ≤ r := by
  rw [← le_div_iff₀ (by positivity), ← Real.le_sqrt (by positivity) (by positivity)]
  exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))

theorem span_r (hi : i ≤ span r l) : (i:ℝ)^2 ≤ r := by
  nlinarith [span_sq hi, show 0 ≤ (i:ℝ)^2*l by positivity]

theorem span_le (hi : i ≤ span r l) : i ≤ r := by
  have h : i^2 ≤ r := by exact_mod_cast span_r hi
  exact (Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) _).trans h

theorem span_x (hi : i ≤ span r l) : (i:ℝ)*a.x ≤ 2*r := by
  by_cases h : i = 0
  · simp [h]
  have hsq := span_sq hi
  have hr : (0:ℝ) < r := by exact_mod_cast a.hr
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hl : (l:ℝ) ≤ r := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (i:ℝ)^2 by nlinarith)
      (show (0:ℝ) ≤ l+1 by positivity)]
  have hx : a.x ≤ 2*r := by
    have hx' := a.xsq
    have hub := mul_le_mul_of_nonneg_right hl a.ypos.le
    unfold y at hx' hub
    nlinarith
  have ub : (i:ℝ)^2 * l ≤ r := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right ub a.ypos.le
  rw [mul_assoc, ← a.xsq, ← mul_pow] at hmul
  unfold y at hmul
  nlinarith

theorem span_pow (hi : i ≤ span r l) :
    a.y^i ≤ (r:ℝ)^i * Real.exp 2 := by
  have hr : (0:ℝ) < r := by exact_mod_cast a.hr
  have h : a.y ≤ r * Real.exp (a.x/r) := by
    have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a.x/r)) hr.le
    rw [mul_add,mul_div_cancel₀ _ hr.ne',mul_one,add_comm] at u
    exact u
  refine (pow_le_pow_left₀ a.ypos.le h i).trans ?_
  rw [mul_pow, ← exp_nat_mul, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_iff₀ hr).mpr (a.span_x hi)))
    (by positivity)

end Saddle


end HypercubeSieve.Counts
