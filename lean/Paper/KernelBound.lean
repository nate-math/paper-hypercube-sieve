module

public import Paper.KernelFloor

/-! The Poisson gap with all prefactors bounded by an absolute constant. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

def budget : ℝ := 4 * Real.exp 12

theorem budget_pos : 0 < budget := by unfold budget; positivity
theorem budget_one : 1 ≤ budget := by
  unfold budget
  linarith [Real.one_le_exp (show (0:ℝ) ≤ 12 by norm_num)]

namespace Saddle
variable {r l : ℕ} (a : Saddle r l)

theorem prefactor :
    √((l:ℝ)+1) * Real.exp (2*a.x+6) * denom r l ≤
      √r * (l:ℝ)^l * budget * l.succ.factorial * ((r:ℝ)^r)^2 *
        Real.exp (2*a.x-l-r) := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast a.hr
  have hs : √((r:ℝ)+1) ≤ 2 * √r := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith
  have hf := mul_le_mul (stirling_upper l) (stirling_upper r) (by positivity) (by positivity)
  have u := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ √((l:ℝ)+1) * Real.exp (2*a.x+6) * (l.factorial:ℝ)
      * (2 * Real.exp 4 * (r:ℝ)^r) by positivity)
  rw [denom]
  refine le_trans (le_of_eq ?_) (le_trans u ?_)
  · ring
  have e : Real.exp (2*a.x+6) * Real.exp 4 * Real.exp 1 * Real.exp 1 *
      Real.exp (-(l:ℝ)) * Real.exp (-(r:ℝ)) =
      Real.exp 12 * Real.exp (2*a.x-l-r) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  have v := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * (l:ℝ)^l * l.succ.factorial * ((r:ℝ)^r)^2 * Real.exp 12 *
        Real.exp (2*a.x-l-r) by positivity)
  refine le_trans (le_of_eq ?_) (le_trans v (le_of_eq ?_))
  · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← Real.sq_sqrt
      (show (0:ℝ) ≤ l+1 by positivity)]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    linear_combination 2 * (√((l:ℝ)+1))^2 * (l:ℝ)^l * l.factorial * ((r:ℝ)^r)^2 *
      √((r:ℝ)+1) * e
  · unfold budget
    ring

theorem floor_simple :
    r * a.y^(l+2*r) ≤ budget * l.succ.factorial * ((r:ℝ)^r)^2 *
        Real.exp (2*a.x-l-r) * kernel r l := by
  have hr := a.hr
  have hl : 0 < (l:ℝ)^l := by
    cases l with
    | zero => simp
    | succ n => positivity
  have h := a.kernel_scale.trans
    (mul_le_mul_of_nonneg_right a.prefactor (kernel_pos _ _).le)
  refine le_of_mul_le_mul_left ?_ (show 0 < √r * (l:ℝ)^l by positivity)
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

def ratio : ℝ := a.y/r
theorem ratio_one : 1 ≤ a.ratio :=
  (le_div_iff₀ (show (0:ℝ) < r by exact_mod_cast a.hr)).mpr (by simpa using a.ry)

/-- No unspecified dependence on the saddle, degree or mean. -/
theorem estimate :
    gap r l ≤ budget * Real.exp (2*a.x-l-r-(l+2*r:ℝ)*Real.log a.ratio) := by
  have hr := a.hr
  have hz : (0:ℝ) < a.ratio := lt_of_lt_of_le (by norm_num) a.ratio_one
  have hy := a.ypos
  have hk := kernel_pos r l
  have hlog : Real.exp ((l+2*r:ℝ)*Real.log a.ratio) = a.ratio^(l+2*r) := by
    rw [← Real.exp_log hz]
    rw [Real.log_exp, ← Real.exp_nat_mul]
    push_cast
    rfl
  rw [Real.exp_sub,hlog,gap,fac,ratio,div_pow]
  have h := a.floor_simple
  rw [pow_succ, pow_add (r:ℝ) l, mul_comm 2 r, pow_mul]
  field_simp
  convert h using 1 <;> ring

end Saddle


end HypercubeSieve.Counts
