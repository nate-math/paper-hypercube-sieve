module

public import Paper.RareBlocks
public import Paper.Delta

/-! Relative error for rare survivors in a translated interval. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real ProgressionSieve
variable {X : ℕ} {Y ε c : ℝ}

theorem effective_lower (hy : 1 < Y) (hx : Y ≤ (X:ℝ)) (he : 0 < ε)
    (hly : 12/ε ≤ Real.log Y) :
    (1-ε/2)*rho X Y ≤ effective X Y := by
  have hl := Real.log_pos hy
  rw [div_le_iff₀ he] at hly
  rw [effective,le_div_iff₀ (by positivity),← rho_mul X hy]
  have hh : (1-ε/2)*(Real.log Y+6) ≤ Real.log Y := by linarith
  exact le_trans (le_of_eq (by ring : (1-ε/2) * rho X Y * (Real.log Y + 6) =
    (1-ε/2) * (Real.log Y + 6) * rho X Y))
      ((mul_le_mul_of_nonneg_right hh (rho_pos hy hx).le).trans_eq (by ring))

namespace GroupedTests
variable {a : Tests} {m M N : ℕ} (g : GroupedTests a m M Y)
include g

theorem short_moduli (hM : 0 < M) (hy : 2 ≤ Y) (hx : Y ≤ (X:ℝ)) (hny : Y ≤ (N:ℝ))
    (hc : c ≤ Real.log 2) (z : ℤ) :
    |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
      N.factorial * avg (window M 0) (miss a m) * Real.exp (-(c * rho X Y)) := by
  have hy' : 1 < Y := by linarith
  have hx' := zero_lt_one.trans (hy'.trans_le hx)
  have hu (i) (hi : i ∈ g.S) : id i ≤ N := Nat.cast_le.mp ((g.size i hi).trans hny)
  have hh := g.blocks.period_bound read (b := combine a m) (fun q _ => values q)
    (Nat.cast_pos.mp hx') hu z
  rw [g.same, ← g.full hM] at hh
  refine hh.trans ?_
  rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Real.exp_log hx', ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (by positivity) (miss_bounds a m _).1)
  rw [neg_le_neg_iff, mul_comm c, ← rho_mul X hy']
  exact mul_le_mul_of_nonneg_left (hc.trans (Real.log_le_log (by norm_num) hy))
    (rho_pos hy' hx).le

theorem large_moduli (hM : 0 < M) (hy : 2 ≤ Y) (hx : Y ≤ (X:ℝ))
    (he : 0 < ε) (he' : ε < 1/2) (hly : 12/ε ≤ Real.log Y) (hr : 5/ε ≤ rho X Y)
    (hf : 0 < avg (window M 0) (miss a m))
    (hs : -Real.log (avg (window M 0) (miss a m)) ≤ (1/2-ε)*rho X Y) (z : ℤ) :
    |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
      (loss+2) * avg (window M 0) (miss a m) * Real.exp (-((√(ε/2)^3/20) * rho X Y)) := by
  have hy' : 1 < Y := by linarith
  have hρ := rho_pos hy' hx
  have ht : 0 ≤ √(ε/2) := by positivity
  have ht' : √(ε/2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hl := effective_lower hy' hx he hly
  have hl' : rho X Y/2 ≤ effective X Y := by nlinarith
  have hh : 2*(-Real.log (avg (window M 0) (miss a m)))+5 ≤ effective X Y*(1-√(ε/2)^2) := by
    rw [Real.sq_sqrt (by positivity)]
    have hu := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-ε/2 by linarith)
    rw [div_le_iff₀ he] at hr
    linarith [show 0 ≤ ε^2 * rho X Y by positivity]
  refine (g.rare hM (by linarith) hx hf ht ht' hh z).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (by
    linarith [mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ √(ε/2)^3)])))
      (by have := loss_pos; positivity)

end GroupedTests

theorem short_ratio {F H : ℝ} (he : 0 < ε) (hc : c ≤ 1/2) (hr : rho X Y ≤ 5/ε)
    (hr' : 0 < rho X Y) (hf : 0 < F) (hf' : F ≤ 1) (hh : 0 ≤ H ∧ H ≤ 1)
    (hs : -Real.log F ≤ (1/2-ε)*rho X Y) :
    |H-F| ≤ Real.exp (5/ε) * F * Real.exp (-(c * rho X Y)) := by
  refine (show |H-F| ≤ 1 from abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩).trans ?_
  rw [← Real.exp_log hf, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
  nlinarith

end HypercubeSieve.Counts
