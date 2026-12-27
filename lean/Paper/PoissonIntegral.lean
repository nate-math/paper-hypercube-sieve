module

public import Paper.SiftPoly
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Gamma integral for negative evaluations and a factorial upper bound. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open MeasureTheory Real

def density (r : ℝ) (l j : ℕ) (x : ℝ) := Real.exp (-x) * x^l * (r+x)^j

theorem value_integral (r : ℝ) (l j : ℕ) :
    IntegrableOn (density r l j) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0:ℝ), density r l j x) = l.factorial * value r l j := by
  induction j generalizing l with
  | zero =>
    have h : (0:ℝ) < l + 1 := by positivity
    unfold density
    simp only [pow_zero, mul_one, value_zero]
    refine ⟨?_,?_⟩
    · simpa only [add_sub_cancel_right,Real.rpow_natCast] using Real.GammaIntegral_convergent h
    · rw [← Real.Gamma_nat_eq_factorial l,Real.Gamma_eq_integral h]
      simp only [add_sub_cancel_right,Real.rpow_natCast]
  | succ j ih =>
    obtain ⟨ha,ha'⟩ := ih (l+1)
    obtain ⟨hb,hb'⟩ := ih l
    have h : density r l (j+1) = fun x => density r (l+1) j x + r * density r l j x := by
      funext x
      simp only [density,pow_succ]
      ring
    rw [h]
    have hbr := Integrable.const_mul hb r
    refine ⟨Integrable.add ha hbr,?_⟩
    rw [integral_add ha hbr,integral_const_mul,ha',hb',value_step,Nat.factorial_succ]
    push_cast
    ring

theorem stirling_upper (n : ℕ) :
    (n.factorial:ℝ) ≤ Real.exp 1 * √((n:ℝ)+1) * (n:ℝ)^n * Real.exp (-(n:ℝ)) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
    simp only [Function.comp_apply, Nat.succ_eq_add_one,zero_add,Stirling.stirlingSeq_one] at h
    rw [Stirling.stirlingSeq,div_le_iff₀ (by positivity),Real.sqrt_mul (by norm_num),
      div_pow,← Real.exp_nat_mul,mul_one] at h
    rw [Real.exp_neg]
    refine h.trans ?_
    have hs := Real.sqrt_le_sqrt (show ((n+1:ℕ):ℝ) ≤ (n+1:ℕ) + (1:ℝ) by linarith)
    have he : (0:ℝ) < √2 := by positivity
    field_simp
    exact hs

theorem raise_power {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (j : ℕ) :
    u^j * Real.exp (j * (t/u - (t/u)^2)) ≤ (u+t)^j := by
  rw [Real.exp_nat_mul,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h : Real.exp (t/u - (t/u)^2) ≤ 1+t/u := by
    set a := t/u
    have ha : 0 ≤ a := div_nonneg ht hu.le
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp]
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+a by positivity))
    rw [Real.log_inv] at hi
    have h' : (1+a)⁻¹ ≤ 1-a+a^2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [show 0 ≤ a^3 by positivity]
    linarith
  refine (mul_le_mul_of_nonneg_left h hu.le).trans_eq ?_
  field_simp


end HypercubeSieve.Counts
