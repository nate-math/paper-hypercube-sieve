module

public import Paper.DNF

/-! The independence orders for a prescribed error in acceptance probability. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Product
universe u

variable {C ε γ : ℝ} {w k : ℕ}

def orderConstant (γ C : ℝ) := max (4*C) ((1+4*Real.log C)/γ)

theorem accuracy (hC : 1 ≤ C) (hg : 0 < γ) (he : 0 < ε) (he' : ε ≤ 1) (hw : 1 ≤ w)
    (hk : orderConstant γ C * w * ((Real.log (2*w))^2 + Real.log (2/ε)) ≤ k) :
    C * w * (harmonic w)^2 ≤ k ∧ C * Real.exp (-(γ * (k:ℝ)/w)) ≤ ε/2 := by
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hw : 1 ≤ (w:ℝ))
  have hc := zero_lt_one.trans_le hC
  have hx := Real.log_nonneg (show 1 ≤ 2/ε by rw [le_div_iff₀ he]; linarith)
  let A := (Real.log (2*w))^2 + Real.log (2/ε)
  have hh : harmonic w ≤ 2 * Real.log (2*w) := by
    rw [Real.log_mul (by norm_num) hw'.ne']
    linarith [harmonic_upper hw, log_two_half]
  have ha : (harmonic w)^2 ≤ 4*A := by
    unfold A
    nlinarith [pow_le_pow_left₀ (zero_le_one.trans (harmonic_one_le hw)) hh 2]
  have hA : 1 ≤ 4*A := (one_le_pow₀ (harmonic_one_le hw)).trans ha
  have hap : 0 ≤ A := by linarith
  have h₀ : 4*C ≤ orderConstant γ C := le_max_left _ _
  have h₁ : (1+4*Real.log C)/γ ≤ orderConstant γ C := le_max_right _ _
  constructor
  · refine le_trans ?_ hk
    calc
      _ ≤ C*w*(4*A) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 4*C*w*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hw'.le) hap
  · have h₂ := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hw'.le) hap).trans hk)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,div_le_iff₀ hg] at h₂
    have h₃ : Real.log C + Real.log (2/ε) ≤ γ*k/w := by
      rw [le_div_iff₀ hw']
      refine le_trans ?_ (h₂.trans_eq (mul_comm _ _))
      have h₄ : Real.log (2/ε) ≤ A := le_add_of_nonneg_left (sq_nonneg _)
      have h₅ := le_mul_of_one_le_right (Real.log_nonneg hC) hA
      rw [mul_right_comm _ (w:ℝ) A]
      exact mul_le_mul_of_nonneg_right (by linarith) hw'.le
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_div he.ne' (by norm_num)]
    rw [Real.log_div (by norm_num) he.ne'] at h₃
    linarith

theorem width_accuracy :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ι : Type u} [DecidableEq ι] [Fintype ι]
      (s : Family (fun _ : ι => Bool)) {w k : ℕ} {ε : ℝ},
      1 ≤ w → s.width w → 0 < ε → ε ≤ 1 →
      D * w * ((Real.log (2*w))^2 + Real.log (2/ε)) ≤ k →
      ∀ μ, Uniform k μ → |μ.mean s.hit - s.prob fair| ≤ ε * s.prob fair := by
  obtain ⟨C,hC,h⟩ := dnf.{u} (show (0:ℝ) < 0.29 by norm_num) (by linarith [betaStar_bounds.1])
  refine ⟨orderConstant 0.29 C,le_max_of_le_left (by linarith),?_⟩
  intro ι _ _ s w k ε hw hs he he' hk μ hu
  obtain ⟨ha,hb⟩ := accuracy hC (by norm_num : (0:ℝ) < 0.29) he he' hw hk
  refine ((h s hw hs ha).2 μ hu).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (s.prob_nonneg _)

theorem size_accuracy :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ι : Type u} [DecidableEq ι] [Fintype ι] (s : Formula ι)
      {w k : ℕ} {ε : ℝ}, 1 ≤ w → 0 < ε → ε ≤ 1 → 2*s.m ≤ ε * 2^w →
      D * w * ((Real.log (2*w))^2 + Real.log (2/ε)) ≤ k →
      ∀ μ, Uniform k μ → |μ.mean s.family.hit - s.family.prob fair| ≤ ε := by
  obtain ⟨C,hC,h⟩ := size.{u} (show (0:ℝ) < 0.29 by norm_num) (by linarith [betaStar_bounds.1])
  refine ⟨orderConstant 0.29 C,le_max_of_le_left (by linarith),?_⟩
  intro ι _ _ s w k ε hw he he' hm hk μ hu
  obtain ⟨ha,hb⟩ := accuracy hC (by norm_num : (0:ℝ) < 0.29) he he' hw hk
  have hx : s.m * (1/2:ℝ)^w ≤ ε/2 := by
    rw [div_pow, one_pow, mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact (h s hw ha μ hu).trans (by linarith)

end HypercubeSieve.Product
