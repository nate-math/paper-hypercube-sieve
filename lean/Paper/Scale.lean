module

public import Paper.Rate
public import Paper.Period

/-! Choice of the smoothing scale and the two exponential savings. -/

@[expose] public section
noncomputable section

namespace HypercubeSieve

def rho (X : ℕ) (Y : ℝ) := Real.log X / Real.log Y

variable {X r : ℕ} {Y γ β u c : ℝ}

theorem rho_pos (hy : 1 < Y) (hx : Y ≤ (X:ℝ)) : 0 < rho X Y :=
  div_pos (Real.log_pos (hy.trans_le hx)) (Real.log_pos hy)

theorem rho_mul (X : ℕ) (hy : 1 < Y) : rho X Y * Real.log Y = Real.log X :=
  div_mul_cancel₀ _ (Real.log_pos hy).ne'

namespace Scale

theorem choose_under {b : ℝ} (hg : 0 < γ) (hg' : γ < b/2) :
    ∃ β c u : ℝ, (0 < β ∧ β < b) ∧ 0 < c ∧ c < 1 ∧ 0 < u ∧ 2*u = 1-c ∧ γ ≤ β*u*(1-c) := by
  obtain ⟨β,h₁,h₂⟩ := exists_between (show 2*γ < b by linarith)
  have hb : 0 < β := by linarith
  let c := (β-2*γ)/(4*β)
  have hc : 0 < c := div_pos (sub_pos.mpr h₁) (by positivity)
  have he : c * (4*β) = β - 2*γ := div_mul_cancel₀ _ (by positivity)
  have hc' : c < 1 := by nlinarith
  refine ⟨β,c,(1-c)/2,⟨hb,h₂⟩,hc,hc',by linarith, by ring, ?_⟩
  nlinarith [mul_nonneg hb.le (sq_nonneg c)]

theorem choose (hg : 0 < γ) (hg' : γ < betaStar/2) :
    ∃ β c u : ℝ, Good β ∧ 0 < c ∧ c < 1 ∧ 0 < u ∧ 2*u = 1-c ∧ γ ≤ β*u*(1-c) := by
  simpa only [good_iff] using choose_under hg hg'

theorem saving (hy : 1 < Y) (hx : Y ≤ (X:ℝ)) (hr : 4/c ≤ rho X Y)
    (hc : 0 < c) (hu : 0 < u) (hu' : 2*u = 1-c) (hy' : 2*γ/c ≤ Real.log Y) :
    loss (Y * Real.exp (u * Real.log X)) X ≤ 6 * Real.exp (-(γ * rho X Y)) := by
  have hp := rho_pos hy hx
  have hx' : 0 < (X:ℝ) := zero_lt_one.trans (hy.trans_le hx)
  have hl := Real.log_pos hy
  have huq := Real.one_le_exp (mul_nonneg hu.le (Real.log_pos (hy.trans_le hx)).le)
  have ht := hy.le.trans (le_mul_of_one_le_right (by linarith : 0 ≤ Y) huq)
  have h₁ : 4 * Real.log Y ≤ c * Real.log X := by
    rw [← rho_mul X hy, ← mul_assoc, mul_comm c]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hr) hl.le
  have h₂ : 2 * γ * rho X Y ≤ c * Real.log X := by
    rw [← rho_mul X hy, mul_comm (rho X Y), ← mul_assoc, mul_comm c]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hy') hp.le
  refine (loss_le ht X).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Real.log_le_log_iff (by have := zero_lt_one.trans hy; positivity) (Real.exp_pos _),
    Real.log_div (by positivity) hx'.ne', Real.log_pow,
    Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  push_cast
  linarith [congrArg (· * Real.log X) hu']

theorem taper (hy : 1 < Y) (hx : Y ≤ (X:ℝ)) (hu : 0 < u) (hc : 0 < c)
    (hlarge : 32 / (u*c^2) * (harmonic r)^2 ≤ rho X Y) :
    32 * (harmonic r)^2 * (Real.log Y / Real.log (Real.exp (u * Real.log X))) ≤ c^2 := by
  have hly := Real.log_pos hy
  have hlx := Real.log_pos (hy.trans_le hx)
  rw [Real.log_exp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hlarge
  refine (mul_le_mul_of_nonneg_right hlarge hly.le).trans_eq ?_
  rw [← rho_mul X hy]
  ring

theorem spectral (hy : 1 < Y) (hx : Y ≤ (X:ℝ)) (hrate : γ ≤ β*u*(1-c)) :
    ((Real.exp (u * Real.log X) ^ (1-c)) ^ (β / Real.log Y))⁻¹ ≤
      Real.exp (-(γ * rho X Y)) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < Real.exp (u * Real.log X) ^ (1-c)),
    Real.log_rpow (Real.exp_pos _), Real.log_exp, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_right hrate (rho_pos hy hx).le).trans_eq ?_
  unfold rho
  ring

end Scale
end HypercubeSieve
