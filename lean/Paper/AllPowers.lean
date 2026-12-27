module

public import Paper.Boundary

/-! The fixed-power range and divergence above it, including the prime-only model. -/

@[expose] public section
noncomputable section

open Filter Asymptotics
open scoped Real Topology

namespace ProgressionSieve.Scales

open HypercubeSieve

variable (p : Scales) {c A : ℝ} {S : HypercubeSieve.Family}

def powers (S : HypercubeSieve.Family) :=
  ∀ A : ℝ, 0 < A → p.err S =O[atTop] (fun n => p.Y n ^ (-A))

theorem subcritical (h : p.logY =o[atTop] p.t) (S : HypercubeSieve.Family) : p.powers S := by
  intro A hA
  have hb : 0 < betaStar := by linarith [betaStar_bounds.1]
  obtain ⟨c,hc,hc'⟩ := exists_between (by positivity : 0 < √(betaStar/(2*A)))
  obtain ⟨C,_,hC⟩ := delta_power hA hc hc'
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [isLittleO_iff.mp h hc] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (p.lypos n),abs_of_pos (p.tpos n)] at hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p.err S n from
    delta_nonneg _ _ _),abs_of_pos (Real.rpow_pos_of_pos (p.ypos n) _)]
  exact (delta_all S _ _).trans (hC (p.lower n) (p.upper n) hn)

theorem power_limit (hc : 0 < c) (ha : Real.log π/c^2 < A)
    (h : p.err primesOnly =O[atTop] (fun n => p.Y n ^ (-A))) :
    ∀ᶠ n in atTop, p.logY n < c*p.t n := by
  obtain ⟨J,hj⟩ := p.obstruction hc
  obtain ⟨K,hK,hk⟩ := isBigO_iff'.mp h
  have hd := sub_pos.mpr ha
  filter_upwards [hj,hk,p.grows.eventually (eventually_gt_atTop
    ((J + Real.log K)/((A-Real.log π/c^2)*c)))] with n hn hn' ht
  by_contra! hr
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p.err primesOnly n from
    delta_nonneg _ _ _),abs_of_pos (Real.rpow_pos_of_pos (p.ypos n) _),
    Real.rpow_def_of_pos (p.ypos n)] at hn'
  have he := (hn hr).trans hn'
  rw [← Real.exp_log hK,← Real.exp_add,Real.exp_le_exp] at he
  have hp := (div_lt_iff₀ (mul_pos hd hc)).mp ht
  change -((Real.log π/c^2)*p.logY n + J) ≤ Real.log K + p.logY n * -A at he
  linarith [mul_le_mul_of_nonneg_left hr hd.le]

theorem primes_necessary (h : p.powers primesOnly) : p.logY =o[atTop] p.t := by
  apply isLittleO_iff.mpr
  intro c hc
  have h₀ := div_pos log_pi_pos (pow_pos hc 2)
  have h₁ := p.power_limit hc (lt_add_one (Real.log π/c^2)) (h _ (by linarith))
  filter_upwards [h₁] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (p.lypos n),abs_of_pos (p.tpos n)]
  exact hn.le

theorem range_primes : p.powers primesOnly ↔ p.logY =o[atTop] p.t :=
  ⟨p.primes_necessary,fun h => p.subcritical h _⟩

theorem range_all : p.powers allTests ↔ p.logY =o[atTop] p.t := by
  refine ⟨fun h => p.primes_necessary ?_,fun h => p.subcritical h _⟩
  intro A hA
  obtain ⟨K,hK⟩ := isBigO_iff.mp (h A hA)
  refine isBigO_iff.mpr ⟨K,?_⟩
  filter_upwards [hK] with n hn
  exact le_trans (by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p.err primesOnly n from
      delta_nonneg _ _ _),abs_of_nonneg (show 0 ≤ p.err allTests n from delta_nonneg _ _ _)]
    exact delta_all _ _ _) hn

theorem divergence_primes (h : p.t =o[atTop] p.logY) (hA : 0 < A) :
    Tendsto (fun n => p.Y n ^ A * p.err primesOnly n) atTop atTop := by
  let c := √(2*Real.log π/A)
  have hl := log_pi_pos
  have hc : 0 < c := by unfold c; positivity
  have he : Real.log π / c^2 = A/2 := by
    rw [show c^2 = 2*Real.log π/A from Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨J,hj⟩ := p.obstruction hc
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [hj,isLittleO_iff.mp h (inv_pos.mpr hc),
    p.grows.eventually (eventually_ge_atTop ((K+J)/(A/2*c)))] with n hn hr ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (p.lypos n),abs_of_pos (p.tpos n),
    le_inv_mul_iff₀ hc] at hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn hr)
    (Real.rpow_pos_of_pos (p.ypos n) A).le)
  rw [Real.rpow_def_of_pos (p.ypos n), ← Real.exp_add,he]
  refine le_trans ?_ (Real.add_one_le_exp _)
  change K ≤ p.logY n * A + -(A/2 * p.logY n + J) + 1
  linarith [(div_le_iff₀ (by positivity : 0 < A/2*c)).mp ht,
    mul_le_mul_of_nonneg_left hr hA.le]

theorem divergence (h : p.t =o[atTop] p.logY) (hA : 0 < A) :
    Tendsto (fun n => p.Y n ^ A * p.err allTests n) atTop atTop :=
  tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_left (delta_all _ _ _)
    (Real.rpow_pos_of_pos (p.ypos n) A).le) (p.divergence_primes h hA)

end ProgressionSieve.Scales
