module

public import Paper.AllPowers

/-! Fixed positive powers of X and the precise vanishing range at bounded rank. -/

@[expose] public section
noncomputable section

open Filter Asymptotics
open scoped Real Topology

namespace ProgressionSieve.Scales

open HypercubeSieve

variable (p : Scales) {δ : ℝ} {r : ℕ}

def fixedCount (δ : ℝ) := ⌊1/δ⌋₊ + 1

theorem fixedCount_lt (hδ : 0 < δ) : 1 < (fixedCount δ:ℝ) * δ := by
  rw [← div_lt_iff₀ hδ,fixedCount,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem fixed_lower (hδ : 0 < δ) :
    ∀ᶠ n in atTop, δ * p.logX n ≤ p.logY n →
      2 / π^(fixedCount δ + 1) ≤ p.err primesOnly n := by
  let k := fixedCount δ
  have hk : 0 < (k:ℝ) * δ - 1 := sub_pos.mpr (fixedCount_lt hδ)
  filter_upwards [p.near hδ,p.grows.eventually (eventually_ge_atTop 1),
    p.logX_grows.eventually (eventually_ge_atTop
      ((k * Real.log 256 + Real.log 2)/(k*δ-1)))] with n hn ht hl
  intro h
  have h' : δ * p.t n ≤ p.logY n := by
    rw [← p.sq n] at h
    exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : p.t n ≤ p.t n^2) hδ.le) h
  obtain ⟨hy,hs⟩ := hn h'
  have hle : Primes.count (p.X n) (p.Y n) ≤ k := by
    rw [Primes.count, Nat.ceil_le, div_le_iff₀ hy.diff]
    change p.logX n + Real.log 2 ≤ k * (p.logY n - Real.log 256)
    linarith [(div_le_iff₀ hk).mp hl, mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg (α := ℝ) k)]
  have hπ : 1 ≤ π := by
    have he := Real.sin_le (by positivity : 0 ≤ π/2)
    rw [Real.sin_pi_div_two] at he
    linarith
  refine le_trans ?_ (hy.lower (p.upper n) hs)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ hπ (Nat.add_le_add_right hle 1))

theorem positive_liminf_primes (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, (p.X n:ℝ)^δ ≤ p.Y n) : 0 < liminf (p.err primesOnly) atTop := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (p.err primesOnly) :=
    isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n => delta_one _ _ _)
  refine lt_of_lt_of_le (by positivity : 0 < 2 / π^(fixedCount δ+1))
    (le_liminf_of_le hb.isCoboundedUnder_ge ?_)
  filter_upwards [p.fixed_lower hδ,h] with n hn he
  have hp := (p.ypos n).trans_le (p.upper n)
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hp δ) he
  rw [Real.log_rpow hp] at hl
  exact hn hl

theorem positive_liminf (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, (p.X n:ℝ)^δ ≤ p.Y n) : 0 < liminf (p.err allTests) atTop := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (p.err allTests) :=
    isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n => delta_one _ _ _)
  refine lt_of_lt_of_le (by positivity : 0 < 2 / π^(fixedCount δ+1))
    (le_liminf_of_le hb.isCoboundedUnder_ge ?_)
  filter_upwards [p.fixed_lower hδ,h] with n hn he
  have hp := (p.ypos n).trans_le (p.upper n)
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hp δ) he
  rw [Real.log_rpow hp] at hl
  exact (hn hl).trans (delta_all _ _ _)

theorem necessary (h : Tendsto (p.err primesOnly) atTop (𝓝 0)) :
    p.logY =o[atTop] p.logX := by
  apply isLittleO_iff.mpr
  intro δ hδ
  filter_upwards [p.fixed_lower hδ, (tendsto_order.mp h).2 _
    (by positivity : 0 < 2 / π^(fixedCount δ+1))] with n hn he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (p.lypos n), abs_of_pos (p.lxpos n)]
  exact le_of_not_ge fun h' => he.not_ge (hn h')

theorem ratio_grows (h : p.logY =o[atTop] p.logX) : Tendsto p.ratio atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let B := max K 1
  have hb : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [isLittleO_iff.mp h (inv_pos.mpr hb)] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (p.lypos n),abs_of_pos (p.lxpos n),
    le_inv_mul_iff₀ hb] at hn
  exact (le_max_left K 1).trans ((le_div_iff₀ (p.lypos n)).mpr hn)

theorem rank_sufficient (hr : 1 ≤ r) (h : p.logY =o[atTop] p.logX) :
    Tendsto (p.err (ofRank r)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := delta_rank hr (by norm_num : (0:ℝ) < 0.148)
    (by linarith [betaStar_bounds.1])
  have ht : Tendsto (fun n => -(0.148 * p.ratio n)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((p.ratio_grows h).const_mul_atTop (by norm_num))
  have he := (Real.tendsto_exp_atBot.comp ht).const_mul C
  rw [mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => delta_nonneg _ _ _) (fun n => hC (p.lower n) (p.upper n))

theorem vanishing_rank (hr : 1 ≤ r) :
    Tendsto (p.err (ofRank r)) atTop (𝓝 0) ↔ p.logY =o[atTop] p.logX := by
  refine ⟨fun h => p.necessary ?_,p.rank_sufficient hr⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => delta_nonneg _ _ _) (fun n => delta_primes hr _ _)

theorem vanishing_primes :
    Tendsto (p.err primesOnly) atTop (𝓝 0) ↔ p.logY =o[atTop] p.logX := by
  refine ⟨p.necessary,fun h => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (p.rank_sufficient (r := 1) le_rfl h) (fun n => delta_nonneg _ _ _)
    (fun n => delta_primes le_rfl _ _)

theorem necessary_all (h : Tendsto (p.err allTests) atTop (𝓝 0)) :
    p.logY =o[atTop] p.logX :=
  p.necessary (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => delta_nonneg _ _ _) (fun _ => delta_all _ _ _))

end ProgressionSieve.Scales
