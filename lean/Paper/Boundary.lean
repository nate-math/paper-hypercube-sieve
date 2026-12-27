module

public import Paper.Lower
public import Paper.DeltaUpper

/-!
# The square-root boundary

These statements apply along arbitrary sequences, with no monotonicity
and no assumption that the upper bound on the moduli tends to infinity.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Real Topology

namespace ProgressionSieve.Scales

open HypercubeSieve

variable (p : Scales) {c : ℝ}

def logX (n : ℕ) := Real.log (p.X n)
def ratio (n : ℕ) := rho (p.X n) (p.Y n)
def err (A : HypercubeSieve.Family) (n : ℕ) := delta A (p.X n) (p.Y n)

theorem one (n : ℕ) : 1 < p.Y n := by linarith [p.lower n]
theorem ypos (n : ℕ) : 0 < p.Y n := zero_lt_one.trans (p.one n)
theorem lypos (n : ℕ) : 0 < p.logY n := Real.log_pos (p.one n)
theorem lxpos (n : ℕ) : 0 < p.logX n := Real.log_pos ((p.one n).trans_le (p.upper n))
theorem tpos (n : ℕ) : 0 < p.t n := Real.sqrt_pos.mpr (p.lxpos n)
theorem sq (n : ℕ) : p.t n^2 = p.logX n := Real.sq_sqrt (p.lxpos n).le

theorem logX_grows : Tendsto p.logX atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp p.large)

theorem grows : Tendsto p.t atTop atTop := Real.tendsto_sqrt_atTop.comp p.logX_grows

theorem near (hc : 0 < c) :
    ∀ᶠ n in atTop, c * p.t n ≤ p.logY n →
      Primes.Large (p.Y n) ∧ 1.5 * p.logX n ≤ p.Y n := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp Primes.eventually_large
  filter_upwards [p.grows.eventually (eventually_ge_atTop (R/c)),
    p.grows.eventually (eventually_ge_atTop (2*Real.log 1.5/c)),
    p.grows.eventually (Real.isLittleO_log_id_atTop.bound
      (by positivity : 0 < c/4))] with n hr h₁ h₂
  intro h
  have hY := p.ypos n
  have hX := p.lxpos n
  have ht := p.tpos n
  have he : R ≤ p.Y n := by
    apply le_trans _ (Real.log_le_self hY.le)
    exact le_trans (by linarith [(div_le_iff₀ hc).mp hr] : R ≤ c * p.t n) h
  refine ⟨hR _ he,?_⟩
  rw [← Real.log_le_log_iff (by positivity) hY, Real.log_mul (by norm_num) hX.ne',
    ← p.sq n, Real.log_pow]
  rw [Real.norm_eq_abs,id_eq,Real.norm_eq_abs,abs_of_pos ht] at h₂
  push_cast
  change c * p.t n ≤ Real.log (p.Y n) at h
  linarith [(div_le_iff₀ hc).mp h₁,le_trans (le_abs_self _) h₂]

theorem ratio_le (hc : 0 < c) (n : ℕ) (h : c * p.t n ≤ p.logY n) :
    p.ratio n ≤ p.logY n / c^2 := by
  have he := pow_le_pow_left₀ (by have := p.tpos n; positivity : 0 ≤ c * p.t n) h 2
  rw [mul_pow,p.sq] at he
  change p.logX n / p.logY n ≤ _
  rw [div_le_div_iff₀ (p.lypos n) (by positivity)]
  linarith

/-- Lower obstruction with the coefficient log π from the prime construction. -/
theorem obstruction (hc : 0 < c) :
    ∃ J : ℝ, ∀ᶠ n in atTop, c*p.t n ≤ p.logY n →
      Real.exp (-((Real.log π/c^2)*p.logY n + J)) ≤ p.err primesOnly n := by
  refine ⟨Real.log π * (2 + 18/c^2),?_⟩
  filter_upwards [p.near hc] with n hn
  intro h
  obtain ⟨hy,hs⟩ := hn h
  refine le_trans ?_ (hy.fine_lower (p.upper n) hs)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  have hr := p.ratio_le hc n h
  have hr' : 18 * p.ratio n / p.logY n ≤ 18 / c^2 := by
    rw [div_le_iff₀ (p.lypos n)]
    exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 18)).trans_eq (by ring)
  change Real.log π * (p.ratio n + 2 + 18 * p.ratio n / p.logY n) ≤ _
  refine (mul_le_mul_of_nonneg_left (by linarith :
    p.ratio n + 2 + 18 * p.ratio n / p.logY n ≤ p.logY n / c^2 + (2 + 18/c^2))
    log_pi_pos.le).trans_eq ?_
  ring

end ProgressionSieve.Scales
