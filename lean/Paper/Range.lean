module

public import Paper.Subpower

/-!
# The all-powers equivalence in the original integer-window formulation

Both implications are proved using the estimates on the supremum over
actual tests. The only scale assumptions are 2 ≤ Y ≤ X and X tending
to infinity.
-/

@[expose] public section
noncomputable section

open Filter Asymptotics Real
open scoped Topology

namespace ProgressionSieve

open HypercubeSieve

theorem intervalRange (p : Scales) (prime : Bool) :
    (∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      ∀ (a : Tests), grouped a (p.size n) → (prime = true → primesOnly a (p.size n)) →
      ∀ z : ℤ, |gap a (p.size n) (p.X n) z| ≤ K * exp (-A*log (p.Y n))) ↔
    (∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, log (p.Y n) ≤ c * √(log (p.X n))) := by
  have he (n : ℕ) (A : ℝ) : p.Y n ^ (-A) = exp (-A*log (p.Y n)) := by
    rw [Real.rpow_def_of_pos (p.ypos n),mul_comm]
  constructor
  · intro h c hc
    have hprime : p.powers primesOnly := by
      intro A hA
      obtain ⟨K,hK,hk⟩ := h A hA
      refine isBigO_iff.mpr ⟨K,?_⟩
      filter_upwards [hk] with n hn
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p.err primesOnly n
        from delta_nonneg _ _ _),he,abs_of_pos (Real.exp_pos _)]
      exact delta_le (by positivity) (fun a hg hp => hn a hg (fun _ => hp))
    filter_upwards [isLittleO_iff.mp (p.primes_necessary hprime) hc] with n hn
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (p.lypos n),
      abs_of_pos (p.tpos n)] at hn
  · intro h A hA
    have hs : p.logY =o[atTop] p.t := by
      apply isLittleO_iff.mpr
      intro c hc
      filter_upwards [h c hc] with n hn
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (p.lypos n),abs_of_pos (p.tpos n)]
      exact hn
    obtain ⟨K,hK,hk⟩ := isBigO_iff'.mp (p.subcritical hs allTests A hA)
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with n hn
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p.err allTests n
      from delta_nonneg _ _ _),he,abs_of_pos (Real.exp_pos _)] at hn
    intro a hg _ z
    exact (le_delta (Y := p.Y n) (A := allTests) hg trivial _ z).trans hn

end ProgressionSieve
