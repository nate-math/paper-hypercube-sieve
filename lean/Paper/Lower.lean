module

public import Paper.Length
public import Paper.Delta

/-! Exponential lower bounds, attained with primes alone. -/

@[expose] public section
noncomputable section

open Filter
open scoped Real

namespace HypercubeSieve

open ProgressionSieve

variable {Y : ℝ} {X : ℕ}

theorem log_pi_pos : 0 < Real.log π := by
  have h := Real.sin_le (by positivity : 0 ≤ π/2)
  rw [Real.sin_pi_div_two] at h
  exact Real.log_pos (by linarith)

def lowerRate := 4 * Real.log π

theorem lowerRate_pos : 0 < lowerRate :=
  mul_pos (by norm_num) log_pi_pos

namespace Primes.Large

variable (hy : Large Y) (hx : Y ≤ (X:ℝ)) (h : 1.5 * Real.log X ≤ Y)
include hy hx h

theorem realize :
    ∃ (a : Tests) (z w : ℤ), grouped a ⌊Y⌋₊ ∧ primesOnly a ⌊Y⌋₊ ∧
      2 / π^(count X Y + 1) ≤ gap a ⌊Y⌋₊ X z ∧
      gap a ⌊Y⌋₊ X w ≤ -(2 / π^(count X Y + 1)) := by
  obtain ⟨d,he,hb,hp,hm⟩ := choose hy.one hy.supply (hy.enough hx h)
  have hM : 2*X ≤ d.M := by exact_mod_cast (hy.product hx).trans hm
  have hX : 0 < X := Nat.cast_pos.mp (zero_lt_one.trans (hy.one.trans_le hx))
  obtain ⟨z,w,hz,hw⟩ := d.gaps hb hX hM
  rw [he] at hz hw
  exact ⟨d.tests,z,w,d.grouped_tests _,d.primes _ hp,hz,hw⟩

theorem lower : 2 / π^(count X Y + 1) ≤ delta primesOnly X Y := by
  obtain ⟨a,z,_,hg,hp,hz,_⟩ := hy.realize hx h
  exact hz.trans ((le_abs_self _).trans (le_delta hg hp X z))

theorem exp_lower {b : ℝ} (hb : (count X Y:ℝ) + 1 ≤ b) :
    Real.exp (-(Real.log π * b)) ≤ delta primesOnly X Y := by
  refine le_trans ?_ (hy.lower hx h)
  refine (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hb log_pi_pos.le))).trans ?_
  rw [Real.exp_neg, mul_comm, ← Nat.cast_succ, Real.exp_nat_mul, Real.exp_log Real.pi_pos,
    ← one_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem coarse_lower :
    Real.exp (-(lowerRate * rho X Y)) ≤ delta primesOnly X Y := by
  rw [lowerRate, mul_assoc, mul_left_comm]
  exact hy.exp_lower hx h (by linarith [hy.coarse hx,one_le_rho hy.one hx])

theorem fine_lower :
    Real.exp (-(Real.log π * (rho X Y + 2 + 18 * rho X Y / Real.log Y))) ≤
      delta primesOnly X Y := hy.exp_lower hx h (by linarith [hy.fine hx])

end Primes.Large

theorem prime_lower :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℝ, 1.5 * Real.log X ≤ Y → Y ≤ (X:ℝ) →
      Real.exp (-(lowerRate * rho X Y)) ≤ delta primesOnly X Y := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp Primes.eventually_large
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop R)] with X hX
  change R ≤ Real.log (X:ℝ) at hX
  have h₀ : 0 ≤ Real.log (X:ℝ) := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    exact Real.log_nonneg (Nat.one_le_cast.mpr h)
  exact fun Y h hx => (hR Y (by linarith)).coarse_lower hx h

end HypercubeSieve
