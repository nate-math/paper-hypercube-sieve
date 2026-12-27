module

public import Paper.Exponential

/-! Removing the explicit rank parameter. -/

@[expose] public section
noncomputable section
open Finset

namespace HypercubeSieve

open Spacing

variable {M X r : ℕ} [NeZero M] {Y γ : ℝ}

theorem harmonic_upper (hr : 1 ≤ r) : harmonic r ≤ 1 + Real.log r := by
  induction r, hr using Nat.le_induction with
  | base => simp [harmonic]
  | succ r hr ih =>
    have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
    have he := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < (r:ℝ)+1))
    rw [Real.log_div hp.ne' (by positivity)] at he
    have hid : (r:ℝ)/(r+1) - 1 = -(1/((r:ℝ)+1)) := by field_simp; ring
    rw [hid] at he
    rw [harmonic, sum_range_succ, Nat.cast_succ]
    unfold harmonic at ih
    linarith

theorem log_two_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem rank_size {d : ℕ} (hd : 0 < d) :
    (d.primeFactors.card:ℝ) ≤ 2 * Real.log d := by
  have h : (2:ℕ)^d.primeFactors.card ≤ d := by
    rw [← prod_const]
    exact (prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd _))
  have he := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^d.primeFactors.card)
    (by exact_mod_cast h : (2:ℝ)^d.primeFactors.card ≤ d)
  rw [Real.log_pow] at he
  nlinarith [mul_le_mul_of_nonneg_left log_two_half
    (by positivity : (0:ℝ) ≤ d.primeFactors.card)]

def rankCeil (Y : ℝ) := ⌈2 * Real.log Y⌉₊
def loglog (Y : ℝ) := 1 + Real.log (1 + Real.log Y)

theorem System.rankCeil_bound (s : System M) (hs : s.bounded Y) : s.rankBound (rankCeil Y) := by
  intro j hj
  have hp := s.pos hj
  exact Nat.cast_le.mp (((rank_size hp).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hp) (hs j hj))
      (by norm_num))).trans (Nat.le_ceil _))

theorem rankCeil_pos (hy : 1 < Y) : 1 ≤ rankCeil Y :=
  Nat.ceil_pos.mpr (by have := Real.log_pos hy; positivity)

theorem loglog_pos (hy : 1 < Y) : 0 < loglog Y :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (le_add_of_nonneg_right
    (Real.log_pos hy).le))

theorem harmonic_rankCeil (hy : 1 < Y) : harmonic (rankCeil Y) ≤ 2 * loglog Y := by
  have hp := Real.log_pos hy
  have hr := rankCeil_pos hy
  have h : (rankCeil Y:ℝ) ≤ 2 * (1+Real.log Y) := by
    unfold rankCeil
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y)]
  have he := Real.log_le_log (Nat.cast_pos.mpr hr) h
  rw [Real.log_mul (by norm_num) (by positivity)] at he
  unfold loglog
  linarith [harmonic_upper hr, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Real.log_nonneg (show 1 ≤ 1+Real.log Y by linarith)]

/-- No rank bound. The hypothesis depends only on X and Y. -/
theorem interval_general (hg : 0 < γ) (hg' : γ < betaStar/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℕ} [NeZero M] (s : System M) {X : ℕ} {Y : ℝ},
      2 ≤ Y → Y ≤ (X:ℝ) → s.bounded Y →
      C * (loglog Y)^2 ≤ rho X Y → ∀ x : ZMod M,
      |window X x s.hit - s.p| ≤ C * s.p * Real.exp (-(γ * rho X Y)) := by
  obtain ⟨C,hC,h⟩ := interval hg hg'
  refine ⟨4*C,by linarith,?_⟩
  intro M inst s X Y hy hx hs hlarge x
  have hy' : 1 < Y := by linarith
  have hr := rankCeil_pos hy'
  have h₁ : C * harmonic (rankCeil Y)^2 ≤ rho X Y := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (harmonic_pos hr).le
      (harmonic_rankCeil hy') 2) (by linarith : 0 ≤ C)).trans ?_
    linarith
  exact (h s hy hx hs hr (s.rankCeil_bound hs) h₁ x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) s.p_nonneg)
      (Real.exp_pos _).le)

end HypercubeSieve
