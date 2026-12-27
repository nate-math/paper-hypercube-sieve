module

public import Paper.General

/-! Uniform power savings below a fixed multiple of the square-root scale. -/

@[expose] public section
noncomputable section
open Finset

namespace HypercubeSieve

open Spacing

variable {X : ℕ} {Y γ c A : ℝ}

theorem loglog_square (hy : 1 < Y) : loglog Y ^ 2 ≤ 25 * √(1 + Real.log Y) := by
  have hz := Real.log_pos hy
  have ht := Real.sqrt_nonneg (1+Real.log Y)
  have hs := Real.sqrt_le_sqrt (show 1 ≤ 1 + Real.log Y by linarith)
  rw [Real.sqrt_one] at hs
  have hu := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_one] at hu
  have hv := Real.log_le_self (Real.sqrt_nonneg (√(1+Real.log Y)))
  rw [Real.log_sqrt ht, Real.log_sqrt (by positivity)] at hv
  have hm : loglog Y ≤ 5 * √(√(1+Real.log Y)) := by unfold loglog; linarith
  refine (pow_le_pow_left₀ (loglog_pos hy).le hm 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt ht]
  norm_num

theorem loglog_small (hy : 1 < Y) {D : ℝ} (hd : 0 ≤ D)
    (h : 1 + (25*D)^2 ≤ Real.log Y) : D * loglog Y^2 ≤ Real.log Y := by
  refine (mul_le_mul_of_nonneg_left (loglog_square hy) hd).trans ?_
  nlinarith [sq_nonneg (25*D - √(1+Real.log Y)),
    Real.sq_sqrt (by have := Real.log_pos hy; positivity : 0 ≤ 1+Real.log Y)]

theorem power_rho (hy : 1 < Y) (hx : Y ≤ (X:ℝ)) (h : Real.log Y ≤ c * √(Real.log X)) :
    Real.log Y ≤ c^2 * rho X Y := by
  have hl := Real.log_pos hy
  have he := pow_le_pow_left₀ hl.le h 2
  rw [mul_pow, Real.sq_sqrt (Real.log_pos (hy.trans_le hx)).le] at he
  rw [rho, ← mul_div_assoc, le_div_iff₀ hl, ← pow_two]
  exact he

theorem fixed_power (ha : 0 < A) (hc : 0 < c) (hc' : c < √(betaStar/(2*A))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℕ} [NeZero M] (s : System M) {X : ℕ} {Y : ℝ},
      2 ≤ Y → Y ≤ (X:ℝ) → s.bounded Y → Real.log Y ≤ c * √(Real.log X) →
      ∀ x : ZMod M, |window X x s.hit - s.p| ≤ C * s.p * Y ^ (-A) := by
  have hg : A*c^2 < betaStar/2 := by
    have hr := (Real.lt_sqrt hc.le).mp hc'
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*A)).mp hr]
  obtain ⟨C,hC,h⟩ := interval_general (by positivity) hg
  let L := 1 + (25*(c^2*C))^2
  let N := ⌈Real.exp L⌉₊
  let B := max C (N.factorial * Real.exp (A*L))
  have hCB : C ≤ B := le_max_left _ _
  refine ⟨B,hC.trans hCB,?_⟩
  intro M inst s X Y hy hx hs hsize x
  have hy' : 1 < Y := by linarith
  have hY := zero_lt_one.trans hy'
  have hp := s.p_nonneg
  have hX : 1 ≤ (X:ℝ) := by linarith
  rw [Real.rpow_def_of_pos hY]
  by_cases hL : L ≤ Real.log Y
  · have hr := power_rho hy' hx hsize
    have hlarge : C * loglog Y^2 ≤ rho X Y := by
      have he := (loglog_small hy' (D := c^2*C) (mul_nonneg (sq_nonneg c) (by linarith))
        hL).trans hr
      rw [mul_assoc] at he
      exact (mul_le_mul_iff_right₀ (by positivity : 0 < c^2)).mp he
    refine (h s hy hx hs hlarge x).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCB hp)
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hr ha.le]))
        (Real.exp_pos _).le (mul_nonneg (by linarith) hp)
  · have hN := ((Real.log_le_iff_le_exp hY).mp (le_of_not_ge hL)).trans (Nat.le_ceil _)
    have hX' := Nat.cast_pos.mp (zero_lt_one.trans_le hX)
    refine (s.bounded_period hs hN hX' x).trans ?_
    have hb : (N.factorial:ℝ) * Real.exp (A*L) ≤ B := le_max_right _ _
    have he : 1 ≤ Real.exp (A*L) * Real.exp (Real.log Y * -A) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    calc
      _ ≤ (N.factorial:ℝ) * s.p := div_le_self (by positivity) hX
      _ ≤ (N.factorial:ℝ) * s.p * (Real.exp (A*L) * Real.exp (Real.log Y * -A)) :=
        le_mul_of_one_le_right (by positivity) he
      _ = (N.factorial:ℝ) * Real.exp (A*L) * s.p * Real.exp (Real.log Y * -A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hp) (Real.exp_pos _).le

end HypercubeSieve
