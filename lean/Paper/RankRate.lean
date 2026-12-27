module

public import Paper.RankMoment
public import Paper.Rate

/-! Existence and strict improvement of the threshold for a fixed rank. -/

@[expose] public section
noncomputable section

namespace HypercubeSieve

variable {r : ℕ} {β : ℝ}

theorem share_pow (hr : 1 ≤ r) (β : ℝ) : share r β ^ r = Real.exp β := by
  rw [share, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]

theorem rank_strict (hr : 1 ≤ r) :
    StrictMonoOn (fun b => Cube.rankCost r (share r b)) (Set.Ici 0) := by
  intro a ha b _ h
  have h₁ : 1 ≤ share r a := Real.one_le_exp (div_nonneg ha (by positivity))
  have h₂ : share r a ≤ share r b :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h.le (by positivity))
  have h₃ := Cube.gap_mono r (show 1 ≤ 2*share r a - 1 by linarith)
    (show 2*share r a - 1 ≤ 2*share r b - 1 by linarith)
  rw [show 2*(2*share r a-1)-1 = 4*share r a-3 by ring,
    show 2*(2*share r b-1)-1 = 4*share r b-3 by ring] at h₃
  simp only [Cube.rankCost, share_pow hr]
  exact add_lt_add_of_le_of_lt h₃ (Real.exp_lt_exp.mpr h)

theorem rank_lower (hr : 1 ≤ r) (hb : 0 ≤ β) :
    Real.exp β - 1 ≤ Cube.rankCost r (share r β) := by
  have h₁ : 1 ≤ share r β := Real.one_le_exp (div_nonneg hb (by positivity))
  have h₂ := Cube.gap_mono r le_rfl (show 1 ≤ 2*share r β - 1 by linarith)
  rw [show 2*(2*share r β-1)-1 = 4*share r β-3 by ring,
    show 2*(1:ℝ)-1 = 1 by norm_num, one_pow] at h₂
  rw [Cube.rankCost, share_pow hr]
  linarith

theorem rank_improves (hr : 1 ≤ r) (hb : 0 < β) :
    Cube.rankCost r (share r β) < Cube.threshold (Real.exp β) := by
  let x := share r β
  have hx : 1 < x := Real.one_lt_exp_iff.mpr (div_pos hb (by positivity))
  have h1 : 1 ≤ (2*x-1)^r := one_le_pow₀ (by linarith)
  have h2 : (2*x-1)^r < (x^r)^2 := by
    rw [← pow_mul, mul_comm r 2, pow_mul]
    exact pow_lt_pow_left₀ (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne')])
      (by linarith) (by omega)
  have h3 : (4*x-3)^r ≤ ((2*x-1)^r)^2 := by
    rw [← pow_mul, mul_comm r 2, pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith [sq_nonneg (x-1)]) _
  change Cube.rankCost r x < _
  rw [Cube.rankCost, Cube.threshold, ← share_pow hr]
  change (4*x-3)^r - 2*(2*x-1)^r + x^r < (x^r)^4 - 2*(x^r)^2 + x^r
  linarith [show (x^r)^4 = ((x^r)^2)^2 by ring,
    mul_pos (sub_pos.mpr h2) (show 0 < (x^r)^2+(2*x-1)^r-2 by linarith)]

theorem betaRank_exists (hr : 1 ≤ r) :
    ∃ b : ℝ, b ∈ Set.Ioc betaStar (Real.log 2) ∧ Cube.rankCost r (share r b) = 1 := by
  have hc : Continuous (fun x => Cube.rankCost r (share r x)) := by
    unfold Cube.rankCost share
    fun_prop
  have hl := rank_improves hr (show 0 < betaStar by linarith [betaStar_bounds.1])
  rw [betaStar_eq] at hl
  have hu := rank_lower hr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.exp_log (by norm_num)] at hu
  obtain ⟨b,⟨hb,hb'⟩,he⟩ := intermediate_value_Icc betaStar_lt_log_two.le
    hc.continuousOn ⟨hl.le,by simpa using (show 1 ≤ Cube.rankCost r (share r (Real.log 2)) by linarith)⟩
  change Cube.rankCost r (share r b) = 1 at he
  exact ⟨b,⟨hb.lt_of_ne (by rintro rfl; exact hl.ne he), hb'⟩,he⟩

def betaRank (r : ℕ) := if h : 1 ≤ r then (betaRank_exists h).choose else betaStar

theorem betaRank_eq (hr : 1 ≤ r) : Cube.rankCost r (share r (betaRank r)) = 1 := by
  rw [betaRank, dite_eq_left hr]
  exact (betaRank_exists hr).choose_spec.2

theorem betaRank_bounds (hr : 1 ≤ r) : betaStar < betaRank r ∧ betaRank r ≤ Real.log 2 := by
  rw [betaRank, dite_eq_left hr]
  exact (betaRank_exists hr).choose_spec.1

theorem goodRank_iff (hr : 1 ≤ r) : GoodRank r β ↔ 0 < β ∧ β < betaRank r := by
  unfold GoodRank
  refine and_congr_right fun h => ?_
  rw [← betaRank_eq hr]
  exact (rank_strict hr).lt_iff_lt h.le
    (show 0 ≤ betaRank r by linarith [(betaRank_bounds hr).1, betaStar_bounds.1])

theorem betaRank_one : betaRank 1 = Real.log 2 := by
  have h := betaRank_eq (r := 1) le_rfl
  simp only [Cube.rankCost, share, Nat.cast_one, div_one, pow_one] at h
  apply Real.exp_injective
  rw [Real.exp_log (by norm_num)]
  linarith

set_option maxHeartbeats 500000 in
theorem betaRank_two : 0.215 < betaRank 2 / 2 := by
  have ha : Real.exp 0.215 < 1.24 := by
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hb : 1 ≤ Real.exp 0.215 := Real.one_le_exp (by norm_num)
  have h : GoodRank 2 (0.215 * 2) := by
    refine ⟨by norm_num,?_⟩
    rw [Cube.rankCost, share, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num)]
    nlinarith
  exact (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((goodRank_iff (by decide : 1 ≤ 2)).mp h).2

end HypercubeSieve
