module

public import Paper.Moment

/-! The admissible exponent and a certified decimal bracket. -/

@[expose] public section
noncomputable section
open Finset

namespace HypercubeSieve

theorem threshold_strict : StrictMonoOn Cube.threshold (Set.Ici 1) := by
  intro x hx y _ h
  change 1 ≤ x at hx
  have h1 : 0 ≤ x^2-1 := by nlinarith
  have h2 : x^2-1 ≤ y^2-1 := by nlinarith
  unfold Cube.threshold
  nlinarith [pow_le_pow_left₀ h1 h2 2]

set_option maxHeartbeats 800000 in
theorem threshold_bracket :
    Cube.threshold (Real.exp 0.296460) < 1 ∧ 1 < Cube.threshold (Real.exp 0.296461) := by
  have h1 : Real.exp 0.296460 < 1.345089 := by
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)) ?_
    norm_num [sum_range_succ, Nat.factorial]
  have h2 : 1.345090 < Real.exp 0.296461 := by
    have h := (abs_le.mp (Real.exp_bound (x := 0.296461) (by norm_num) (n := 8) (by decide))).1
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  exact ⟨(threshold_strict (Real.one_le_exp (by norm_num)) (by norm_num) h1).trans
    (by norm_num [Cube.threshold]), lt_trans (by norm_num [Cube.threshold] :
      (1:ℝ) < Cube.threshold 1.345090)
      (threshold_strict (by norm_num) (Real.one_le_exp (by norm_num)) h2)⟩

theorem beta_exists : ∃ b : ℝ, b ∈ Set.Ioo 0.296460 0.296461 ∧
    Cube.threshold (Real.exp b) = 1 := by
  have hc : Continuous (fun x => Cube.threshold (Real.exp x)) := by
    unfold Cube.threshold
    fun_prop
  obtain ⟨hl,hr⟩ := threshold_bracket
  obtain ⟨b,⟨hb,hb'⟩,he⟩ := intermediate_value_Icc (by norm_num : (0.296460:ℝ) ≤ 0.296461)
    hc.continuousOn ⟨hl.le, hr.le⟩
  change Cube.threshold (Real.exp b) = 1 at he
  exact ⟨b, ⟨hb.lt_of_ne (by rintro rfl; exact hl.ne he),
    hb'.lt_of_ne (by rintro rfl; exact hr.ne he.symm)⟩, he⟩

def betaStar := beta_exists.choose

theorem betaStar_bounds : 0.296460 < betaStar ∧ betaStar < 0.296461 :=
  beta_exists.choose_spec.1

theorem betaStar_eq : Cube.threshold (Real.exp betaStar) = 1 :=
  beta_exists.choose_spec.2

theorem betaStar_lt_log_two : betaStar < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  by_contra! h
  have he := threshold_strict.monotoneOn (by norm_num : (2:ℝ) ∈ Set.Ici 1)
    (show Real.exp betaStar ∈ Set.Ici 1 from (by norm_num : (1:ℝ) ≤ 2).trans h) h
  rw [betaStar_eq] at he
  norm_num [Cube.threshold] at he

theorem good_iff {β : ℝ} : Good β ↔ 0 < β ∧ β < betaStar := by
  unfold Good
  refine and_congr_right fun hb => ?_
  rw [← betaStar_eq, threshold_strict.lt_iff_lt (Real.one_le_exp hb.le)
    (Real.one_le_exp (by linarith [betaStar_bounds.1] : 0 ≤ betaStar)), Real.exp_lt_exp]

end HypercubeSieve
