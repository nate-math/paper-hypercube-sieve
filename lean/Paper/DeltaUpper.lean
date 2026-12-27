module

public import Paper.Delta

/-! Supremum versions of the uniform upper bounds. -/

@[expose] public section
noncomputable section

namespace HypercubeSieve

open ProgressionSieve

variable {A c γ : ℝ} {r : ℕ}

theorem delta_power (ha : 0 < A) (hc : 0 < c) (hc' : c < √(betaStar/(2*A))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : ℕ} {Y : ℝ}, 2 ≤ Y → Y ≤ (X:ℝ) →
      Real.log Y ≤ c * √(Real.log X) → delta allTests X Y ≤ C * Y ^ (-A) := by
  obtain ⟨C,hC,h⟩ := sieve_power ha hc hc'
  refine ⟨C,hC,?_⟩
  intro X Y hy hx hsize
  have hY : 0 < Y := by linarith
  have hC' : 0 < C := by linarith
  apply delta_le (by positivity)
  intro a hg _ z
  refine (h a _ _ _ _ (Nat.factorial_pos _) (grouped_divides hg) hy hx
    (grouped_size hY.le hg) hsize z).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC'.le
    (sub_le_self _ (miss_bounds _ _ _).1)) (by positivity)

theorem delta_general (hg : 0 < γ) (hg' : γ < betaStar/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : ℕ} {Y : ℝ}, 2 ≤ Y → Y ≤ (X:ℝ) →
      C * loglog Y ^ 2 ≤ rho X Y →
      delta allTests X Y ≤ C * Real.exp (-(γ * rho X Y)) := by
  obtain ⟨C,hC,h⟩ := sieve_general hg hg'
  refine ⟨C,hC,?_⟩
  intro X Y hy hx hsize
  have hC' : 0 < C := by linarith
  apply delta_le (by positivity)
  intro a ha _ z
  refine (h a _ _ _ _ (Nat.factorial_pos _) (grouped_divides ha) hy hx
    (grouped_size (by linarith) ha) hsize z).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC'.le
    (sub_le_self _ (miss_bounds _ _ _).1)) (Real.exp_pos _).le

/-- For fixed prime rank the implied constant absorbs the initial range. -/
theorem delta_rank (hr : 1 ≤ r) (hg : 0 < γ) (hg' : γ < betaStar/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : ℕ} {Y : ℝ}, 2 ≤ Y → Y ≤ (X:ℝ) →
      delta (ofRank r) X Y ≤ C * Real.exp (-(γ * rho X Y)) := by
  obtain ⟨C,hC,h⟩ := sieve hg hg'
  let K := max C (Real.exp (γ * (C * harmonic r^2)))
  have hK : C ≤ K := le_max_left _ _
  have hK' := hC.trans hK
  refine ⟨K,hK',?_⟩
  intro X Y hy hx
  by_cases hsize : C * harmonic r^2 ≤ rho X Y
  · have hK₀ : 0 < K := by linarith
    apply delta_le (by positivity)
    intro a ha had z
    refine (h a _ _ _ r _ (Nat.factorial_pos _) (grouped_divides ha) hy hx
      (grouped_size (by linarith) ha) hr had hsize z).trans ?_
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (zero_le_one.trans hC)
      (sub_le_self _ (miss_bounds _ _ _).1)).trans hK) (Real.exp_pos _).le
  · refine (delta_one _ _ _).trans ?_
    have he : Real.exp (γ * (C * harmonic r^2)) ≤ K := le_max_right _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hsize) hg.le]

end HypercubeSieve
