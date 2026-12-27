module

public import Paper.Mass
public import Paper.Chains
public import Mathlib.Analysis.Real.Sqrt

/-!
# Simultaneous factorization on products of chains

An entry with row S and column T only sees the cost of T outside
the common prefix. Factorial weights control the two squared norms.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve.Cutoff

variable {ι κ : Type*} {r : ℕ} {η δ : ℝ}

/-- This condition suffices for both squared norms to be at most two. -/
structure Narrow (r : ℕ) (δ η : ℝ) : Prop where
  rank : 1 ≤ r
  width : 0 < δ
  scale : 0 < η
  small : η ≤ 1
  bound : (2 * harmonic r / δ)^2 ≤ (1/(2*η)) * (1/4)

/-- The manuscript's sufficient condition implies the finite inequalities. -/
theorem narrow_of_harmonic (hr : 1 ≤ r) (hδ : 0 < δ) (hd : δ ≤ 1) (he : 0 < η)
    (h : 32 * (harmonic r)^2 * η ≤ δ^2) : Narrow r δ η := by
  have hH := harmonic_one_le hr
  have h2 := one_le_pow₀ hH (n := 2)
  refine ⟨hr,hδ,he,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right h2 he.le]
  · field_simp
    nlinarith [mul_nonneg (sq_nonneg (harmonic r)) he.le]

theorem mixed_sq (hn : Narrow r δ η) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (J : Finset ι) (hj : J.card ≤ r) (x : ℝ) :
    (diff (kernel r δ) c J x)^2 ≤ mass c (1/(2*η)) J * mass c (1/4) J := by
  have h := kernel_mixed hn.rank hn.width c (fun i => (hc i).le) J hj x
  rw [mass_mul, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [mul_assoc, mul_pow, ← pow_mul, mul_comm J.card, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hn.bound _) (sq_nonneg _)

namespace Chains

variable [DecidableEq ι] (z : Chains ι κ) (c : ι → ℝ)

def row (η : ℝ) (S J : Finset ι) : ℝ :=
  if J ∈ z.choices S then Real.sqrt (mass c (1/(2*η)) J) else 0

variable [Fintype ι] [DecidableEq κ]

def column (r : ℕ) (δ η : ℝ) (T J : Finset ι) : ℝ :=
  if (∑ i ∈ T, c i) ≤ 1+η ∧ J ∈ z.choices T ∧ J.card ≤ r then
    diff (kernel r δ) c J ((∑ i ∈ T, c i) - ∑ i ∈ J, z.depth c i) /
      Real.sqrt (mass c (1/(2*η)) J)
  else 0

theorem column_zero (T : Finset ι) (ht : 1+η < ∑ i ∈ T, c i) (J : Finset ι) :
    z.column c r δ η T J = 0 := by
  simp [column, ht.not_ge]

omit [DecidableEq κ] in
theorem row_bound (hc : ∀ i, 0 < c i) (he : 0 < η) (S : Finset ι) (hs : ∑ i ∈ S, c i ≤ η) :
    ∑ J, (z.row c η S J)^2 ≤ 2 := by
  have hp : 0 < 1/(2*η) := by positivity
  have hw : 1/(2*η) * (∑ i ∈ S, c i) ≤ 1/2 := by
    field_simp
    exact hs
  refine le_trans ?_ (sum_mass_le hc hp S hw)
  rw [← univ_inter S.powerset, ← sum_ite_mem]
  refine sum_le_sum fun J _ => ?_
  unfold row
  split_ifs with hj hk
  · exact (Real.sq_sqrt (mass_pos hc hp J).le).le
  · exact (hk (mem_powerset.mpr (z.mem_choices.mp hj).1)).elim
  · simpa using (mass_pos hc hp J).le
  · simp

theorem column_bound (hn : Narrow r δ η) (hc : ∀ i, 0 < c i) (T : Finset ι) :
    ∑ J, (z.column c r δ η T J)^2 ≤ 2 := by
  by_cases ht : (∑ i ∈ T, c i) ≤ 1+η
  · have hw : 1/4 * (∑ i ∈ T, c i) ≤ 1/2 := by linarith [hn.small]
    refine le_trans ?_ (sum_mass_le hc (by norm_num : (0:ℝ) < 1/4) T hw)
    rw [← univ_inter T.powerset, ← sum_ite_mem]
    refine sum_le_sum fun J _ => ?_
    have hp := mass_pos hc (show 0 < 1/(2*η) by have := hn.scale; positivity) J
    unfold column
    split_ifs with hj hk
    · rw [div_pow, Real.sq_sqrt hp.le, div_le_iff₀ hp, mul_comm _ (mass c (1/(2*η)) _)]
      exact mixed_sq hn c hc J hj.2.2 _
    · exact (hk (mem_powerset.mpr (z.mem_choices.mp hj.2.1).1)).elim
    · simpa using (mass_pos hc (by norm_num : (0:ℝ)<1/4) J).le
    · simp
  · simp [column, ht]

omit [Fintype ι] [DecidableEq ι] in
theorem card_choice {S J : Finset ι} (hj : J ∈ z.choices S) :
    J.card ≤ (S.image z.key).card := by
  obtain ⟨h1,h2⟩ := z.mem_choices.mp hj
  rw [← card_image_iff.mpr h2]
  exact card_le_card (image_mono _ h1)

/-- The two real vectors give precisely the multiplier on the remaining levels. -/
theorem factor (hn : Narrow r δ η) (hc : ∀ i, 0 < c i)
    (S T : Finset ι) (hs : z.Closed S) (ht : z.Closed T)
    (hS : ∑ i ∈ S, c i ≤ η) (hr : (S.image z.key).card ≤ r) :
    ∑ J, z.row c η S J * z.column c r δ η T J =
      kernel r δ ((∑ i ∈ T, c i) - ∑ i ∈ S ∩ T, c i) := by
  by_cases h : (∑ i ∈ T, c i) ≤ 1+η
  · rw [← z.telescope (kernel r δ) c _ (hs.inter z ht), ← z.choices_inter]
    let F (J : Finset ι) :=
      diff (kernel r δ) c J ((∑ i ∈ T, c i) - ∑ i ∈ J, z.depth c i)
    have he : (∑ J ∈ z.choices S ∩ z.choices T, F J) =
        ∑ J, if J ∈ z.choices S ∩ z.choices T then F J else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [he]
    refine sum_congr rfl fun J _ => ?_
    by_cases hj : J ∈ z.choices S
    · have hjr := (z.card_choice hj).trans hr
      have hp := Real.sqrt_pos.mpr (mass_pos hc
        (show 0 < 1/(2*η) by have := hn.scale; positivity) J)
      by_cases hT : J ∈ z.choices T
      · rw [row, column, ite_eq_left hj, ite_eq_left (And.intro h (And.intro hT hjr)),
          ite_eq_left (mem_inter.mpr ⟨hj,hT⟩), mul_div_cancel₀ _ hp.ne']
      · simp [row, column, hT]
    · simp [row, hj]
  · have hm := (sum_le_sum_of_subset_of_nonneg (inter_subset_left (s₁ := S) (s₂ := T))
      (f := c) fun i _ _ => (hc i).le).trans hS
    rw [kernel_right hn.rank hn.width (by linarith : (1:ℝ) ≤
      (∑ i ∈ T, c i) - ∑ i ∈ S ∩ T, c i)]
    simp [column, h]

end Chains
end HypercubeSieve.Cutoff
