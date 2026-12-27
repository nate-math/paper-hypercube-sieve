module

public import Paper.BlockLists

/-! Uniform integer interval estimates for coprime blocks and arbitrary prime powers. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open ProgressionSieve Real

namespace GroupedTests
variable {a : Tests} {m M X : ℕ} {Y : ℝ} (g : GroupedTests a m M Y)
include g

theorem effective_bound (hM : 0 < M) (hy : 1 ≤ Y) (hx : Y ≤ (X:ℝ)) (z : ℤ) :
    |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
      blockConstant * (1 - avg (window M 0) (miss a m)) *
      Real.exp (-(Real.log goldenRatio * effective X Y)) := by
  rw [g.full hM,← g.same]
  exact g.blocks.bound read (fun q _ => values q) hy hx g.size z

end GroupedTests

end HypercubeSieve.Counts

namespace HypercubeSieve

open ProgressionSieve Counts Real

/-- Either pairwise coprime moduli or prime powers allowing repeated primes.
The bound is relative to the probability of at least one hit. -/
theorem sieve_coprime {γ : ℝ} (_hg : 0 < γ) (hg' : γ < Real.log goldenRatio) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X : ℕ) (Y : ℝ),
      0 < M → Divides a m M → 2 ≤ Y → Y ≤ (X:ℝ) →
      (∀ i < m, ((a i).q:ℝ) ≤ Y) →
      ((∀ i < m, ∀ j < m, i ≠ j → Nat.Coprime (a i).q (a j).q) ∨
       (∀ i < m, (a i).bad ≠ ∅ → (a i).q.primeFactors.card ≤ 1)) → ∀ z : ℤ,
      |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
        C * (1 - avg (window M 0) (miss a m)) * Real.exp (-(γ * rho X Y)) := by
  let t := 6*γ/(Real.log goldenRatio-γ)
  let N := ⌈Real.exp t⌉₊
  let C := max 1 (max (N.factorial:ℝ) blockConstant)
  refine ⟨C,le_max_left _ _,?_⟩
  intro a m M X Y hM hd hy hx hs hc z
  let _ : NeZero M := ⟨hM.ne'⟩
  have hxl := Nat.cast_pos.mp (by linarith : 0 < (X:ℝ))
  have hpu : 0 ≤ 1-avg (window M 0) (miss a m) := by
    rw [avg_full hd,sub_sub_cancel]
    exact (asSystem hd).p_nonneg
  by_cases hu : t ≤ Real.log Y
  · have hgo : Nonempty (GroupedTests a m M Y) := hc.elim
      (fun h => ⟨GroupedTests.of_coprime hd hs h⟩) (fun h => ⟨GroupedTests.of_rank_one hd hs h⟩)
    obtain ⟨g⟩ := hgo
    have hC : blockConstant ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hb : 0 ≤ blockConstant := by have := loss_pos; unfold blockConstant; positivity
    have he := effective_large (by linarith : 1 < Y) hx hg' hu
    exact (g.effective_bound hM (by linarith) hx z).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hC hpu) (Real.exp_le_exp.mpr (neg_le_neg he))
        (Real.exp_pos _).le (mul_nonneg (hb.trans hC) hpu))
  · have hC : (N.factorial:ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hny : Y ≤ (N:ℝ) := ((Real.log_le_iff_le_exp (by linarith : 0 < Y)).mp
      (le_of_not_ge hu)).trans (Nat.le_ceil _)
    have hlog : γ ≤ Real.log 2 := hg'.le.trans (Real.log_le_log goldenRatio_pos goldenRatio_lt_two.le)
    rw [miss_gap hd hxl,avg_full hd,sub_sub_cancel]
    exact ((asSystem hd).small_moduli hy hx (asSystem_size hd (by linarith) hs) hny hlog _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (asSystem hd).p_nonneg)
        (Real.exp_pos _).le)

end HypercubeSieve
