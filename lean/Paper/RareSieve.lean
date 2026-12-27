module

public import Paper.RareInterval

/-! Uniform relative error for survivors in both principal cases of coprime coordinates. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve


open Real ProgressionSieve Counts

/-- A survivor of positive mass. This bound is relative to F itself. -/
theorem sieve_rare {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X : ℕ) (Y : ℝ),
      0 < M → Divides a m M → 2 ≤ Y → Y ≤ (X:ℝ) →
      (∀ i < m, ((a i).q:ℝ) ≤ Y) →
      ((∀ i < m, ∀ j < m, i ≠ j → Nat.Coprime (a i).q (a j).q) ∨
       (∀ i < m, (a i).bad ≠ ∅ → (a i).q.primeFactors.card ≤ 1)) →
      0 < avg (window M 0) (miss a m) →
      -Real.log (avg (window M 0) (miss a m)) ≤ (1/2-ε)*rho X Y → ∀ z : ℤ,
      |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
        C * avg (window M 0) (miss a m) * Real.exp (-((√(ε/2)^3/20) * rho X Y)) := by
  let N := ⌈Real.exp (12/ε)⌉₊
  let C := max (max 1 (N.factorial:ℝ)) (max (Counts.loss+2) (Real.exp (5/ε)))
  have hC : 1 ≤ C ∧ (N.factorial:ℝ) ≤ C ∧ Counts.loss+2 ≤ C ∧ Real.exp (5/ε) ≤ C := by
    unfold C
    simp only [le_max_iff,le_refl,true_or,or_true,and_true]
  obtain ⟨hone,hN,hL,hE⟩ := hC
  refine ⟨C,hone,?_⟩
  intro a m M X Y hM hd hy hx hs hc hf hl z
  have hgo : Nonempty (GroupedTests a m M Y) := hc.elim
    (fun h => ⟨GroupedTests.of_coprime hd hs h⟩) (fun h => ⟨GroupedTests.of_rank_one hd hs h⟩)
  obtain ⟨g⟩ := hgo
  have hmul (B : ℝ) (hB : B ≤ C) :
      B * avg (window M 0) (miss a m) * Real.exp (-((√(ε/2)^3/20) * rho X Y)) ≤
        C * avg (window M 0) (miss a m) * Real.exp (-((√(ε/2)^3/20) * rho X Y)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hf.le) (Real.exp_pos _).le
  have ht : √(ε/2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hct : √(ε/2)^3/20 ≤ 1/2 := by
    linarith [pow_le_one₀ (Real.sqrt_nonneg _) ht (n := 3)]
  by_cases hly : 12/ε ≤ Real.log Y
  · rcases le_total (5/ε) (rho X Y) with hr|hr
    · exact (g.large_moduli hM hy hx he he' hly hr hf hl z).trans (hmul _ hL)
    · exact (short_ratio he hct hr (rho_pos (by linarith) hx)
        hf (miss_bounds _ _ _).2 (miss_bounds _ _ _) hl).trans (hmul _ hE)
  · have hny : Y ≤ (N:ℝ) := ((Real.log_le_iff_le_exp (by linarith : 0 < Y)).mp
      (le_of_not_ge hly)).trans (Nat.le_ceil _)
    exact (g.short_moduli hM hy hx hny (hct.trans log_two_half) z).trans (hmul _ hN)

end HypercubeSieve
