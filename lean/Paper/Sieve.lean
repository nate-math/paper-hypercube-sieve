module

public import Paper.Integers

/-! The main upper bounds in the notation of integer residue sets. -/

@[expose] public section
noncomputable section

namespace HypercubeSieve

open ProgressionSieve

variable {A γ c : ℝ}

/-- Every integer start, every common period and an arbitrary list of tests. -/
theorem sieve (hg : 0 < γ) (hg' : γ < betaStar/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X r : ℕ) (Y : ℝ),
      0 < M → Divides a m M → 2 ≤ Y → Y ≤ (X:ℝ) →
      (∀ i < m, ((a i).q:ℝ) ≤ Y) → 1 ≤ r →
      (∀ i < m, (a i).bad ≠ ∅ → (a i).q.primeFactors.card ≤ r) →
      C * (harmonic r)^2 ≤ rho X Y → ∀ z : ℤ,
      |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
        C * (1 - avg (window M 0) (miss a m)) * Real.exp (-(γ * rho X Y)) := by
  obtain ⟨C,hC,h⟩ := interval hg hg'
  refine ⟨C,hC,?_⟩
  intro a m M X r Y hM hd hy hx hs hr hrank hlarge z
  let _ : NeZero M := ⟨hM.ne'⟩
  have hp : 0 < X := Nat.cast_pos.mp (by linarith : 0 < (X:ℝ))
  rw [miss_gap hd hp, avg_full hd, sub_sub_cancel]
  exact h _ hy hx (asSystem_size hd (by linarith) hs) hr (asSystem_rank hd hrank) hlarge _

/-- The stronger exponent at any fixed rank. -/
theorem sieve_rank {r : ℕ} (hr : 1 ≤ r) (hg : 0 < γ) (hg' : γ < betaRank r/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X : ℕ) (Y : ℝ),
      0 < M → Divides a m M → 2 ≤ Y → Y ≤ (X:ℝ) →
      (∀ i < m, ((a i).q:ℝ) ≤ Y) →
      (∀ i < m, (a i).bad ≠ ∅ → (a i).q.primeFactors.card ≤ r) →
      C * (harmonic r)^2 ≤ rho X Y → ∀ z : ℤ,
      |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
        C * (1 - avg (window M 0) (miss a m)) * Real.exp (-(γ * rho X Y)) := by
  obtain ⟨C,hC,h⟩ := interval_rank hr hg hg'
  refine ⟨C,hC,?_⟩
  intro a m M X Y hM hd hy hx hs hrank hlarge z
  let _ : NeZero M := ⟨hM.ne'⟩
  have hp : 0 < X := Nat.cast_pos.mp (by linarith : 0 < (X:ℝ))
  rw [miss_gap hd hp, avg_full hd, sub_sub_cancel]
  exact h _ hy hx (asSystem_size hd (by linarith) hs) (asSystem_rank hd hrank) hlarge _

theorem sieve148 :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X r : ℕ) (Y : ℝ),
      0 < M → Divides a m M → 2 ≤ Y → Y ≤ (X:ℝ) →
      (∀ i < m, ((a i).q:ℝ) ≤ Y) → 1 ≤ r →
      (∀ i < m, (a i).bad ≠ ∅ → (a i).q.primeFactors.card ≤ r) →
      C * (harmonic r)^2 ≤ rho X Y → ∀ z : ℤ,
      |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
        C * (1 - avg (window M 0) (miss a m)) * Real.exp (-(0.148 * rho X Y)) :=
  sieve (by norm_num) (by linarith [betaStar_bounds.1])

theorem sieve_general (hg : 0 < γ) (hg' : γ < betaStar/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X : ℕ) (Y : ℝ),
      0 < M → Divides a m M → 2 ≤ Y → Y ≤ (X:ℝ) →
      (∀ i < m, ((a i).q:ℝ) ≤ Y) →
      C * (loglog Y)^2 ≤ rho X Y → ∀ z : ℤ,
      |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
        C * (1 - avg (window M 0) (miss a m)) * Real.exp (-(γ * rho X Y)) := by
  obtain ⟨C,hC,h⟩ := interval_general hg hg'
  refine ⟨C,hC,?_⟩
  intro a m M X Y hM hd hy hx hs hlarge z
  let _ : NeZero M := ⟨hM.ne'⟩
  have hp : 0 < X := Nat.cast_pos.mp (by linarith : 0 < (X:ℝ))
  rw [miss_gap hd hp, avg_full hd, sub_sub_cancel]
  exact h _ hy hx (asSystem_size hd (by linarith) hs) hlarge _

theorem sieve_power (ha : 0 < A) (hc : 0 < c) (hc' : c < √(betaStar/(2*A))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X : ℕ) (Y : ℝ),
      0 < M → Divides a m M → 2 ≤ Y → Y ≤ (X:ℝ) →
      (∀ i < m, ((a i).q:ℝ) ≤ Y) →
      Real.log Y ≤ c * √(Real.log X) → ∀ z : ℤ,
      |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
        C * (1 - avg (window M 0) (miss a m)) * Y ^ (-A) := by
  obtain ⟨C,hC,h⟩ := fixed_power ha hc hc'
  refine ⟨C,hC,?_⟩
  intro a m M X Y hM hd hy hx hs hscale z
  let _ : NeZero M := ⟨hM.ne'⟩
  have hp : 0 < X := Nat.cast_pos.mp (by linarith : 0 < (X:ℝ))
  rw [miss_gap hd hp, avg_full hd, sub_sub_cancel]
  exact h _ hy hx (asSystem_size hd (by linarith) hs) hscale _

end HypercubeSieve
