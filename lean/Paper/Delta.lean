module

public import Paper.Sieve

/-! Worst absolute discrepancy on the actual integer systems. -/

@[expose] public section
noncomputable section

open Finset

namespace HypercubeSieve
open ProgressionSieve

abbrev Family := Tests → ℕ → Prop

def allTests : Family := fun _ _ => True

def ofRank (r : ℕ) : Family := fun a m =>
  ∀ j < m, (a j).bad ≠ ∅ → (a j).q.primeFactors.card ≤ r

def defects (A : Family) (X : ℕ) (Y : ℝ) : Set ℝ :=
  insert 0 {e | ∃ (a : Tests) (z : ℤ), grouped a ⌊Y⌋₊ ∧ A a ⌊Y⌋₊ ∧
    e = |gap a ⌊Y⌋₊ X z|}

def delta (A : Family) (X : ℕ) (Y : ℝ) := sSup (defects A X Y)

variable {A B : Family} {X m r : ℕ} {Y b : ℝ} {a : Tests}

theorem miss_bounds (a : Tests) (m : ℕ) (s : Finset ℤ) :
    0 ≤ avg s (miss a m) ∧ avg s (miss a m) ≤ 1 := by
  have h (n : ℤ) : 0 ≤ miss a m n ∧ miss a m n ≤ 1 := by
    rcases dichotomy a m n with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> norm_num
  exact ⟨div_nonneg (sum_nonneg fun n _ => (h n).1) (by positivity),
    (avg_mono fun n _ => (h n).2).trans (avg_one_le s)⟩

theorem gap_le_one (a : Tests) (m X : ℕ) (z : ℤ) : |gap a m X z| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := miss_bounds a m (window X z)
  obtain ⟨h₃,h₄⟩ := miss_bounds a m (periodSet m)
  unfold gap
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem defects_bound (A : Family) (X : ℕ) (Y : ℝ) : BddAbove (defects A X Y) := by
  refine ⟨1,?_⟩
  rintro e (rfl | ⟨a,z,_,_,rfl⟩)
  · exact zero_le_one
  · exact gap_le_one _ _ _ _

theorem le_delta (h : grouped a ⌊Y⌋₊) (ha : A a ⌊Y⌋₊) (X : ℕ) (z : ℤ) :
    |gap a ⌊Y⌋₊ X z| ≤ delta A X Y :=
  le_csSup (defects_bound A X Y) (Or.inr ⟨a,z,h,ha,rfl⟩)

theorem delta_nonneg (A : Family) (X : ℕ) (Y : ℝ) : 0 ≤ delta A X Y :=
  le_csSup (defects_bound A X Y) (Or.inl rfl)

theorem delta_le (hb : 0 ≤ b)
    (h : ∀ (a : Tests), grouped a ⌊Y⌋₊ → A a ⌊Y⌋₊ → ∀ z, |gap a ⌊Y⌋₊ X z| ≤ b) :
    delta A X Y ≤ b := by
  apply csSup_le (show (defects A X Y).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro e (rfl | ⟨a,z,hg,ha,rfl⟩)
  · exact hb
  · exact h a hg ha z

theorem delta_one (A : Family) (X : ℕ) (Y : ℝ) : delta A X Y ≤ 1 :=
  delta_le zero_le_one fun a _ _ => gap_le_one a _ X

theorem delta_mono (h : ∀ a m, A a m → B a m) (X : ℕ) (Y : ℝ) :
    delta A X Y ≤ delta B X Y := by
  refine delta_le (delta_nonneg _ _ _) fun a hg ha z => ?_
  exact le_delta hg (h _ _ ha) X z

theorem delta_all (A : Family) (X : ℕ) (Y : ℝ) :
    delta A X Y ≤ delta allTests X Y := delta_mono (fun _ _ _ => trivial) _ _

theorem prime_rank (hr : 1 ≤ r) (h : primesOnly a m) : ofRank r a m := by
  intro j hj he
  simpa only [(h j hj he).primeFactors,card_singleton] using hr

theorem delta_primes (hr : 1 ≤ r) (X : ℕ) (Y : ℝ) :
    delta primesOnly X Y ≤ delta (ofRank r) X Y :=
  delta_mono (fun _ _ h => prime_rank hr h) X Y

theorem grouped_divides (h : grouped a m) : Divides a m m.factorial :=
  fun i hi => Nat.dvd_factorial (a i).pos (by rw [h i hi]; exact hi)

theorem grouped_size (hy : 0 ≤ Y) (h : grouped a ⌊Y⌋₊) :
    ∀ i < ⌊Y⌋₊, ((a i).q:ℝ) ≤ Y := by
  intro i hi
  rw [h i hi]
  exact (Nat.cast_le.mpr hi).trans (Nat.floor_le hy)

end HypercubeSieve
