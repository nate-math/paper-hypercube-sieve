module

public import Paper.Shifts

/-! Transfer of the weighted decision-list bound to cyclic Fourier coefficients. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators symmDiff

namespace HypercubeSieve

variable {M : ℕ} [NeZero M] {ι : Type*} [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A list of arbitrary periodic predicates with a specified common period.
No assumption is made about intersections or multiplicities. -/
structure System (M : ℕ) where
  m : ℕ
  q : ℕ → ℕ
  dvd : ∀ j < m, q j ∣ M
  test : ℕ → ZMod M → Prop
  periodic : ∀ j < m, ∀ x t, test j (x + (q j : ZMod M)*t) ↔ test j x

namespace System

variable (s : System M)

def rank (x : ZMod M) := firstHit s.m s.test x

def hit (x : ZMod M) : ℝ := if s.rank x < s.m then 1 else 0

def p : ℝ := 𝔼 x, s.hit x

omit [NeZero M] in
theorem rank_le (x : ZMod M) : s.rank x ≤ s.m := firstHit_le _ _ _

omit [NeZero M] in
theorem hit_iff (x : ZMod M) : s.hit x = 1 ↔ ∃ j < s.m, s.test j x := by
  rw [← firstHit_lt, hit, rank]
  split <;> simp_all

theorem pos {j : ℕ} (hj : j < s.m) : 0 < s.q j :=
  Nat.pos_of_dvd_of_pos (s.dvd j hj) (NeZero.pos _)

end System

namespace Cyclic

omit [NeZero M] in
theorem offset_toggle (h t : ι → ZMod M) (x : Finset ι) (i : ι) :
    ∃ u, offset h t (x ∆ {i}) = offset h t x + h i * u := by
  by_cases hi : i ∈ x
  · have he : x ∆ {i} = x.erase i := by
      ext a
      by_cases ha : a = i <;> simp [mem_symmDiff,ha,hi]
    refine ⟨-t i, ?_⟩
    rw [he, mul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact sum_erase_add _ _ hi
  · refine ⟨t i, ?_⟩
    rw [symmDiff_eq_union (disjoint_singleton_right.mpr hi), union_singleton, offset,
      sum_insert hi, add_comm]
    rfl

omit [NeZero M] in
theorem reads (s : System M) (h t : ι → ZMod M) (S : ℕ → Finset ι)
    (hs : ∀ j < s.m, ∀ i ∉ S j, (s.q j : ZMod M) ∣ h i) (n : ZMod M) :
    ∀ j < s.m, ∀ x A, Disjoint A (S j) → s.test j (n + offset h t x) →
      s.test j (n + offset h t (x ∆ A)) := by
  intro j hj x A ha hx
  induction A using Finset.induction_on with
  | empty => rwa [show x ∆ (∅ : Finset ι) = x from symmDiff_bot _]
  | @insert i A hi ih =>
    obtain ⟨his,has⟩ := disjoint_insert_left.mp ha
    obtain ⟨b,hb⟩ := hs j hj i his
    have he : insert i A = A ∆ {i} := by
      rw [symmDiff_eq_union (disjoint_singleton_right.mpr hi), union_singleton]
    obtain ⟨u,hu⟩ := offset_toggle h t (x ∆ A) i
    rw [he, ← symmDiff_assoc, hu, ← add_assoc, hb, mul_assoc, s.periodic j hj]
    exact ih has

variable [Fintype ι]

theorem subsets_weight (t : ι → ℝ) (A : Finset ι) :
    ∑ J : Finset ι, (∏ i ∈ J, t i / 2) *
      (if J ⊆ A then (2:ℝ)^J.card else 0) = ∏ i ∈ A, (1+t i) := by
  have he : univ.filter (fun J => J ⊆ A) = A.powerset := by ext; simp
  simp only [prod_div_distrib, prod_const, mul_ite, div_mul_cancel₀ _ (by positivity : (2:ℝ)^_ ≠ 0),
    mul_zero, ← sum_filter, he, prod_one_add]

theorem average_cube (V : ZMod M → E) (h : ι → ZMod M) (J : Finset ι) :
    𝔼 t, 𝔼 n, 𝔼 x, ‖Cube.face (sample V h t n) J x‖^2 =
      ∑ k, (if J ⊆ active h k then (2:ℝ)^J.card else 0) * ‖coef V k‖^2 := by
  simp_rw [expect_comm (univ : Finset (ZMod M)) (univ : Finset (Finset ι))]
  rw [expect_comm]
  simp_rw [averaged_faces]
  exact Fintype.expect_const _

/-- The moment identity for arbitrary weights, before applying a Boolean estimate. -/
theorem transfer (V : ZMod M → E) (h : ι → ZMod M) (t : ι → ℝ) :
    𝔼 a, 𝔼 n, ∑ J : Finset ι, (∏ i ∈ J, t i / 2) *
        (𝔼 x, ‖Cube.face (sample V h a n) J x‖^2) =
      ∑ k, (∏ i ∈ active h k, (1+t i)) * ‖coef V k‖^2 := by
  simp_rw [expect_sum_comm, ← mul_expect, average_cube, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [← mul_assoc, ← sum_mul, subsets_weight]

omit [DecidableEq ι] in
theorem mean_hit (s : System M) (h a : ι → ZMod M) :
    𝔼 n, 𝔼 x, s.hit (n + offset h a x) = s.p := by
  rw [expect_comm]
  have e (x : Finset ι) : 𝔼 n, s.hit (n + offset h a x) = s.p :=
    Fintype.expect_equiv (Equiv.addRight (offset h a x)) _ _ fun _ => rfl
  simp_rw [e, Fintype.expect_const]

/-- A first-hit moment for arbitrary cyclic subgroups. -/
theorem cyclic_moment (s : System M) (v : ℕ → E) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ 1)
    (hz : v s.m = 0) (h : ι → ZMod M) (S : ℕ → Finset ι)
    (hs : ∀ j < s.m, ∀ i ∉ S j, (s.q j : ZMod M) ∣ h i)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) {L : ℝ} (hl : 1 ≤ L)
    (hd : Cube.threshold L < 1) (width : ∀ j < s.m, (∏ i ∈ S j, (1 + t i)) ≤ L) :
    (∑ k, (∏ i ∈ active h k, (1+t i)) * ‖coef (v ∘ s.rank) k‖^2) ≤
      (1 + Cube.overhead L) * s.p := by
  rw [← transfer]
  refine (expect_le_expect (g := fun _ => (1 + Cube.overhead L) * s.p) ?_).trans_eq
    (Fintype.expect_const _)
  intro a _
  rw [← mean_hit s h a, mul_expect]
  refine expect_le_expect fun n _ => ?_
  exact Cube.weighted s.m (fun j x => s.test j (n + offset h a x)) S
    (reads s h a S hs n) v hv hz t ht hl hd width

end Cyclic
end HypercubeSieve
