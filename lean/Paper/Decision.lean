module

public import Paper.Weights

/-!
# Decision lists with coordinate-dependent costs

The Boolean estimate uses sums over faces, with no independence
assumption on the tests. In particular they may read overlapping sets.
-/

@[expose] public section

open Finset
open scoped BigOperators symmDiff

namespace HypercubeSieve

section First
variable {α : Type*} (m : ℕ) (test : ℕ → α → Prop)

theorem candidate (x : α) : ∃ j, j = m ∨ j < m ∧ test j x := ⟨m, Or.inl rfl⟩

open Classical in
/-- The indices are 0 through m-1, with m the default on a miss. -/
noncomputable def firstHit (x : α) : ℕ := Nat.find (candidate m test x)

theorem firstHit_spec (x : α) : firstHit m test x = m ∨
    firstHit m test x < m ∧ test (firstHit m test x) x := by
  classical
  exact Nat.find_spec (candidate m test x)

theorem firstHit_le (x : α) : firstHit m test x ≤ m := by
  classical
  exact Nat.find_min' (candidate m test x) (Or.inl rfl)

theorem firstHit_min {j : ℕ} (hj : j < m) {x : α} (hx : test j x) :
    firstHit m test x ≤ j := by
  classical
  exact Nat.find_min' (candidate m test x) (Or.inr ⟨hj, hx⟩)

theorem firstHit_lt (x : α) : firstHit m test x < m ↔ ∃ j < m, test j x := by
  constructor
  · intro h
    exact ⟨_,(firstHit_spec m test x).resolve_left h.ne⟩
  · rintro ⟨j,hj,hx⟩
    exact lt_of_le_of_lt (firstHit_min m test hj hx) hj

end First

namespace Cube

variable {ι E : Type*} [DecidableEq ι]

/-- Test j reads the bits in S j. Its acceptance set on those bits
is arbitrary. The index order resolves ties. -/
noncomputable def select (m : ℕ) (test : ℕ → Finset ι → Prop) (S : ℕ → Finset ι)
    (reads : ∀ j < m, ∀ x A, Disjoint A (S j) → test j x → test j (x ∆ A)) :
    Selection ι where
  m := m
  rank := firstHit m test
  read := fun j => if j < m then S j else ∅
  le := firstHit_le m test
  default := by simp
  stable := by
    intro x A h
    rcases firstHit_spec m test x with he | ⟨hj,hx⟩
    · rw [he]
      exact firstHit_le _ _ _
    · rw [ite_eq_left hj] at h
      exact firstHit_min _ _ hj (reads _ hj x A h hx)

variable [Fintype ι]

theorem mean_face (f : Finset ι → ℝ) (J : Finset ι) :
    (𝔼 x, face f J x) = (2:ℝ)^J.card * 𝔼 x, f x := by
  unfold face
  rw [expect_sum_comm]
  calc
    _ = ∑ _A ∈ J.powerset, 𝔼 x, f x := by
      refine sum_congr rfl fun A _ => ?_
      rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
      exact congrArg (· / _) (Fintype.sum_equiv ((symmDiff_left_involutive A).toPerm _)
        _ _ (fun _ => rfl))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset]; push_cast; rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Faces may have submultiplicative weights. In particular, some
groups of bits can be ineligible to appear together. -/
theorem Selection.moment (d : Selection ι) (v : ℕ → E)
    (hv : ∀ j ≤ d.m, ‖v j‖ ≤ 1) (hz : v d.m = 0)
    (w : Finset ι → ℝ) (hw : ∀ J, 0 ≤ w J) (hw0 : w ∅ = 1)
    (hmul : ∀ A B, Disjoint A B → w (A ∪ B) ≤ w A * w B) {R : ℝ} (hr : 0 ≤ R)
    (hcost : ∀ x, (∑ B ∈ (d.bits x).powerset.erase ∅, w B *
        (4^B.card + ((2:ℝ)^B.card-1)^2 * R)) ≤ R) :
    (∑ J : Finset ι, (w J / 2^J.card) * (𝔼 x, ‖face (d.signed v) J x‖^2)) ≤
      (1+R) * 𝔼 x, d.hit x := by
  let n := Fintype.card ι
  have free (J : Finset ι) (hj : J ≠ ∅) :
      (w J / 2^J.card) * (𝔼 x, ‖face (d.signed v) J x‖^2) ≤
      w J * (𝔼 x, d.charge n J x) := by
    refine (mul_le_mul_of_nonneg_left (expect_le_expect
      (fun x _ => d.restriction v hv n J x (nonempty_iff_ne_empty.mpr hj)
        (card_le_univ J))) (div_nonneg (hw J) (by positivity))).trans_eq ?_
    rw [mean_face, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  have paid (x : Finset ι) :
      (∑ J : Finset ι, w J * d.charge n J x) ≤ R * d.hit x := by
    rcases (d.le x).eq_or_lt with hx | hx
    · simp [d.charge_miss n _ x hx, hit, hx]
    · simpa only [powerset_univ, hit, ite_eq_left hx, mul_one] using
        d.total_charge w hw hw0 hr hmul hcost n univ x
  have base (x : Finset ι) : ‖face (d.signed v) ∅ x‖^2 ≤ d.hit x := by
    have hs : face (d.signed v) ∅ x = d.signed v x := by
      simp [face, show x ∆ (∅ : Finset ι) = x from symmDiff_bot _]
    rw [hs, signed_norm]
    rcases (d.le x).eq_or_lt with hx | hx
    · simp [hit, hx, hz]
    · simpa [hit, hx] using pow_le_pow_left₀ (norm_nonneg _) (hv _ (d.le x)) 2
  rw [← sum_erase_add _ _ (mem_univ (∅ : Finset ι)), hw0, card_empty, pow_zero, div_one, one_mul,
    add_mul, one_mul, add_comm (𝔼 x, d.hit x)]
  refine add_le_add ((sum_le_sum fun J hj => free J (mem_erase.mp hj).1).trans ?_)
    (expect_le_expect fun x _ => base x)
  have h := expect_le_expect (s := univ) fun x _ => paid x
  rw [expect_sum_comm, ← mul_expect] at h
  simp_rw [← mul_expect] at h
  rw [sum_erase_eq_sub (mem_univ (∅ : Finset ι))]
  simpa only [charge_empty, expect_const_zero, mul_zero, sub_zero] using h

/-- Weighted decision-list bound with a common multiplicative budget L
for the coordinates read by any one test. -/
theorem weighted (m : ℕ) (test : ℕ → Finset ι → Prop) (S : ℕ → Finset ι)
    (reads : ∀ j < m, ∀ x A, Disjoint A (S j) → test j x → test j (x ∆ A))
    (v : ℕ → E) (hv : ∀ j ≤ m, ‖v j‖ ≤ 1) (hz : v m = 0)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) {L : ℝ} (hl : 1 ≤ L)
    (hd : threshold L < 1) (width : ∀ j < m, (∏ i ∈ S j, (1 + t i)) ≤ L) :
    (∑ J : Finset ι, (∏ i ∈ J, t i / 2) *
      (𝔼 x, ‖face (fun y => sign y • v (firstHit m test y)) J x‖^2)) ≤
      (1 + overhead L) * 𝔼 x, if firstHit m test x < m then (1:ℝ) else 0 := by
  let d := select m test S reads
  have hr := overhead_nonneg hl hd
  simp only [prod_div_distrib, prod_const]
  refine d.moment v hv hz (fun J => ∏ i ∈ J, t i)
    (fun J => prod_nonneg fun i _ => ht i) (by simp)
      (fun A B h => (prod_union h).le) hr fun x => ?_
  rw [group_sum]
  have hw : (∏ i ∈ d.bits x, (1+t i)) ≤ L := by
    change (∏ i ∈ (if firstHit m test x < m then S (firstHit m test x) else ∅), _) ≤ L
    split
    · exact width _ (by assumption)
    · simpa using hl
  obtain ⟨ha,hb⟩ := group_bounds t ht hw
  exact (add_le_add (sub_le_sub_right ha 1)
    (mul_le_mul_of_nonneg_right hb hr)).trans_eq (overhead_bound hd)

end Cube
end HypercubeSieve
