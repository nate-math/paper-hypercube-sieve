module

public import Paper.Grouped

/-!
# Transfer for grouped levels

Only faces with distinct keys contribute. This modification is made in
the charged sum itself, before the projection onto the cyclic frequencies.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators symmDiff

namespace HypercubeSieve.Cutoff.Chains

variable {ι κ : Type*} (z : Chains ι κ)

open Classical in
def weight (t : ι → ℝ) (J : Finset ι) :=
  if Set.InjOn z.key (J : Set ι) then ∏ i ∈ J, t i else 0

theorem weight_pos (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (J : Finset ι) :
    0 ≤ z.weight t J := by
  unfold weight
  split
  · exact prod_nonneg fun i _ => ht i
  · exact le_rfl

variable [DecidableEq ι] [DecidableEq κ]
omit [DecidableEq κ] in
theorem weight_mul (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (A B : Finset ι) (h : Disjoint A B) :
    z.weight t (A ∪ B) ≤ z.weight t A * z.weight t B := by
  classical
  by_cases ha : Set.InjOn z.key (↑(A ∪ B) : Set ι)
  · have hA := ha.mono (show (↑A : Set ι) ⊆ ↑(A ∪ B) from coe_subset.mpr subset_union_left)
    have hB := ha.mono (show (↑B : Set ι) ⊆ ↑(A ∪ B) from coe_subset.mpr subset_union_right)
    simp only [weight, ite_eq_left ha, ite_eq_left hA, ite_eq_left hB, prod_union h, le_refl]
  · rw [weight, ite_eq_right ha]
    exact mul_nonneg (z.weight_pos _ ht _) (z.weight_pos _ ht _)

theorem face_pay (S : Finset ι) (P : Finset κ) (t : ι → ℝ)
    (hp : ∀ i ∈ S, z.key i ∈ P) (R : ℝ) :
    (∑ B ∈ S.powerset.erase ∅, z.weight t B *
          (4^B.card + ((2:ℝ)^B.card-1)^2 * R)) =
      Cube.gen (z.group S t) P 4 - 1 + Cube.failure (z.group S t) P * R := by
  rw [← z.pay S P t hp]
  simp only [choices, weight, ← filter_erase, sum_filter, ite_mul, zero_mul]
  refine sum_congr rfl fun J _ => ?_
  split_ifs <;> rfl

variable [Fintype ι]

theorem spectrum (A : Finset ι) (P : Finset κ) (t : ι → ℝ)
    (hp : ∀ i ∈ A, z.key i ∈ P) :
    ∑ J : Finset ι, z.weight t J / 2^J.card *
      (if J ⊆ A then (2:ℝ)^J.card else 0) = Cube.gen (z.group A t) P 1 := by
  have he : univ.filter (fun J => J ⊆ A) = A.powerset := by ext; simp
  simp only [mul_ite, div_mul_cancel₀ _ (by positivity : (2:ℝ)^_ ≠ 0), mul_zero,
    ← sum_filter, he]
  rw [z.gen_eq A P t hp 1]
  simp [choices, weight, sum_filter]

open Cyclic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : ℕ} [NeZero M]

/-- Transfer with grouped levels for arbitrary Hilbert labels. -/
theorem transfer (s : System M) (v : ℕ → E) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ 1)
    (hz : v s.m = 0) (h : ι → ZMod M) (S : ℕ → Finset ι)
    (hs : ∀ j < s.m, ∀ i ∉ S j, (s.q j : ZMod M) ∣ h i)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) {R : ℝ} (hr : 0 ≤ R)
    (hcost : ∀ j < s.m, let u := z.group (S j) t; let P := (S j).image z.key
      Cube.gen u P 4 - 1 + Cube.failure u P * R ≤ R) :
    (∑ k, Cube.gen (z.group (active h k) t) ((active h k).image z.key) 1 *
      ‖coef (v ∘ s.rank) k‖^2) ≤ (1 + R) * s.p := by
  let V := v ∘ s.rank
  have he : 𝔼 a, 𝔼 n, ∑ J : Finset ι, (z.weight t J / 2^J.card) *
        (𝔼 x, ‖Cube.face (sample V h a n) J x‖^2) =
      ∑ k, Cube.gen (z.group (active h k) t) ((active h k).image z.key) 1 *
        ‖coef V k‖^2 := by
    simp_rw [expect_sum_comm, ← mul_expect, average_cube, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [← mul_assoc, ← sum_mul, z.spectrum _ _ t (fun i hi => mem_image_of_mem z.key hi)]
  rw [← he]
  refine (expect_le_expect (g := fun _ => (1 + R) * s.p) ?_).trans_eq (Fintype.expect_const _)
  intro a _
  rw [← mean_hit s h a, mul_expect]
  refine expect_le_expect fun n _ => ?_
  let d := Cube.select s.m (fun j x => s.test j (n + offset h a x)) S (reads s h a S hs n)
  refine d.moment v hv hz (z.weight t) (z.weight_pos _ ht) (by simp [weight])
    (z.weight_mul t ht) hr fun x => ?_
  have hed : d.bits x = if d.rank x < s.m then S (d.rank x) else ∅ := rfl
  rw [hed]
  split
  · rw [z.face_pay _ _ t (fun i hi => mem_image_of_mem z.key hi)]
    exact hcost _ (by assumption)
  · simpa using hr

end HypercubeSieve.Cutoff.Chains
