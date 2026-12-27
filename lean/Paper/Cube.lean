module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sums over faces of a Boolean cube

A corner is a finite set of coordinates. Flipping a set is symmetric
difference. We include the global parity in the summand, so a face sum
does not depend on the choice of its base corner.
-/

@[expose] public section

open Finset
open scoped BigOperators symmDiff

namespace HypercubeSieve.Cube

variable {ι E : Type*} [DecidableEq ι]

theorem split_subsets {B K : Finset ι} (hd : Disjoint B K)
    {V : Type*} [AddCommMonoid V] (f : Finset ι → V) :
    ∑ A ∈ (B ∪ K).powerset, f A =
      ∑ C ∈ B.powerset, ∑ T ∈ K.powerset, f (C ∪ T) := by
  rw [← sum_product' _ _ (fun C T => f (C ∪ T))]
  refine sum_bij' (fun A _ => (A ∩ B, A ∩ K)) (fun p _ => p.1 ∪ p.2)
    (fun A _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩) ?_ ?_ ?_ ?_
  · rintro ⟨C,T⟩ hp
    obtain ⟨hc,ht⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hc) (mem_powerset.mp ht))
  · intro A hA
    exact (inter_union_distrib_left A B K).symm.trans (inter_eq_left.mpr (mem_powerset.mp hA))
  · rintro ⟨C,T⟩ hp
    obtain ⟨hc,ht⟩ := mem_product.mp hp
    have hc' : C ⊆ B := mem_powerset.mp hc
    have ht' : T ⊆ K := mem_powerset.mp ht
    simp only [union_inter_distrib_right, inter_eq_left.mpr hc', inter_eq_left.mpr ht',
      disjoint_iff_inter_eq_empty.mp (hd.mono_left hc'),
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left ht'), union_empty, empty_union]
  · intro A hA
    exact congrArg f ((inter_eq_left.mpr (mem_powerset.mp hA)).symm.trans
      (inter_union_distrib_left A B K))

section Face

variable [NormedAddCommGroup E]

/-- Unnormalized sum over a face. -/
noncomputable def face (h : Finset ι → E) (J x : Finset ι) :=
  ∑ A ∈ J.powerset, h (x ∆ A)

theorem face_flip (h : Finset ι → E) {T J : Finset ι} (ht : T ⊆ J) (x : Finset ι) :
    face h J (x ∆ T) = face h J x := by
  have inside (A : Finset ι) (ha : A ∈ J.powerset) : T ∆ A ∈ J.powerset :=
    mem_powerset.mpr (symmDiff_subset_union.trans (union_subset ht (mem_powerset.mp ha)))
  exact sum_bij' (fun A _ => T ∆ A) (fun A _ => T ∆ A) inside inside
    (fun A _ => symmDiff_symmDiff_cancel_left T A)
    (fun A _ => symmDiff_symmDiff_cancel_left T A)
    (fun A _ => congrArg h (symmDiff_assoc x T A))

theorem face_union (h : Finset ι → E) {B K : Finset ι} (hd : Disjoint B K) (x : Finset ι) :
    face h (B ∪ K) x = ∑ A ∈ B.powerset, face h K (x ∆ A) := by
  unfold face
  rw [split_subsets hd]
  refine sum_congr rfl fun A hA => sum_congr rfl fun T hT => ?_
  rw [symmDiff_assoc, symmDiff_eq_union (hd.mono (mem_powerset.mp hA) (mem_powerset.mp hT))]

theorem face_sq (h : Finset ι → E) (hh : ∀ y, ‖h y‖ ≤ 1) (J x : Finset ι) :
    ‖face h J x‖ ^ 2 ≤ (4 : ℝ)^J.card := by
  have hb : ‖face h J x‖ ≤ (2:ℝ)^J.card := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun A _ => hh (x ∆ A)).trans ?_)
    simp [card_powerset]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem norm_sum_sq {κ : Type*} (s : Finset κ) (v : κ → E) :
    ‖∑ i ∈ s, v i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖v i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖v i‖)

/-- Only the failed answers contribute when a free coordinate remains
after reading the group B. -/
theorem continue_group (h : Finset ι → E) {B K x : Finset ι}
    (hd : Disjoint B K) (hz : face h K x = 0) :
    ‖face h (B ∪ K) x‖^2 ≤ ((2:ℝ)^B.card-1) *
      ∑ A ∈ B.powerset.erase ∅, ‖face h K (x ∆ A)‖^2 := by
  have hem : ∅ ∈ B.powerset := mem_powerset.mpr (empty_subset _)
  have hcard : ((B.powerset.erase ∅).card:ℝ) = (2:ℝ)^B.card-1 := by
    rw [card_erase_of_mem hem, Nat.cast_sub (card_pos.mpr ⟨_, hem⟩), card_powerset]
    push_cast
    rfl
  rw [face_union h hd, ← sum_erase_add _ _ hem, show x ∆ (∅ : Finset ι) = x from symmDiff_bot _, hz, add_zero, ← hcard]
  exact norm_sum_sq _ _

end Face

/-- The parity on corners. -/
def sign (x : Finset ι) : ℝ := (-1:ℝ)^x.card

omit [DecidableEq ι] in
@[simp] lemma sign_abs (x : Finset ι) : |sign x| = 1 := by simp [sign]

theorem sign_toggle (x : Finset ι) (i : ι) : sign (x ∆ {i}) = -sign x := by
  by_cases hi : i ∈ x
  · have he : x ∆ {i} = x.erase i := by
      ext a
      by_cases ha : a = i <;> simp [mem_symmDiff,ha,hi]
    have hc : x.card = (x.erase i).card + 1 := (card_erase_add_one hi).symm
    rw [he, sign, sign, hc, pow_succ]
    ring
  · have he : x ∆ {i} = insert i x := by
      ext a
      by_cases ha : a = i <;> simp [mem_symmDiff,ha,hi]
    rw [he, sign, sign, card_insert_of_notMem hi, pow_succ]
    ring

theorem face_constant [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Finset ι → E)
    {K x : Finset ι} (hk : K.Nonempty) (hc : ∀ A ⊆ K, g (x ∆ A) = g x) :
    face (fun y => sign y • g y) K x = 0 := by
  obtain ⟨i,hi⟩ := hk
  have hz : ∑ A ∈ K.powerset, sign (x ∆ A) = 0 := by
    rw [← insert_erase hi, sum_powerset_insert (notMem_erase i K), ← sum_add_distrib]
    refine sum_eq_zero fun A hA => ?_
    have hn : i ∉ A := fun h => (notMem_erase i K) (mem_powerset.mp hA h)
    have he : insert i A = A ∆ {i} := by
      rw [symmDiff_eq_union (disjoint_singleton_right.mpr hn), union_singleton]
    rw [he, ← symmDiff_assoc, sign_toggle, add_neg_cancel]
  unfold face
  calc
    _ = ∑ A ∈ K.powerset, (sign (x ∆ A)) • g x :=
      sum_congr rfl fun A hA => by dsimp; rw [hc A (mem_powerset.mp hA)]
    _ = 0 := by rw [← sum_smul, hz, zero_smul]

end HypercubeSieve.Cube
