module

public import Paper.ProductMoment
public import Paper.Degree

/-!
# The cutoff outside a witness

A multiplier depending on S minus A preserves any fixed value on a
fiber over A. This follows by expanding it as a linear combination of
conditional expectations that keep all the coordinates of A.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable (π : ∀ i, Law (α i)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]


theorem reverse_subset (A S T : Finset ι) :
    T ⊆ (S \ A)ᶜ ↔ S ⊆ A ∪ Tᶜ := by
  constructor
  · intro h i hi
    by_cases ha : i ∈ A
    · exact mem_union_left _ ha
    · exact mem_union_right _ (mem_compl.mpr fun ht =>
        mem_compl.mp (h ht) (mem_sdiff.mpr ⟨hi,ha⟩))
  · intro h i hi
    exact mem_compl.mpr fun h' => (mem_compl.mp
      ((mem_union.mp (h (mem_sdiff.mp h').1)).resolve_left (mem_sdiff.mp h').2)) hi

theorem preserve (A : Finset ι) (w : Finset ι → ℝ) (hw : w ∅ = 1)
    (f : World α → ℝ) (x : World α) (c : ℝ)
    (h : ∀ y, (∀ i ∈ A, x i = y i) → f y = c) :
    ∑ S, w (S \ A) * part π f S x = c := by
  let g := fun T : Finset ι => w Tᶜ
  have he (S : Finset ι) : w (S \ A) =
      ∑ T, if S ⊆ A ∪ Tᶜ then mob g T else 0 := by
    have hp : univ.filter (fun T => S ⊆ A ∪ Tᶜ) = (S \ A)ᶜ.powerset := by
      ext T
      simp only [mem_filter,mem_univ,true_and,mem_powerset,reverse_subset]
    rw [← sum_filter,hp,mob_sum]
    simp [g]
  have hc (T : Finset ι) : (∑ S, (if S ⊆ A ∪ Tᶜ then mob g T else 0) * part π f S x) =
      mob g T * c := by
    have hp : univ.filter (fun S => S ⊆ A ∪ Tᶜ) = (A ∪ Tᶜ).powerset := by ext; simp
    have hf : project π (A ∪ Tᶜ) f x = c := by
      refine ((law π).congr (g := fun _ => c) (fun y => h _ ?_)).trans ((law π).const c)
      intro i hi
      simp [mix,hi]
    simp only [ite_mul,zero_mul,← sum_filter,hp,← mul_sum,parts,hf]
  simp_rw [he,sum_mul]
  rw [sum_comm]
  simp_rw [hc,← sum_mul]
  have ha := mob_sum g univ
  simp only [powerset_univ,g,compl_univ,hw] at ha
  change (∑ T, mob g T)*c = c
  rw [show ∑ T, mob g T = 1 from ha,one_mul]

structure Mask (s : Family α) (L T : ℝ) (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] where
  row : ℕ → F
  col : Finset ι → F
  weight : Finset ι → ℝ
  unit : ∀ j ≤ s.m, ‖row j‖ ≤ 1
  miss : row s.m = 0
  size : ∀ S, ‖col S‖ ≤ 2
  high : ∀ S, T < (S.card:ℝ) → col S = 0
  one : weight ∅ = 1
  low : ∀ j < s.m, ∀ S : Finset ι, (S.card:ℝ) ≤ L → weight (S \ s.vars j) = 1
  factor : ∀ j < s.m, ∀ S, ⟪row j,col S⟫ = weight (S \ s.vars j)

namespace Family
variable (s : Family α)

def slice (j : ℕ) (x : World α) : ℝ := if j = s.rank x then 1 else 0

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] in
theorem slices (x : World α) : (∑ j ∈ range s.m, s.slice j x) = s.hit x := by
  simp [slice,hit]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] in
theorem miss {x : World α} (hx : s.hit x = 0) {j : ℕ} (hj : j < s.m)
    (y : World α) (h : ∀ i ∈ s.vars j, x i = y i) : s.slice j y = 0 := by
  unfold slice
  split
  · next he =>
    have ht := firstHit_spec s.m s.test y
    change j = firstHit _ _ _ at he
    rw [← he] at ht
    exact (zero_ne_one (hx.symm.trans ((s.hit_iff _).mpr
      ⟨j,hj,(s.local_test j hj x y h).mpr (ht.resolve_left hj.ne).2⟩))).elim
  · rfl

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] in
theorem label (v : ℕ → F) (hz : v s.m = 0) :
    v ∘ s.rank = fun x => ∑ j ∈ range s.m, (s.slice j x) • v j := by
  funext x
  rcases (firstHit_le s.m s.test x).eq_or_lt with hx | hx
  · simp [rank,slice,hx,hz]
  · rw [sum_eq_single_of_mem (firstHit s.m s.test x) (mem_range.mpr hx)]
    · simp [rank,slice]
    · exact fun j _ h => by simp [slice, rank, h]

theorem label_part (v : ℕ → F) (hz : v s.m = 0) (S : Finset ι) (x : World α) :
    part π (v ∘ s.rank) S x =
      ∑ j ∈ range s.m, part π (s.slice j) S x • v j := by
  rw [s.label _ hz,part_sum π _ (fun j y => s.slice j y • v j)]
  exact sum_congr rfl fun j _ => part_scale _ _ _ _ _

end Family
end HypercubeSieve.Product
