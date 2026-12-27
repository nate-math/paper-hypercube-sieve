module

public import Paper.Resample
public import Paper.Cube

/-!
# The orthogonal components of a function on a finite product

We use Möbius inversion under inclusion. The only probabilistic
ingredient is the two-sample identity for keeping coordinates.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable (π : ∀ i, Law (α i)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Cube

omit [Fintype ι] in
theorem sign_insert {i : ι} {S : Finset ι} (hi : i ∉ S) : sign (insert i S) = -sign S := by
  rw [sign, sign, card_insert_of_notMem hi, pow_succ]
  ring

def mob (f : Finset ι → E) (S : Finset ι) :=
  ∑ B ∈ S.powerset, sign B • f (S \ B)

omit [Fintype ι] in
theorem mob_insert (f : Finset ι → E) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    mob f (insert i S) = mob (fun T => f (insert i T)) S - mob f S := by
  rw [mob, sum_powerset_insert hi, mob, mob, sub_eq_add_neg, ← sum_neg_distrib]
  have h (B : Finset ι) (hb : B ∈ S.powerset) : i ∉ B :=
    fun h => hi (mem_powerset.mp hb h)
  congr 1
  · refine sum_congr rfl fun B hb => ?_
    rw [show insert i S \ B = insert i (S \ B) by
      ext j; by_cases hj : j = i <;> simp [hj,h B hb]]
  · refine sum_congr rfl fun B hb => ?_
    rw [sign_insert (h B hb), neg_smul, show insert i S \ insert i B = S \ B by
      ext j; by_cases hj : j = i <;> simp [hj,hi]]

omit [Fintype ι] in
theorem mob_sum (f : Finset ι → E) (A : Finset ι) :
    ∑ S ∈ A.powerset, mob f S = f A := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [mob, sign]
  | @insert i A hi ih =>
    rw [sum_powerset_insert hi]
    have he (S : Finset ι) (hs : S ∈ A.powerset) :
        mob f (insert i S) = mob (fun T => f (insert i T)) S - mob f S :=
      mob_insert f (fun h => hi (mem_powerset.mp hs h))
    rw [sum_congr rfl he, sum_sub_distrib, ih, ih, add_sub_cancel]

omit [Fintype ι] in
theorem mob_ignore (f : Finset ι → E) {i : ι} {S : Finset ι} (hi : i ∈ S)
    (h : ∀ T, f (insert i T) = f T) : mob f S = 0 := by
  have he := mob_insert f (notMem_erase i S)
  rw [insert_erase hi, show (fun T => f (insert i T)) = f from funext h, sub_self] at he
  exact he

def part (f : World α → E) (S : Finset ι) (x : World α) :=
  mob (fun T => project π T f x) S

theorem parts (f : World α → E) (A : Finset ι) (x : World α) :
    ∑ S ∈ A.powerset, part π f S x = project π A f x := mob_sum _ _

theorem full (f : World α → E) (x : World α) :
    ∑ S, part π f S x = f x := by
  simpa using parts π f univ x

theorem project_part (A : Finset ι) (f : World α → E) (S : Finset ι) (x : World α) :
    project π A (part π f S) x = if S ⊆ A then part π f S x else 0 := by
  have he : project π A (part π f S) x = mob (fun T => project π (A ∩ T) f x) S := by
    rw [project]
    simp only [part,mob,Law.sums,Law.scale]
    refine sum_congr rfl fun B _ => ?_
    rw [← project_twice π A (S \ B) f]
    rfl
  rw [he]
  split
  · next hs =>
    refine sum_congr rfl fun B _ => ?_
    simp only [inter_eq_right.mpr ((sdiff_subset (s := S) (t := B)).trans hs)]
  · next hs =>
    obtain ⟨i,hi,ha⟩ := not_subset.mp hs
    exact mob_ignore _ hi fun T => by
      rw [show A ∩ insert i T = A ∩ T by ext j; by_cases hj : j = i <;> simp [hj,ha]]

theorem part_reads (f : World α → E) (S : Finset ι) : Reads S (part π f S) := by
  have he : project π S (part π f S) = part π f S := funext fun x => by
    simp [project_part]
  exact he ▸ project_reads π S (part π f S)

theorem part_sum {κ : Type*} (A : Finset κ) (f : κ → World α → E) (S : Finset ι) (x : World α) :
    part π (fun y => ∑ j ∈ A, f j y) S x = ∑ j ∈ A, part π (f j) S x := by
  simp only [part,mob,project_sum,smul_sum]
  exact sum_comm

theorem part_scale (v : E) (f : World α → ℝ) (S : Finset ι) (x : World α) :
    part π (fun y => f y • v) S x = part π f S x • v := by
  simp only [part, mob, project_scale, smul_eq_mul, sum_smul, mul_smul]

end HypercubeSieve.Product
