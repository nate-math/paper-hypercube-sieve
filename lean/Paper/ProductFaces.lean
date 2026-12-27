module

public import Paper.Orthogonal

/-!
# A pair of independent letters in each coordinate

If two corners pick different letters on a used coordinate, averaging
over that pair gives zero. This gives a closed formula for the averaged
squared face sum, without a basis on the individual alphabets.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable (π : ∀ i, Law (α i)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open Cube

def agree (U V : Finset ι) : Finset ι := univ.filter fun i => i ∈ U ↔ i ∈ V

@[simp] theorem mem_agree {i : ι} {U V : Finset ι} :
    i ∈ agree U V ↔ (i ∈ U ↔ i ∈ V) := by simp [agree]

theorem pair_energy (f : World α → F) (U V : Finset ι) :
    ((law π).mean fun x => (law π).mean fun y => ⟪f (mix U x y),f (mix V x y)⟫) =
      ∑ S, if S ⊆ agree U V then energy π f S else 0 := by
  rw [← swap π U (fun x y => ⟪f (mix U x y),f (mix V x y)⟫)]
  have he (x y : World α) : mix V (mix U x y) (mix U y x) = mix (agree U V) x y := by
    funext i
    by_cases h : i ∈ U <;> by_cases h' : i ∈ V <;> simp [mix,h,h']
  have hp : univ.filter (fun S => S ⊆ agree U V) = (agree U V).powerset := by ext; simp
  simp only [mix_twice,he,coupled,← sum_filter,hp]

theorem signed_row (J A S u : Finset ι) (ha : A ⊆ J) :
    (∑ B ∈ J.powerset, if S ⊆ agree (u ∆ A) (u ∆ B)
      then sign (u ∆ A) * sign (u ∆ B) else 0) = if J ⊆ S then 1 else 0 := by
  by_cases h : J ⊆ S
  · rw [ite_eq_left h, sum_eq_single_of_mem A (mem_powerset.mpr ha)]
    · simp [show S ⊆ agree (u ∆ A) (u ∆ A) from fun i _ => mem_agree.mpr Iff.rfl,
        ← sq, ← sq_abs (sign _)]
    · intro B hb he
      refine ite_eq_right fun heq => he ?_
      ext i
      by_cases hi : i ∈ J
      · have hr := mem_agree.mp (heq (h hi))
        by_cases hu : i ∈ u <;> simp [mem_symmDiff,hu] at hr <;> tauto
      · simp [show i ∉ A from fun h => hi (ha h),
          show i ∉ B from fun h => hi (mem_powerset.mp hb h)]
  · rw [ite_eq_right h]
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    rw [← insert_erase hi, sum_powerset_insert (notMem_erase i J), ← sum_add_distrib]
    refine sum_eq_zero fun B hB => ?_
    have hb : i ∉ B := fun h => notMem_erase i J (mem_powerset.mp hB h)
    have he : insert i B = B ∆ {i} := by
      rw [symmDiff_eq_union (disjoint_singleton_right.mpr hb), union_singleton]
    have hg : (S ⊆ agree (u ∆ A) (u ∆ insert i B)) ↔ (S ⊆ agree (u ∆ A) (u ∆ B)) := by
      have hr (j : ι) (hj : j ∈ S) :
          j ∈ agree (u ∆ A) (u ∆ insert i B) ↔ j ∈ agree (u ∆ A) (u ∆ B) := by
        have hji : j ≠ i := by rintro rfl; exact hn hj
        simp [mem_symmDiff,hji]
      exact ⟨fun h j hj => (hr j hj).mp (h hj),fun h j hj => (hr j hj).mpr (h hj)⟩
    simp only [hg]
    split
    · rw [he, ← symmDiff_assoc, sign_toggle, mul_neg, add_neg_cancel]
    · simp

def sample (f : World α → F) (x y : World α) (U : Finset ι) :=
  sign U • f (mix U x y)

theorem product_faces (f : World α → F) (J u : Finset ι) :
    ((law π).mean fun x => (law π).mean fun y => ‖face (sample f x y) J u‖^2) =
      ∑ S, (if J ⊆ S then (2:ℝ)^J.card else 0) * energy π f S := by
  have h (A B : Finset ι) :
      ((law π).mean fun x => (law π).mean fun y =>
        ⟪sample f x y (u ∆ A),sample f x y (u ∆ B)⟫) =
      ∑ S, (if S ⊆ agree (u ∆ A) (u ∆ B) then sign (u ∆ A)*sign (u ∆ B) else 0) *
        energy π f S := by
    simp only [sample,real_inner_smul_left,inner_smul_right,Law.mul,pair_energy,mul_sum]
    refine sum_congr rfl fun S _ => ?_
    split <;> ring
  simp only [face, ← real_inner_self_eq_norm_sq, inner_sum, sum_inner, Law.sums, h]
  rw [sum_comm]
  have ha (A : Finset ι) (hA : A ∈ J.powerset) :
      (∑ B ∈ J.powerset, ∑ S, (if S ⊆ agree (u ∆ A) (u ∆ B)
        then sign (u ∆ A)*sign (u ∆ B) else 0) * energy π f S) =
        ∑ S, (if J ⊆ S then 1 else 0) * energy π f S := by
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_mul, signed_row _ _ _ _ (mem_powerset.mp hA)]
  rw [sum_congr rfl ha, sum_const,nsmul_eq_mul,card_powerset,mul_sum]
  push_cast
  refine sum_congr rfl fun S _ => ?_
  split <;> simp

end HypercubeSieve.Product
