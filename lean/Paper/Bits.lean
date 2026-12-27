module

public import Paper.ProductMoment

/-! On the fair cube a used coordinate reverses the sign of a component. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
open Cube

def fair (_i : ι) : Law Bool where
  mass _ := 1/2
  nonneg _ := by norm_num
  total := by simp

def bits : Finset ι ≃ (ι → Bool) where
  toFun U i := decide (i ∈ U)
  invFun x := univ.filter fun i => x i = true
  left_inv U := by ext; simp
  right_inv x := by ext; simp

@[simp] theorem bits_true (U : Finset ι) (i : ι) :
    bits U i = true ↔ i ∈ U := by simp [bits]

theorem uniform (f : (ι → Bool) → ℝ) :
    (law fair).mean f = 𝔼 u, f (bits u) := by
  have he := Fintype.sum_equiv (bits (ι := ι)) _ f (fun _ => rfl)
  rw [Law.mean_real,expect_eq_sum_div_card,he]
  simp [law,fair,← mul_sum,Fintype.card_finset,div_eq_inv_mul]

theorem one_bit (f : (ι → Bool) → F) (i : ι) (u : Finset ι) :
    project fair (univ.erase i) f (bits u) + project fair (univ.erase i) f (bits u) =
      f (bits u) + f (bits (u ∆ {i})) := by
  have h : (law (fair (ι := ι))).mass = fun _ => (1/2:ℝ)^Fintype.card ι := by
    ext
    simp [law,fair]
  let e := (symmDiff_left_involutive ({i} : Finset ι)).toPerm _
  let g := fun x => f (mix (univ.erase i) (bits u) x)
  have he : (∑ v, g (bits v)) = ∑ v, g (bits (v ∆ {i})) :=
    (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  have hb (v : Finset ι) : mix (univ.erase i) (bits u) (bits v) =
      if (i ∈ u ↔ i ∈ v) then bits u else bits (u ∆ {i}) := by
    ext j
    by_cases hj : j = i
    · subst j
      by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;>
        simp [mix,hu,hv,bits,mem_symmDiff]
    · split <;> simp [mix,hj,bits,mem_symmDiff]
  have hc (v : Finset ι) :
      g (bits v) + g (bits (v ∆ {i})) = f (bits u) + f (bits (u ∆ {i})) := by
    unfold g
    rw [hb,hb]
    by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;>
      simp [mem_symmDiff,hu,hv,add_comm]
  change (law fair).mean g + (law fair).mean g = _
  have ha : (law fair).mean g = ((1/2:ℝ)^Fintype.card ι) • ∑ v, g (bits v) := by
    rw [Law.mean, h, ← smul_sum]
    exact congrArg _ (Fintype.sum_equiv bits _ _ fun _ => rfl).symm
  rw [ha]
  conv => lhs; rhs; rw [he]
  rw [← smul_add, ← sum_add_distrib]
  simp_rw [hc]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  simp [Fintype.card_finset]

theorem signed_toggle (f : (ι → Bool) → F) (S u : Finset ι) (i : ι) :
    sign (u ∆ {i}) • part fair f S (bits (u ∆ {i})) =
    if i ∈ S then sign u • part fair f S (bits u) else -(sign u • part fair f S (bits u)) := by
  rw [sign_toggle]
  split
  · next hi =>
    have hn : ¬ S ⊆ univ.erase i := fun hh => notMem_erase i univ (hh hi)
    have h := one_bit (part fair f S) i u
    rw [project_part,ite_eq_right hn,zero_add] at h
    rw [eq_neg_of_add_eq_zero_right h.symm,neg_smul,smul_neg,neg_neg]
  · next hi =>
    have he : part fair f S (bits (u ∆ {i})) = part fair f S (bits u) := by
      refine part_reads fair f S _ _ fun j hj => ?_
      have h : j ≠ i := fun hh => hi (hh ▸ hj)
      simp [bits,mem_symmDiff,h]
    rw [he,neg_smul]

end HypercubeSieve.Product
