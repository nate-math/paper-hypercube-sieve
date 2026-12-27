module

public import Paper.Balanced
public import Paper.Chains

/-!
# Faces with at most one free bit in each group

The product generating function can be evaluated without any expansion
over repeated prime-power levels. We only need downward closure when
we split a face at the current test.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators symmDiff

namespace HypercubeSieve.Cutoff.Chains
variable {ι κ : Type*} (z : Chains ι κ) [DecidableEq ι] [DecidableEq κ]

def group (S : Finset ι) (t : ι → ℝ) (p : κ) :=
  ∑ i ∈ S with z.key i = p, t i

theorem grouped (S : Finset ι) (P : Finset κ) (t : ι → ℝ)
    (hp : ∀ i ∈ S, z.key i ∈ P) :
    ∑ J ∈ z.choices S, (∏ i ∈ J, t i) =
      ∏ p ∈ P, (1 + z.group S t p) := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi⟩ := h
      have ha : z.away S i ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨i,hi, by simp⟩
      have hb : ∀ j ∈ z.away S i, z.key j ∈ P.erase (z.key i) := fun j hj =>
        mem_erase.mpr ⟨(mem_filter.mp hj).2, hp _ (mem_filter.mp hj).1⟩
      have he (J : Finset ι) (hj : J ∈ z.choices (z.away S i)) :
          (∏ j ∈ insert i J, t j) = t i * ∏ j ∈ J, t j :=
        prod_insert (fun h => (mem_filter.mp ((z.mem_choices.mp hj).1 h)).2 rfl)
      rw [z.choices_split hi, sum_congr rfl he, ← mul_sum, ih _ (erase_ssubset hi) _
          (fun j hj => hp _ (mem_erase.mp hj).2), ih _ ha _ hb,
          ← mul_prod_erase P _ (hp i hi), ← mul_prod_erase P (fun p => 1+z.group S t p) (hp i hi)]
      have hg : z.group S t (z.key i) = t i + z.group (S.erase i) t (z.key i) := by
        simp only [group, sum_filter]
        rw [← add_sum_erase S _ hi]
        simp
      have hk (p : κ) (h : p ∈ P.erase (z.key i)) :
          1 + z.group (S.erase i) t p = 1 + z.group S t p := by
        simp only [group, sum_filter]
        rw [← add_sum_erase S _ hi, ite_eq_right (mem_erase.mp h).1.symm, zero_add]
      have hm (p : κ) (h : p ∈ P.erase (z.key i)) :
          1 + z.group (z.away S i) t p = 1 + z.group S t p := by
        rw [group, group, away, filter_filter]
        have : (fun j => z.key j ≠ z.key i ∧ z.key j = p) = (fun j => z.key j = p) := by
          ext j
          exact and_iff_right_of_imp fun hj => hj ▸ (mem_erase.mp h).1
        simp only [this]
      rw [prod_congr rfl hk, prod_congr rfl hm, hg]
      ring
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [choices, sum_filter, group]

omit [DecidableEq ι] in
theorem gen_eq (S : Finset ι) (P : Finset κ) (t : ι → ℝ)
    (hp : ∀ i ∈ S, z.key i ∈ P) (c : ℝ) :
    Cube.gen (z.group S t) P c =
      ∑ J ∈ z.choices S, (∏ i ∈ J, t i) * c^J.card := by
  classical
  have he (J : Finset ι) :
      (∏ i ∈ J, t i) * c^J.card = ∏ i ∈ J, c*t i := by
    rw [prod_mul_distrib, prod_const, mul_comm]
  simp_rw [he]
  rw [z.grouped _ _ _ hp]
  simp [Cube.gen, group, mul_sum]

theorem pay (S : Finset ι) (P : Finset κ) (t : ι → ℝ)
    (hp : ∀ i ∈ S, z.key i ∈ P) (R : ℝ) :
    (∑ B ∈ (z.choices S).erase ∅, (∏ i ∈ B, t i) *
          (4^B.card + ((2:ℝ)^B.card-1)^2 * R)) =
      Cube.gen (z.group S t) P 4 - 1 + Cube.failure (z.group S t) P * R := by
  have he : ∅ ∈ z.choices S := by simp [choices]
  have he' (B : Finset ι) : (4:ℝ)^B.card = ((2:ℝ)^B.card)^2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [sum_erase_eq_sub he, Cube.failure, z.gen_eq S P t hp 4, z.gen_eq S P t hp 2,
    z.gen_eq S P t hp 1, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_mul]
  simp only [card_empty, prod_empty, pow_zero, one_mul, sub_self,
    zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  rw [sub_add_eq_add_sub, ← sum_add_distrib]
  refine congrArg (· - 1) (sum_congr rfl fun B _ => ?_)
  rw [he']
  ring

end HypercubeSieve.Cutoff.Chains
