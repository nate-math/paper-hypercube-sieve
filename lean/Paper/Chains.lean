module

public import Paper.Differences

/-!
# Telescoping on a product of chains

A subset of levels determines a rectangle if it contains every lower
level in each of its chains. The expansion picks at most one level
per chain. For prime-power chains this is divisor Möbius inversion.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve.Cutoff

structure Chains (ι κ : Type*) where
  key : ι → κ
  index : ι → ℕ
  unique : ∀ i j, key i = key j → index i = index j → i = j

namespace Chains

variable {ι κ : Type*} (z : Chains ι κ)

def Closed (S : Finset ι) :=
  ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, z.key j = z.key i → z.index j ≤ z.index i → j ∈ S

open Classical in
def choices (S : Finset ι) : Finset (Finset ι) :=
  S.powerset.filter fun J => Set.InjOn z.key (J : Set ι)

@[simp] theorem mem_choices {J S : Finset ι} :
    J ∈ z.choices S ↔ J ⊆ S ∧ Set.InjOn z.key (J : Set ι) := by
  simp [choices]

variable [DecidableEq ι]

theorem choices_inter (S T : Finset ι) :
    z.choices S ∩ z.choices T = z.choices (S ∩ T) := by
  ext J
  rw [mem_inter, mem_choices, mem_choices, mem_choices, subset_inter_iff]
  tauto

theorem Closed.inter {S T : Finset ι} (hs : z.Closed S) (ht : z.Closed T) :
    z.Closed (S ∩ T) := by
  intro i hi j he hj
  exact mem_inter.mpr ⟨hs (mem_inter.mp hi).1 he hj, ht (mem_inter.mp hi).2 he hj⟩

theorem Closed.erase {S : Finset ι} (hs : z.Closed S) {i : ι}
    (hi : ∀ j ∈ S, z.index j ≤ z.index i) : z.Closed (S.erase i) := by
  intro a ha j he hj
  obtain ⟨h1,h2⟩ := mem_erase.mp ha
  refine mem_erase.mpr ⟨fun h => h1 ?_, hs h2 he hj⟩
  subst j
  exact z.unique _ _ he.symm (le_antisymm (hi a h2) hj)

variable [DecidableEq κ]

def away (S : Finset ι) (i : ι) : Finset ι := S.filter fun j => z.key j ≠ z.key i

omit [DecidableEq ι] in
theorem Closed.away {S : Finset ι} (hs : z.Closed S) (i : ι) :
    z.Closed (z.away S i) := by
  intro a ha j he hj
  obtain ⟨h1,h2⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs h1 he hj, he.symm ▸ h2⟩

theorem choices_add {S : Finset ι} {i : ι} (hi : i ∉ S) (g : Finset ι → ℝ) :
    ∑ J ∈ z.choices (insert i S), g J =
      ∑ J ∈ z.choices S, g J + ∑ J ∈ z.choices (z.away S i), g (insert i J) := by
  classical
  have he : S.powerset.filter (fun J => Set.InjOn z.key (insert i J : Finset ι)) =
      z.choices (z.away S i) := by
    ext J
    rw [mem_filter, mem_powerset, mem_choices]
    by_cases hj : J ⊆ S
    · have hn : i ∉ (J : Set ι) := fun h => hi (hj h)
      rw [coe_insert, Set.injOn_insert hn]
      constructor
      · rintro ⟨_,hinj,h⟩
        exact ⟨fun j hJ => mem_filter.mpr ⟨hj hJ, fun e => h ⟨j,hJ,e⟩⟩, hinj⟩
      · rintro ⟨hle,h⟩
        exact ⟨hj,h,fun ⟨j,hj',hk⟩ => (mem_filter.mp (hle hj')).2 hk⟩
    · exact iff_of_false (fun h => hj h.1) (fun h => hj (h.1.trans (filter_subset _ _)))
  rw [choices, sum_filter, sum_powerset_insert hi, ← he, sum_filter, choices, sum_filter]
  refine congrArg (_ + ·) (sum_congr rfl fun J _ => ?_)
  split_ifs <;> rfl

theorem choices_split {S : Finset ι} {i : ι} (hi : i ∈ S) (g : Finset ι → ℝ) :
    ∑ J ∈ z.choices S, g J =
      ∑ J ∈ z.choices (S.erase i), g J + ∑ J ∈ z.choices (z.away S i), g (insert i J) := by
  have he : z.away (S.erase i) i = z.away S i := by
    ext j
    by_cases h : j = i <;> simp [away,h]
  simpa only [he, insert_erase hi] using z.choices_add (notMem_erase i S) g

variable [Fintype ι]

def down (i : ι) := univ.filter fun j => z.key j = z.key i ∧ z.index j ≤ z.index i

def depth (c : ι → ℝ) (i : ι) := ∑ j ∈ z.down i, c j

omit [DecidableEq ι] in
theorem decompose {S : Finset ι} (hs : z.Closed S) {i : ι} (hi : i ∈ S)
    (hm : ∀ j ∈ S, z.index j ≤ z.index i) (c : ι → ℝ) :
    ∑ j ∈ S, c j = z.depth c i + ∑ j ∈ z.away S i, c j := by
  have he : S.filter (fun j => z.key j = z.key i) = z.down i := by
    ext j
    simp only [down, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, hm j h.1⟩, fun h => ⟨hs hi h.1 h.2,h.1⟩⟩
  rw [depth, ← he, away]
  exact (sum_filter_add_sum_filter_not S (fun j => z.key j = z.key i) c).symm

/-- Tensor product of one-dimensional telescoping sums. -/
theorem telescope (f : ℝ → ℝ) (c : ι → ℝ) (S : Finset ι) (hs : z.Closed S) (x : ℝ) :
    ∑ J ∈ z.choices S, diff f c J (x - ∑ i ∈ J, z.depth c i) =
      f (x - ∑ i ∈ S, c i) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hm⟩ := S.exists_max_image z.index h
      have ha : z.away S i ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨i,hi, by simp⟩
      have hJ (J : Finset ι) (hj : J ∈ z.choices (z.away S i)) :
          diff f c (insert i J) (x - ∑ j ∈ insert i J, z.depth c j) =
          diff f c J (x - z.depth c i - ∑ j ∈ J, z.depth c j) -
          diff f c J (x - z.depth c i + c i - ∑ j ∈ J, z.depth c j) := by
        have hn : i ∉ J := fun h => (mem_filter.mp ((z.mem_choices.mp hj).1 h)).2 rfl
        rw [diff_insert f c hn, sum_insert hn, ← sub_sub, sub_add_eq_add_sub]
      rw [z.choices_split hi, ih _ (erase_ssubset hi) (hs.erase z hm), sum_congr rfl hJ,
        sum_sub_distrib, ih _ ha (hs.away z i), ih _ ha (hs.away z i)]
      have he := z.decompose hs hi hm c
      have he' := sum_erase_add S c hi
      rw [show x - ∑ j ∈ S.erase i, c j =
          x - z.depth c i + c i - ∑ j ∈ z.away S i, c j by linarith,
        he, ← sub_sub]
      ring
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [choices, sum_filter]

end Chains
end HypercubeSieve.Cutoff
