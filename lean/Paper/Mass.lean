module

public import Paper.Smooth

/-!
# The factorial weights

Sum over all ordered lists of distinct levels. After selecting the first
entry we can allow it back into the list for an upper bound.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve.Cutoff

variable {ι : Type*}

def mass (c : ι → ℝ) (t : ℝ) (J : Finset ι) :=
  t^J.card * J.card.factorial * ∏ i ∈ J, c i

theorem mass_pos {c : ι → ℝ} (hc : ∀ i, 0 < c i) {t : ℝ} (ht : 0 < t) (J : Finset ι) :
    0 < mass c t J := by
  have h := prod_pos (s := J) fun i _ => hc i
  have ha : 0 < J.card.factorial := Nat.factorial_pos _
  unfold mass
  positivity

theorem mass_mul (c : ι → ℝ) (t u : ℝ) (J : Finset ι) :
    mass c t J * mass c u J =
      (t*u)^J.card * ((J.card.factorial:ℝ) * ∏ i ∈ J, c i)^2 := by
  rw [mass, mass, mul_pow t u]
  ring

variable [DecidableEq ι]

theorem mass_split (c : ι → ℝ) (t : ℝ) (J : Finset ι) :
    mass c t J = (if J = ∅ then 1 else 0) + ∑ i ∈ J, (t*c i) * mass c t (J.erase i) := by
  by_cases hj : J = ∅
  · simp [hj, mass]
  rw [ite_eq_right hj, zero_add]
  let u := t^J.card * ((J.card-1).factorial:ℝ) * ∏ i ∈ J, c i
  have h (i : ι) (hi : i ∈ J) : (t*c i) * mass c t (J.erase i) = u := by
    unfold mass u
    have hcard : J.card = J.card - 1 + 1 := (Nat.sub_add_cancel (card_pos.mpr ⟨_,hi⟩)).symm
    rw [card_erase_of_mem hi, ← prod_erase_mul _ _ hi, show t^J.card = t^(J.card-1)*t
      from (congrArg (t^·) hcard).trans (pow_succ _ _)]
    ring
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mass]
  have hfac : J.card.factorial = J.card * (J.card-1).factorial := by
    have h := Nat.factorial_succ (J.card-1)
    rwa [Nat.sub_add_cancel (card_pos.mpr (nonempty_iff_ne_empty.mpr hj))] at h
  rw [hfac, Nat.cast_mul]
  unfold u
  ring

theorem mass_first (c : ι → ℝ) (t : ℝ) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    ∑ J ∈ S.powerset, (if i ∈ J then mass c t (J.erase i) else 0) =
      ∑ J ∈ (S.erase i).powerset, mass c t J := by
  rw [← sum_filter]
  refine sum_bij' (fun J _ => J.erase i) (fun K _ => insert i K) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro J h
    exact mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp (mem_filter.mp h).1))
  · intro K h
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi
      ((mem_powerset.mp h).trans (erase_subset _ _))), mem_insert_self _ _⟩
  · exact fun J h => insert_erase (mem_filter.mp h).2
  · exact fun K h => erase_insert (fun hk => notMem_erase i S (mem_powerset.mp h hk))

theorem sum_mass (c : ι → ℝ) (t : ℝ) (S : Finset ι) :
    ∑ J ∈ S.powerset, mass c t J =
      1 + ∑ i ∈ S, (t*c i) * ∑ J ∈ (S.erase i).powerset, mass c t J := by
  have h (J : Finset ι) (hj : J ∈ S.powerset) :
      mass c t J = (if J = ∅ then 1 else 0) +
        ∑ i ∈ S, (t*c i) * (if i ∈ J then mass c t (J.erase i) else 0) := by
    rw [mass_split c t J]
    simp only [mul_ite, mul_zero, sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp hj)]
  rw [sum_congr rfl h, sum_add_distrib, sum_comm (s := S.powerset) (t := S)]
  congr 1
  · simp
  · refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, mass_first _ _ _ _ hi]

omit [DecidableEq ι] in
theorem sum_mass_le {c : ι → ℝ} (hc : ∀ i, 0 < c i) {t : ℝ} (ht : 0 < t)
    (S : Finset ι) (h : t * (∑ i ∈ S, c i) ≤ 1/2) :
    ∑ J ∈ S.powerset, mass c t J ≤ 2 := by
  classical
  let R := ∑ J ∈ S.powerset, mass c t J
  have hr : 0 ≤ R := (sum_nonneg fun J _ => (mass_pos hc ht J).le)
  have he : R ≤ 1 + (1/2)*R := by
    calc
      R = _ := sum_mass c t S
      _ ≤ 1 + ∑ i ∈ S, (t*c i) * R := by
        refine add_le_add_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
          (mul_pos ht (hc i)).le) _
        exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset i S))
          fun J _ _ => (mass_pos hc ht J).le
      _ ≤ 1 + (1/2)*R := by
        rw [← sum_mul, ← mul_sum]
        gcongr
  change R ≤ 2
  linarith

end HypercubeSieve.Cutoff
