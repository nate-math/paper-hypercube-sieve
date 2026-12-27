module

public import Paper.Restriction
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The two costs in the restriction count

The cost of a group B has a factor 2^|B|-1 from Cauchy–Schwarz and
another such factor from the number of nonempty masks. We keep the
coordinate weights arbitrary and sum over the group in closed form.
-/

@[expose] public section

open Finset
open scoped BigOperators symmDiff

namespace HypercubeSieve.Cube

variable {ι : Type*}

/-- Generating function for subsets of a single term. -/
noncomputable def gen (t : ι → ℝ) (S : Finset ι) (c : ℝ) :=
  ∏ i ∈ S, (1 + c * t i)

/-- Cost of the continuations of one term. -/
noncomputable def failure (t : ι → ℝ) (S : Finset ι) :=
  gen t S 4 - 2 * gen t S 2 + gen t S 1

noncomputable def threshold (L : ℝ) := L^4 - 2 * L^2 + L

noncomputable def overhead (L : ℝ) := (L^4 - 1) / (1 - threshold L)

theorem gen_subsets (t : ι → ℝ) (S : Finset ι) (c : ℝ) :
    gen t S c = ∑ B ∈ S.powerset, (∏ i ∈ B, t i) * c^B.card := by
  rw [gen, prod_one_add]
  exact sum_congr rfl fun B _ => by rw [prod_mul_distrib, prod_const, mul_comm]

theorem failure_subsets (t : ι → ℝ) (S : Finset ι) :
    failure t S = ∑ B ∈ S.powerset, (∏ i ∈ B, t i) * ((2:ℝ)^B.card-1)^2 := by
  unfold failure
  rw [gen_subsets, gen_subsets, gen_subsets, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  rw [show (4:ℝ)^B.card = ((2:ℝ)^B.card)^2 by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

theorem gen_le_sq (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (S : Finset ι)
    (c : ℝ) (hc : 0 ≤ c) : gen t S (2*c) ≤ gen t S c ^ 2 := by
  unfold gen
  rw [← prod_pow]
  exact prod_le_prod₀ (fun i _ => by have := ht i; positivity)
    fun i _ => by nlinarith [sq_nonneg (c * t i)]

theorem group_bounds (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) {S : Finset ι} {L : ℝ}
    (hl : (∏ i ∈ S, (1 + t i)) ≤ L) :
    gen t S 4 ≤ L^4 ∧ failure t S ≤ threshold L := by
  have ha : gen t S 4 ≤ gen t S 2 ^ 2 := by
    simpa only [show (2:ℝ) * 2 = 4 by norm_num] using gen_le_sq t ht S 2 (by norm_num)
  have hb : gen t S 2 ≤ gen t S 1 ^ 2 := by
    simpa using gen_le_sq t ht S 1 (by norm_num)
  have hc : gen t S 1 ≤ L := by simpa [gen] using hl
  have h1 : 1 ≤ gen t S 1 := one_le_prod₀ fun i _ => by simpa using ht i
  have h2 : 1 ≤ gen t S 2 := one_le_prod₀ fun i _ =>
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (ht i))
  have hd := hb.trans (pow_le_pow_left₀ (by linarith) hc 2)
  have he : L^4 = (L^2)^2 := by ring
  constructor
  · rw [he]
    exact ha.trans (pow_le_pow_left₀ (by linarith) hd 2)
  · rw [failure, threshold, he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ L^2+gen t S 2-2 by linarith)]

theorem overhead_nonneg {L : ℝ} (h : 1 ≤ L) (hd : threshold L < 1) : 0 ≤ overhead L :=
  div_nonneg (sub_nonneg.mpr (one_le_pow₀ h)) (sub_nonneg.mpr hd.le)

theorem overhead_bound {L : ℝ} (hd : threshold L < 1) :
    L^4 - 1 + threshold L * overhead L = overhead L := by
  have he : (1 - threshold L) * overhead L = L^4 - 1 :=
    mul_div_cancel₀ _ (sub_pos.mpr hd).ne'
  linarith

variable [DecidableEq ι]

/-- Adding the terminal and continuing cases. -/
theorem group_sum (t : ι → ℝ) (S : Finset ι) (R : ℝ) :
    (∑ B ∈ S.powerset.erase ∅, (∏ i ∈ B, t i) *
          (4^B.card + ((2:ℝ)^B.card-1)^2 * R)) =
      gen t S 4 - 1 + failure t S * R := by
  rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset _)), gen_subsets, failure_subsets]
  simp only [mul_add, ← mul_assoc, sum_add_distrib, sum_mul, card_empty, pow_zero,
    sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, prod_empty, one_mul]
  ring

namespace Selection

variable (d : Selection ι) (w : Finset ι → ℝ) (hw : ∀ J, 0 ≤ w J)

theorem fixed_group (hw0 : w ∅ = 1) {B S x : Finset ι} (hb : B ⊆ d.bits x) (hb' : B.Nonempty)
    (hs : Disjoint S (d.bits x)) (n : ℕ) {R : ℝ}
    (ih : ∀ y, (∑ K ∈ S.powerset, w K * d.charge n K y) ≤ R) :
    (∑ K ∈ S.powerset, w K * d.charge (n+1) (B ∪ K) x) ≤
      4^B.card + ((2:ℝ)^B.card-1)^2 * R := by
  have hcoeff : 0 ≤ (2:ℝ)^B.card-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  let masks := B.powerset.erase ∅
  have hcount : (masks.card:ℝ) = (2:ℝ)^B.card-1 := by
    have hem : ∅ ∈ B.powerset := mem_powerset.mpr (empty_subset _)
    rw [show masks = B.powerset.erase ∅ from rfl, card_erase_of_mem hem,
        Nat.cast_sub (card_pos.mpr ⟨_,hem⟩), card_powerset]
    push_cast
    rfl
  calc
    _ = ∑ K ∈ S.powerset, ((if K = ∅ then (4:ℝ)^B.card else 0) +
      ((2:ℝ)^B.card-1) * ∑ A ∈ masks, w K * d.charge n K (x ∆ A)) := by
        refine sum_congr rfl fun K hK => ?_
        have hdk := hs.mono_left (mem_powerset.mp hK)
        have hbk : (B ∪ K) ∩ d.bits x = B := by
          rw [union_inter_distrib_right, inter_eq_left.mpr hb,
            disjoint_iff_inter_eq_empty.mp hdk, union_empty]
        have hks : (B ∪ K) \ d.bits x = K := by
          rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hb,
            sdiff_eq_self_of_disjoint hdk, empty_union]
        rw [charge]
        simp only [hbk, hks, ite_eq_right hb'.ne_empty]
        by_cases hk : K = ∅
        · simp [hk, hw0]
        · rw [ite_eq_right hk, ite_eq_right hk, zero_add, ← mul_sum]
          exact mul_left_comm _ _ _
    _ = 4^B.card + ((2:ℝ)^B.card-1) *
        ∑ A ∈ masks, ∑ K ∈ S.powerset, w K * d.charge n K (x ∆ A) := by
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_powerset.mpr (empty_subset _)),
          ← mul_sum, sum_comm]
    _ ≤ 4^B.card + ((2:ℝ)^B.card-1) * ∑ _A ∈ masks, R :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun A _ => ih (x ∆ A)) hcoeff)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcount]; ring

include hw in
theorem total_charge (hw0 : w ∅ = 1) {R : ℝ} (hr : 0 ≤ R)
    (hmul : ∀ A B, Disjoint A B → w (A ∪ B) ≤ w A * w B)
    (hcost : ∀ x, (∑ B ∈ (d.bits x).powerset.erase ∅, w B *
        (4^B.card + ((2:ℝ)^B.card-1)^2 * R)) ≤ R)
    (n : ℕ) (S x : Finset ι) :
    (∑ J ∈ S.powerset, w J * d.charge n J x) ≤ R := by
  induction n generalizing S x with
  | zero => simpa [charge]
  | succ n ih =>
    let B := d.bits x
    let K := S \ B
    have hd : Disjoint B K := disjoint_sdiff
    have hs : S ⊆ B ∪ K := by
      intro i hi
      by_cases h : i ∈ B
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
    calc
      _ ≤ ∑ J ∈ (B ∪ K).powerset, w J * d.charge (n+1) J x :=
        sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs) fun J _ _ =>
          mul_nonneg (hw J) (d.nonneg _ _ _)
      _ = ∑ A ∈ B.powerset.erase ∅, ∑ T ∈ K.powerset,
          w (A ∪ T) * d.charge (n+1) (A ∪ T) x := by
        rw [split_subsets hd, ← sum_erase_add B.powerset _ (mem_powerset.mpr (empty_subset _))]
        refine (add_eq_left.mpr (sum_eq_zero fun T hT => ?_))
        have hd' := hd.symm.mono_left (mem_powerset.mp hT)
        have h : T ∩ d.bits x = ∅ := disjoint_iff_inter_eq_empty.mp hd'
        simp [charge, h]
      _ ≤ ∑ A ∈ B.powerset.erase ∅,
            w A * (4^A.card + ((2:ℝ)^A.card-1)^2 * R) := by
        refine sum_le_sum fun A hA => ?_
        obtain ⟨ha',ha⟩ := mem_erase.mp hA
        have has := mem_powerset.mp ha
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (d.fixed_group w hw0 has (nonempty_iff_ne_empty.mpr ha') hd.symm n
            (fun y => ih K y)) (hw A))
        rw [mul_sum]
        refine sum_le_sum fun T hT => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hmul A T (hd.mono has (mem_powerset.mp hT)))
          (d.nonneg _ _ _)
      _ ≤ _ := hcost x

end Selection
end HypercubeSieve.Cube
