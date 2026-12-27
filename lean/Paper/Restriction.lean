module

public import Paper.Cube

/-!
# The restriction encoding as a recursion

The first term attained anywhere on a face is fixed by setting its
still free bits to an accepting assignment. We charge that subface for
the failed answers. In the reverse direction a corner determines the
first term, so the recursion need only store the subset of its bits
and the nonempty mask of changes.
-/

@[expose] public section

open Finset
open scoped BigOperators symmDiff

namespace HypercubeSieve.Cube

variable {ι E : Type*} [DecidableEq ι]

/-- Data read from an ordered decision list. The default index is m.
Changing bits outside a successful term can only bring an earlier hit. -/
structure Selection (ι : Type*) [DecidableEq ι] where
  m : ℕ
  rank : Finset ι → ℕ
  read : ℕ → Finset ι
  le : ∀ x, rank x ≤ m
  default : read m = ∅
  stable : ∀ x A, Disjoint A (read (rank x)) → rank (x ∆ A) ≤ rank x

namespace Selection

variable (d : Selection ι)

def bits (x : Finset ι) := d.read (d.rank x)

def hit (x : Finset ι) : ℝ := if d.rank x < d.m then 1 else 0

/-- Cost attached to a complete string x and free set J. The fuel is
an upper bound on the number of groups still to be read. -/
noncomputable def charge : ℕ → Finset ι → Finset ι → ℝ
  | 0, _, _ => 0
  | n+1, J, x =>
    let B := J ∩ d.bits x
    let K := J \ d.bits x
    if B = ∅ then 0
    else if K = ∅ then 4^B.card
    else ((2:ℝ)^B.card-1) * ∑ A ∈ B.powerset.erase ∅, charge n K (x ∆ A)

theorem nonneg (n : ℕ) (J x : Finset ι) : 0 ≤ d.charge n J x := by
  induction n generalizing J x with
  | zero => simp [charge]
  | succ n ih =>
    simp only [charge]
    split_ifs
    · exact le_rfl
    · positivity
    · exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
        (sum_nonneg fun _ _ => ih _ _)

@[simp] theorem charge_empty (n : ℕ) (x : Finset ι) : d.charge n ∅ x = 0 := by
  cases n <;> simp [charge]

theorem charge_miss (n : ℕ) (J x : Finset ι) (hx : d.rank x = d.m) :
    d.charge n J x = 0 := by
  cases n <;> simp [charge, bits, hx, d.default]

/-- Expand a single nonterminal group at a corner with prescribed bits. -/
theorem charge_step {J B K x : Finset ι} (n : ℕ) (hb : B = J ∩ d.bits x)
    (hk : K = J \ d.bits x) (hb' : B.Nonempty) (hk' : K.Nonempty) :
    d.charge (n+1) J x = ((2:ℝ)^B.card-1) *
      ∑ A ∈ B.powerset.erase ∅, d.charge n K (x ∆ A) := by
  rw [charge]
  simp only [← hb, ← hk, ite_eq_right hb'.ne_empty, ite_eq_right hk'.ne_empty]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Include global parity to make the chosen base of a face immaterial. -/
noncomputable def signed (v : ℕ → E) (x : Finset ι) : E :=
  sign x • v (d.rank x)

theorem signed_norm (v : ℕ → E) (x : Finset ι) : ‖d.signed v x‖ = ‖v (d.rank x)‖ := by
  rw [signed, norm_smul, Real.norm_eq_abs, sign_abs, one_mul]

private theorem charged_at_min (v : ℕ → E) (hv : ∀ j ≤ d.m, ‖v j‖ ≤ 1)
    (n : ℕ) (J x : Finset ι) (hj : J.Nonempty) (hn : J.card ≤ n+1)
    (hmin : ∀ A ⊆ J, d.rank x ≤ d.rank (x ∆ A))
    (ih : ∀ K y, K.Nonempty → K.card ≤ n →
      ‖face (d.signed v) K y‖^2 ≤ face (d.charge n K) K y) :
    ‖face (d.signed v) J x‖^2 ≤ face (d.charge (n+1) J) J x := by
  let B := J ∩ d.bits x
  let K := J \ d.bits x
  have he : B ∪ K = J := (union_comm _ _).trans (sdiff_union_inter _ _)
  have hd : Disjoint B K := disjoint_sdiff.mono_left inter_subset_right
  have same (T : Finset ι) (ht : T ⊆ K) : d.rank (x ∆ T) = d.rank x :=
    le_antisymm (d.stable x T (disjoint_sdiff.symm.mono_left ht))
      (hmin T (ht.trans sdiff_subset))
  have hz (hk : K.Nonempty) : face (d.signed v) K x = 0 :=
    face_constant (fun y => v (d.rank y)) hk fun T ht => congrArg v (same T ht)
  have pos : ∀ A ∈ J.powerset, 0 ≤ d.charge (n+1) J (x ∆ A) :=
    fun _ _ => d.nonneg _ _ _
  by_cases hb : B = ∅
  · have hkj : K = J := by simpa [hb] using he
    have hzero := hz (hkj.symm ▸ hj)
    rw [hkj] at hzero
    rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg pos
  have hb' := nonempty_iff_ne_empty.mpr hb
  by_cases hk : K = ∅
  · have hbj : B = J := by simpa [hk] using he
    have hx : d.charge (n+1) J (x ∆ ∅) = (4:ℝ)^J.card := by
      rw [show x ∆ (∅ : Finset ι) = x from symmDiff_bot _, charge]
      change (if B = ∅ then 0 else if K = ∅ then _ else _) = _
      rw [ite_eq_right hb, ite_eq_left hk, show J ∩ d.bits x = J from hbj]
    refine (face_sq (d.signed v) (fun y => (d.signed_norm v y).trans_le
      (hv _ (d.le y))) J x).trans ?_
    rw [← hx]
    exact single_le_sum pos (mem_powerset.mpr (empty_subset _))
  have hk' := nonempty_iff_ne_empty.mpr hk
  have hkn : K.card ≤ n := by
    have hlt := card_lt_card (sdiff_ssubset (show B ⊆ J from inter_subset_left) hb')
    rw [show J \ B = K from sdiff_inter_self_left _ _] at hlt
    omega
  have hsub : K.powerset ⊆ J.powerset := powerset_mono.mpr sdiff_subset
  have hcoeff : 0 ≤ (2:ℝ)^B.card-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ((2:ℝ)^B.card-1) * ∑ A ∈ B.powerset.erase ∅, ‖face (d.signed v) K (x ∆ A)‖^2 :=
      he ▸ continue_group (d.signed v) hd (hz hk')
    _ ≤ ((2:ℝ)^B.card-1) * ∑ A ∈ B.powerset.erase ∅, face (d.charge n K) K (x ∆ A) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun A _ => ih K (x ∆ A) hk' hkn) hcoeff
    _ = ∑ T ∈ K.powerset, d.charge (n+1) J (x ∆ T) := by
      unfold face
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun T ht => ?_
      have hs : d.bits (x ∆ T) = d.bits x := congrArg d.read (same T (mem_powerset.mp ht))
      rw [d.charge_step n (show B = J ∩ d.bits (x ∆ T) by rw [hs])
        (show K = J \ d.bits (x ∆ T) by rw [hs]) hb' hk']
      exact congrArg (_ * ·) (sum_congr rfl fun A _ => by rw [symmDiff_right_comm])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun A hA _ => pos A hA)

/-- The encoding inequality. It needs neither a bound on the list length
nor a bound on the number of coordinates. -/
theorem restriction (v : ℕ → E) (hv : ∀ j ≤ d.m, ‖v j‖ ≤ 1)
    (n : ℕ) (J x : Finset ι) (hj : J.Nonempty) (hn : J.card ≤ n) :
    ‖face (d.signed v) J x‖^2 ≤ face (d.charge n J) J x := by
  induction n generalizing J x with
  | zero => exact False.elim ((not_lt.mpr hn) (card_pos.mpr hj))
  | succ n ih =>
    obtain ⟨T, ht, hmin⟩ := exists_min_image J.powerset (fun T => d.rank (x ∆ T))
      ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    have ht' := mem_powerset.mp ht
    have hlow (A : Finset ι) (ha : A ⊆ J) : d.rank (x ∆ T) ≤ d.rank (x ∆ T ∆ A) := by
      rw [symmDiff_assoc]
      exact hmin _ (mem_powerset.mpr (symmDiff_subset_union.trans (union_subset ht' ha)))
    rw [← face_flip _ ht' x, ← face_flip (d.charge _ _) ht' x]
    exact d.charged_at_min v hv n J (x ∆ T) hj hn hlow ih

end Selection
end HypercubeSieve.Cube
