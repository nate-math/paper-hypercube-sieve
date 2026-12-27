module

public import Paper.BitCost

/-! Exact face multiplier and a moment with exponent twice beta on fair bits. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

open Cube
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem face_part (f : (ι → Bool) → F) (S J u : Finset ι) :
    face (fun v => sign v • part fair f S (bits v)) J u =
    if J ⊆ S then (2:ℝ)^J.card • (sign u • part fair f S (bits u)) else 0 := by
  induction J using Finset.induction_on with
  | empty => simp [face,show u ∆ (∅ : Finset ι) = u from symmDiff_bot _]
  | @insert i J hi ih =>
    have he (A : Finset ι) (hA : A ∈ J.powerset) :
        sign (u ∆ insert i A) • part fair f S (bits (u ∆ insert i A)) =
        if i ∈ S then sign (u ∆ A) • part fair f S (bits (u ∆ A))
        else -(sign (u ∆ A) • part fair f S (bits (u ∆ A))) := by
      have ha : i ∉ A := fun h => hi (mem_powerset.mp hA h)
      rw [show insert i A = A ∆ {i} by
        rw [symmDiff_eq_union (disjoint_singleton_right.mpr ha),union_singleton],
        ← symmDiff_assoc, signed_toggle]
    unfold face at *
    rw [sum_powerset_insert hi,sum_congr rfl he,card_insert_of_notMem hi]
    simp only [insert_subset_iff]
    by_cases h : i ∈ S
    · simp only [h,↓reduceIte,true_and,ih]
      split <;> simp [pow_succ',mul_smul,two_smul]
    · simp [h,sum_neg_distrib]

theorem bit_faces (f : (ι → Bool) → F) (J : Finset ι) :
    (𝔼 u, ‖face (fun v => sign v • f (bits v)) J u‖^2) =
      ∑ S, (if J ⊆ S then (4:ℝ)^J.card else 0) * energy fair f S := by
  let g (S : Finset ι) (x : ι → Bool) := if J ⊆ S then part fair f S x else 0
  have hp (S : Finset ι) : Pure fair S (g S) := by
    by_cases h : J ⊆ S
    · simpa [g,h] using pure_part fair f S
    · simp only [g,ite_eq_right h]
      exact Pure.zero
  have he (u : Finset ι) : face (fun v => sign v • f (bits v)) J u =
      (2:ℝ)^J.card • sign u • (∑ S, g S (bits u)) := by
    have hs : face (fun v => sign v • f (bits v)) J u =
        ∑ S, face (fun v => sign v • part fair f S (bits v)) J u := by
      unfold face
      rw [sum_comm (s := univ)]
      simp only [← smul_sum, full]
    rw [hs, smul_sum, smul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [face_part]
    unfold g
    split <;> simp
  have he' (u : Finset ι) : ‖face (fun v => sign v • f (bits v)) J u‖^2 =
      (4:ℝ)^J.card * ‖∑ S, g S (bits u)‖^2 := by
    rw [he, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs, sign_abs, one_mul, mul_pow, ← pow_mul,
      mul_comm J.card 2, pow_mul]
    norm_num
  simp_rw [he']
  rw [← mul_expect, ← uniform (fun x => ‖∑ S, g S x‖^2), parseval fair g hp, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : J ⊆ S <;> simp [g,h,energy]

namespace Family

theorem bit_moment (s : Family (fun _ : ι => Bool)) {w : ℕ} {β : ℝ}
    (hw : 1 ≤ w) (hs : s.width w) (hb : Good β)
    (v : ℕ → F) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ 1) (hz : v s.m = 0) :
    ∑ S, Real.exp (2*β/w * S.card) * energy fair (v ∘ s.rank) S ≤
      K β * s.prob fair := by
  let x := Real.exp (β/w)
  let t := (x^2-1)/2
  have hx : 1 ≤ x := Real.one_le_exp (div_nonneg hb.1.le (by positivity))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (one_le_pow₀ hx)) (by norm_num)
  let test := fun j u => s.test j (bits u)
  have reads (j) (hj : j < s.m) (u A : Finset ι) (ha : Disjoint A (s.vars j))
      (h : test j u) : test j (u ∆ A) := by
    apply (s.local_test j hj (bits u) _ ?_).mp h
    intro i hi
    have hn : i ∉ A := fun hh => disjoint_left.mp ha hh hi
    simp [bits,mem_symmDiff,hn]
  let d := Cube.select s.m test s.vars reads
  have hcost (u) : ∑ B ∈ (d.bits u).powerset.erase ∅, (∏ _i ∈ B, t) *
      (4^B.card + ((2:ℝ)^B.card-1)^2 * overhead (Real.exp β)) ≤ overhead (Real.exp β) := by
    have hw' : (d.bits u).card ≤ w := by
      change (if d.rank u < s.m then s.vars (d.rank u) else ∅).card ≤ w
      split
      · exact hs _ (by assumption)
      · simp
    rw [group_sum (fun _ => t)]
    apply bit_group _ hx hb
    rw [show x = _ from rfl, ← Real.exp_nat_mul,Real.exp_le_exp,mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw')
      (div_nonneg hb.1.le (by positivity))).trans_eq (div_mul_cancel₀ _ (by positivity))
  have h := d.moment v hv hz (fun J => ∏ _i ∈ J, t)
    (fun _ => prod_nonneg fun _ _ => ht) (by simp)
    (fun _ _ hd => (prod_union hd).le) (overhead_nonneg (Real.one_le_exp hb.1.le) hb.2) hcost
  let f := v ∘ s.rank
  change (∑ J : Finset ι, (∏ _i ∈ J, t) / 2^J.card *
    (𝔼 u, ‖face (fun a => sign a • f (bits a)) J u‖^2)) ≤
      K β * (𝔼 u, s.hit (bits u)) at h
  rw [← uniform] at h
  simp_rw [bit_faces,mul_sum] at h
  rw [sum_comm] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun S _ => ?_
  simp_rw [← mul_assoc, ← sum_mul]
  have he : univ.filter (fun J => J ⊆ S) = S.powerset := by ext; simp
  congr 1
  simp only [prod_const, mul_ite, mul_zero, ← sum_filter, he,
    ← div_pow, ← mul_pow]
  have he' : t/2*4 = x^2-1 := by unfold t; ring
  rw [he', show Real.exp (2*β/w * S.card) = ∏ _i ∈ S, (1+(x^2-1)) by
      rw [prod_const, show 1+(x^2-1) = x^2 by ring]
      unfold x
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      push_cast
      congr 1
      ring, prod_one_add]
  simp [prod_const]

end Family
end HypercubeSieve.Product
