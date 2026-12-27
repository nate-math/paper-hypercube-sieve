module

public import Paper.Thin

/-! The golden-ratio bound for finite families of events, with and without counting errors. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

variable {ι Ω : Type*} [Fintype Ω] {μ : Law Ω} {S : Finset ι}
    {b : ι → Ω → ℝ} {p : ι → ℝ} {m k : ℕ} {ε : ℝ}

namespace Trials

def cost (m : ℕ) (ε : ℝ) :=
  loss * Real.exp (-Real.log goldenRatio * (2*m:ℝ)) +
    ε * (2 * Real.exp (5*(2*m+1:ℝ)))

theorem cost_le (m : ℕ) (he : 0 ≤ ε) : ε ≤ cost m ε := by
  have h := loss_pos
  have hb : 1 ≤ Real.exp (5*(2*m+1:ℝ)) := Real.one_le_exp (by positivity)
  exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right he (by linarith))

theorem precise (h : Trials μ S b p (2*m+1) ε) (hm : 0 < m) (he : 0 ≤ ε) :
    |μ.mean (missed S b) - refMass S p| ≤ (1-refMass S p) * cost m ε := by
  by_cases full : ∃ i ∈ S, p i = 1
  · obtain ⟨i,hi,hu⟩ := full
    obtain ⟨hp,hv⟩ := h.one hi hu (by omega)
    rw [hp,sub_zero,sub_zero,one_mul,abs_of_nonneg]
    · exact hv.trans (cost_le _ he)
    · exact le_trans (μ.const 0).symm.le (μ.mono h.nonneg)
  push Not at full
  let A := S.filter fun i => 0 < p i
  have ha : A ⊆ S := filter_subset _ _
  have hp (i) (hi : i ∈ A) : 0 < p i := (mem_filter.mp hi).2
  have hu (i) (hi : i ∈ A) : p i < 1 :=
    lt_of_le_of_ne (h.prob i (ha hi)).2 (full i (ha hi))
  have g := h.restrict ha
  obtain ⟨href,hmean⟩ := h.remove_zero (by omega)
  change refMass A p = _ at href
  change μ.mean (missed A b) = _ at hmean
  rw [← hmean,← href]
  rcases A.eq_empty_or_nonempty with hempty|hne
  · simp [hempty,refMass,show missed ∅ b = fun _ => 1 by ext; simp [missed]]
  let x := ∑ i ∈ A, rate (p i)
  have hx : 0 < x := by
    refine sum_pos (fun i hi => ?_) hne
    exact neg_pos.mpr (Real.log_neg (sub_pos.mpr (hu i hi)) (sub_lt_self _ (hp i hi)))
  obtain ⟨lo,hi,hu'⟩ := poisson_bounds hx hm
  have hmin : 2*min x (m:ℝ) ≤ ((2*m+1:ℕ):ℝ) := by
    push_cast
    linarith [min_le_right x (m:ℝ)]
  refine (g.transfer hp hu he rfl hx (by positivity) (min_le_left _ _) hmin hu').trans_eq ?_
  rw [mass_sum hu,cost,transferCost]
  unfold x
  push_cast
  ring

theorem simple_aux (h : Trials μ S b p k ε) (hk : 1 ≤ k) (he : 0 ≤ ε) :
    refMass S p * (1-μ.mean (missed S b)) ≤ (1+ε) * (1-refMass S p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [refMass,show missed ∅ b = fun _ => 1 by ext; simp [missed]]
  | @insert i S hi ih =>
    have hi' : i ∈ insert i S := mem_insert_self ..
    have g := h.restrict (subset_insert i S)
    have hs := (abs_le.mp (h.single hi' hk)).2
    have hm : μ.mean (missed S b) - μ.mean (b i) ≤ μ.mean (missed (insert i S) b) := by
      rw [← Law.sub]
      refine μ.mono fun x => ?_
      have hf : missed S b x ≤ 1 :=
        prod_le_one₀ (fun _ hj => sub_nonneg.mpr (g.bit hj x).2)
          (fun _ hj => sub_le_self _ (g.bit hj x).1)
      change missed S b x - b i x ≤ ∏ j ∈ insert i S, (1-b j x)
      rw [prod_insert hi]
      change _ ≤ (1-b i x) * missed S b x
      nlinarith [(h.bit hi' x).1]
    have hn : μ.mean (missed S b) ≤ 1 := by
      refine (μ.mono (g := fun _ => (1:ℝ)) fun x => ?_).trans_eq (μ.const 1)
      exact prod_le_one₀ (fun _ hj => sub_nonneg.mpr (g.bit hj x).2)
        (fun _ hj => sub_le_self _ (g.bit hj x).1)
    have hlo : refMass (insert i S) p = (1-p i)*refMass S p := by
      rw [refMass,prod_insert hi]; rfl
    have hr : refMass (insert i S) p ≤ refMass S p := hlo.le.trans
      (mul_le_of_le_one_left g.mass_nn (sub_le_self _ (h.prob i hi').1))
    have f := mul_le_mul_of_nonneg_left (show 1-μ.mean (missed (insert i S) b) ≤
        (1-μ.mean (missed S b)) + (1+ε)*p i by linarith) h.mass_nn
    refine f.trans ?_
    rw [mul_add]
    have h1 := (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hn)).trans (ih g)
    have h2 := mul_le_mul_of_nonneg_right hr
      (mul_nonneg (show 0 ≤ 1+ε by linarith) (h.prob i hi').1)
    have hh := add_le_add h1 h2
    exact hh.trans_eq (by rw [hlo]; ring)

theorem simple (h : Trials μ S b p k ε) (hk : 1 ≤ k) (he : 0 ≤ ε) :
    |μ.mean (missed S b) - refMass S p| ≤ 2 * (1+ε) * (1-refMass S p) := by
  have hn : 0 ≤ μ.mean (missed S b) :=
    le_trans (μ.const 0).symm.le (μ.mono h.nonneg)
  have ht : μ.mean (missed S b) ≤ 1 := by
    refine (μ.mono (g := fun _ => (1:ℝ)) fun x => ?_).trans_eq (μ.const 1)
    exact prod_le_one₀ (fun _ hj => sub_nonneg.mpr (h.bit hj x).2)
      (fun _ hj => sub_le_self _ (h.bit hj x).1)
  rw [abs_le]
  have hp := h.mass_le
  constructor
  · rcases le_total (refMass S p) (1/2) with ha|ha
    · nlinarith
    · nlinarith [h.simple_aux hk he]
  · nlinarith

theorem bounded (h : Trials μ S b p k 0) (hk : 1 ≤ k) :
    |μ.mean (missed S b) - refMass S p| ≤
    4*loss*(1-refMass S p)*Real.exp (-Real.log goldenRatio * (k:ℝ)) := by
  have hl : 1 ≤ loss := by
    have h0 := Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)
    unfold loss
    nlinarith [budget_one]
  have hφ := Real.log_pos Real.one_lt_goldenRatio
  have hp := sub_nonneg.mpr h.mass_le
  have h2 : Real.exp (2*Real.log goldenRatio) ≤ 4 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul, Real.exp_log goldenRatio_pos]
    nlinarith [goldenRatio_pos, goldenRatio_lt_two]
  have hg (m : ℕ) (hm : k ≤ 2*m+2) :
      Real.exp (-Real.log goldenRatio * (2*m:ℝ)) ≤
        4 * Real.exp (-Real.log goldenRatio * (k:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    have hh : (k:ℝ) ≤ 2*m+2 := by exact_mod_cast hm
    nlinarith
  by_cases hu : k ≤ 2
  · have hv := hg 0 (by omega)
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero] at hv
    have ha := h.simple hk le_rfl
    have he : 2 ≤ loss := by
      unfold loss
      nlinarith [budget_one,Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right
      (he.trans (le_mul_of_one_le_right (by linarith : 0 ≤ loss) hv)) hp]
  let m := (k-1)/2
  have hm : 2*m+1 ≤ k := by unfold m; omega
  have h' : Trials μ S b p (2*m+1) 0 :=
    ⟨h.bits,h.prob,fun T hT hc => h.intersect T hT (hc.trans hm)⟩
  refine (h'.precise (by unfold m; omega) le_rfl).trans ?_
  simp only [cost,zero_mul,add_zero]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hg m (by unfold m; omega)) loss_pos.le) hp) (le_of_eq (by ring))

end Trials


end HypercubeSieve.Counts
