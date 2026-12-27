module

public import Paper.Rare

/-! Transfer the tilted bound to a finite law. The remainder records only the supplied errors. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real
variable {ι Ω : Type*} [Fintype Ω] {μ : Law Ω} {S : Finset ι}
    {b : ι → Ω → ℝ} {p : ι → ℝ} {m : ℕ} {ε u t : ℝ}

namespace Trials

theorem tilted (h : Trials μ S b p (2*m+1) ε) (he : 0 ≤ ε)
    (hf : 0 < refMass S p) (hm : -Real.log (refMass S p) ≤ m) (hu : 1 ≤ u) :
    |μ.mean (missed S b) - refMass S p| ≤
      refMass S p * (loss * Real.exp ((u-u⁻¹)*(-Real.log (refMass S p)+1) - 2*m*Real.log u))
      + ε * (2 * Real.exp (5*(2*m+1:ℝ))) := by
  have hb := loss_pos
  rcases h.mass_le.eq_or_lt with heq|hlt
  · have ha := h.simple (by omega) he
    rw [heq,sub_self,mul_zero] at ha
    rw [← heq] at ha
    exact ha.trans (by positivity)
  have hu0 (i) (hi : i ∈ S) : p i < 1 := by
    refine lt_of_le_of_ne (h.prob i hi).2 fun heq => ?_
    exact hf.ne' (h.one hi heq (by omega)).1
  let A := S.filter (fun i => 0 < p i)
  have ha : A ⊆ S := filter_subset _ _
  have hp (i) (hi : i ∈ A) : 0 < p i := (mem_filter.mp hi).2
  have hu' (i) (hi : i ∈ A) : p i < 1 := hu0 i (ha hi)
  have g := h.restrict ha
  obtain ⟨href,hmean⟩ := h.remove_zero (by omega)
  change refMass A p = _ at href
  change μ.mean (missed A b) = _ at hmean
  let x := -Real.log (refMass S p)
  have hx : 0 < x := neg_pos.mpr (Real.log_neg hf hlt)
  have hsum : ∑ i ∈ A, rate (p i) = x := by
    unfold x
    rw [← href,mass_sum hu',Real.log_exp,neg_neg]
  obtain ⟨lo,hi,hbounds⟩ := tilt_bounds hx hm hu
  have hd : 2*x ≤ ((2*m+1:ℕ):ℝ) := by push_cast; unfold x; linarith
  rw [← hmean,← href]
  refine (g.transfer hp hu' he hsum hx hx.le le_rfl hd hbounds).trans ?_
  rw [href,transferCost,show Real.exp (-x) = refMass S p by
    rw [show -x = Real.log (refMass S p) by unfold x; ring, Real.exp_log hf]]
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (by linarith)) he)

theorem relative (h : Trials μ S b p (2*m+1) ε) (he : 0 ≤ ε)
    (hf : 0 < refMass S p) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : -Real.log (refMass S p)+1 ≤ m*(1-t^2)) :
    |μ.mean (missed S b) - refMass S p| ≤
      refMass S p * (loss * Real.exp (-(m*t^3/2))) +
      ε * (2 * Real.exp (5*(2*m+1:ℝ))) := by
  have hx := neg_nonneg.mpr (Real.log_nonpos hf.le h.mass_le)
  have hxm : -Real.log (refMass S p) ≤ m := by
    linarith [show 0 ≤ (m:ℝ)*t^2 by positivity]
  refine (h.tilted he hf hxm (show 1 ≤ 1+t by linarith)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (cubic_tilt ht ht' hx hm)) loss_pos.le) hf.le) le_rfl

end Trials

end HypercubeSieve.Counts
