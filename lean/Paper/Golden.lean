module

public import Paper.KernelBound
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Optimization at an arbitrary tilt, including the golden ratio. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

theorem tangent {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.exp s - Real.exp (-s) + (t-s) * (Real.exp s + Real.exp (-s)) ≤
    Real.exp t - Real.exp (-t) := by
  let f (x : ℝ) := Real.exp x - Real.exp (-x)
  let g (x : ℝ) := Real.exp x + Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have h := (Real.hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp
    simpa [g,f] using! h
  have hm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
    unfold g
    rw [Real.exp_neg,Real.exp_neg]
    have h := Real.exp_le_exp.mpr hab
    have h' := Real.one_le_exp ha
    have he : 1 ≤ Real.exp a * Real.exp b := one_le_mul_of_one_le_of_one_le h' (h'.trans h)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he)]
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  change f s + (t-s) * g s ≤ f t
  rcases lt_trichotomy s t with h|h|h
  · obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn fun x _ => hd x
    have hu := (hm hs hc'.1.le).trans_eq he
    rw [le_div_iff₀ (by linarith : 0 < t-s)] at hu
    linarith
  · simp [h]
  · obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn fun x _ => hd x
    have hu := hm (ht.trans hc'.1.le) hc'.2.le
    rw [he,div_le_iff₀ (by linarith : 0 < s-t)] at hu
    linarith

namespace Saddle
variable {r l : ℕ} (a : Saddle r l)

def make (hr : 0 < r) (l : ℕ) : Saddle r l where
  hr := hr
  x := (l + √((l:ℝ)^2+4*l*r))/2
  hx := by positivity
  square := by
    linear_combination (1/4:ℝ) * Real.sq_sqrt
      (show 0 ≤ (l:ℝ)^2+4*l*r by positivity)

theorem plus_minus :
    r * Real.exp (Real.log a.ratio) = r + a.x ∧
    r * Real.exp (-Real.log a.ratio) = (l:ℝ) + r - a.x := by
  have hr := a.hr
  have hy := a.ypos
  have hz : 0 < a.ratio := lt_of_lt_of_le (by norm_num) a.ratio_one
  rw [Real.exp_neg,Real.exp_log hz,ratio,mul_div_cancel₀ _ (by positivity)]
  refine ⟨rfl,?_⟩
  field_simp
  unfold y
  linear_combination a.square

end Saddle

theorem tilted_gap {r : ℕ} (hr : 0 < r) (l : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    gap r l ≤ budget * Real.exp ((u - u⁻¹ - 1) * r - (l+2*r:ℝ) * Real.log u) := by
  let a := Saddle.make hr l
  have h := tangent (Real.log_nonneg a.ratio_one) (Real.log_nonneg hu)
  rw [Real.exp_neg (Real.log u),Real.exp_log (show 0 < u by linarith)] at h
  obtain ⟨hp,hn⟩ := a.plus_minus
  refine a.estimate.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) budget_pos.le)
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)
  linear_combination h' - (1 + (Real.log u - Real.log a.ratio))*hp -
    (-1 + (Real.log u - Real.log a.ratio))*hn

theorem golden_gap {r : ℕ} (hr : 0 < r) (l : ℕ) :
    gap r l ≤ budget * Real.exp (-Real.log goldenRatio * (l+2*r:ℝ)) := by
  have e : goldenRatio - goldenRatio⁻¹ - 1 = 0 := by
    rw [inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]
  have h := tilted_gap hr l one_lt_goldenRatio.le
  rw [e,zero_mul,zero_sub] at h
  refine h.trans_eq ?_
  congr 2
  ring


end HypercubeSieve.Counts
