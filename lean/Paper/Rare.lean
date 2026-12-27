module

public import Paper.BlockScale

/-! Relative error at no successes. A variable exponential tilt reaches the cube-root transition. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real
variable {m : ℕ} {x u t : ℝ}

theorem tilt_bounds (hx : 0 < x) (hm : x ≤ m) (hu : 1 ≤ u) :
    ∃ lo hi, ZeroBounds (2*m+1) x x (Real.exp (-x) *
      (loss * Real.exp ((u-u⁻¹)*(x+1) - 2*m*Real.log u))) lo hi := by
  let r := ⌈x⌉₊
  let l := 2*(m-r)
  have hr : 0 < r := Nat.ceil_pos.mpr hx
  have hrx : (r:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one hx.le).le
  have hxr : x ≤ r := Nat.le_ceil _
  have hl : Even l := even_two_mul _
  have hu' : r ≤ m := Nat.ceil_le.mpr hm
  have he : (l:ℝ)+2*r = 2*m := by exact_mod_cast (by unfold l; omega : l+2*r = 2*m)
  refine ⟨minor r l,major r l,minor_small hr hl (by unfold l; omega),
    major_small hr hl (by unfold l; omega),fun n => (bracket r hl n).1,
    fun n => (bracket r hl n).2, Or.inl rfl, ?_⟩
  refine (gap_at hl hr hx.le hxr hrx).trans ?_
  have hg : 0 ≤ gap r l := div_nonneg (fac_nn (by positivity) _) (kernel_pos _ _).le
  have hb := budget_pos
  have hgap := tilted_gap hr l hu
  rw [he] at hgap
  have h1 := inv_le_one_of_one_le₀ hu
  have hu2 := mul_le_mul_of_nonneg_left hrx (show 0 ≤ u-u⁻¹ by linarith)
  have he' := Real.exp_le_exp.mpr (show (u-u⁻¹-1)*r-2*m*Real.log u ≤
    -x + ((u-u⁻¹)*(x+1)-2*m*Real.log u) by linarith)
  rw [Real.exp_add] at he'
  have hv := hgap.trans (mul_le_mul_of_nonneg_left he' hb.le)
  refine (mul_le_mul (mul_le_of_le_one_right (Real.exp_pos 1).le (min_le_left 1 x))
    hv hg (Real.exp_pos 1).le).trans ?_
  unfold loss
  linarith [show 0 ≤ Real.exp 1 * budget * Real.exp (-x) *
    Real.exp ((u-u⁻¹)*(x+1)-2*m*Real.log u) by positivity]

theorem cubic_tilt (ht : 0 ≤ t) (ht' : t ≤ 1) (hx0 : 0 ≤ x) (hx : x+1 ≤ m*(1-t^2)) :
    (1+t-(1+t)⁻¹)*(x+1) - 2*m*Real.log (1+t) ≤ -(m*t^3/2) := by
  have hp : 0 < 1+t := by linarith
  have h1 : 1 ≤ 1+t := by linarith
  have hl := Real.log_nonneg h1
  have hu := tangent hl (le_refl 0)
  rw [Real.exp_neg (Real.log _),Real.exp_log hp,neg_zero,exp_zero] at hu
  have hi : (1+t)+(1+t)⁻¹ ≤ 2+t^2 := by
    field_simp
    nlinarith [show 0 ≤ t^3 by positivity]
  have he : (1+t)-(1+t)⁻¹ ≤ Real.log (1+t)*(2+t^2) := by
    nlinarith
  have hg : t/2 ≤ Real.log (1+t) := by
    have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at ha
    have hi' : t/2 ≤ 1-(1+t)⁻¹ := by field_simp; nlinarith
    linarith
  have h2 := mul_le_mul he hx (by linarith : 0 ≤ x+1) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (m:ℝ)*t^2)
  linarith [show 0 ≤ (m:ℝ)*t^4*Real.log (1+t) by positivity]

end HypercubeSieve.Counts
