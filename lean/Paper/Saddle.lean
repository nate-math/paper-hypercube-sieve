module

public import Paper.PoissonIntegral

/-! An interval of length √r contributes at least a constant times the maximum density. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open MeasureTheory Real

structure Saddle (r l : ℕ) where
  hr : 0 < r
  x : ℝ
  hx : 0 ≤ x
  square : x^2 = (l:ℝ) * (r+x:ℝ)

namespace Saddle
variable {r l i j : ℕ} (a : Saddle r l)

def y : ℝ := r + a.x
theorem ypos : 0 < a.y := add_pos_of_pos_of_nonneg (by exact_mod_cast a.hr) a.hx
theorem ry : (r:ℝ) ≤ a.y := le_add_of_nonneg_right a.hx
theorem xsq : a.x^2 = l * a.y := a.square
theorem xy : a.x ≤ a.y := le_add_of_nonneg_left (by positivity)

theorem first_factor {h : ℝ} (hh : 0 ≤ h) :
    a.x^l * Real.exp ((h*a.x-h^2)/a.y) ≤ (a.x+h)^l := by
  rcases a.hx.eq_or_lt with hx|hx
  · have hl : (l:ℝ) = 0 := by
      have hs := a.xsq
      rw [← hx,zero_pow (by norm_num)] at hs
      exact (mul_eq_zero.mp hs.symm).resolve_right a.ypos.ne'
    have h0 : l = 0 := by exact_mod_cast hl
    subst l
    rw [pow_zero,pow_zero,one_mul,← hx,mul_zero]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) a.ypos.le)
  refine le_of_eq_of_le ?_ (raise_power hx hh l)
  congr 2
  have := a.ypos
  field_simp
  linear_combination (h*a.x-h^2)*a.xsq

theorem last_factor {h : ℝ} (hh : 0 ≤ h) (hj : j ≤ r) :
    a.y^j * Real.exp ((h*j-h^2)/a.y) ≤ (a.y+h)^j := by
  refine le_trans ?_ (raise_power a.ypos hh j)
  have hy := a.ypos
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h' := (show (j:ℝ) ≤ r by exact_mod_cast hj).trans a.ry
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg h)]

theorem lower_density (hj : j+i=r) (hi : (i:ℝ) ≤ √r) {t : ℝ}
    (ht : t ∈ Set.Ioc a.x (a.x+√r)) :
    Real.exp (-a.x-3) * a.x^l * a.y^j ≤ density r l j t := by
  obtain ⟨h,hh,rfl⟩ : ∃ h, 0 ≤ h ∧ t = a.x + h :=
    ⟨t-a.x, sub_nonneg.mpr ht.1.le, (add_sub_cancel ..).symm⟩
  have hu : h ≤ √r := le_of_add_le_add_left ht.2
  have hsq : h^2 ≤ (r:ℝ) := (Real.le_sqrt hh (by positivity)).mp hu
  have hmul : h*i ≤ (r:ℝ) := by
    refine (mul_le_mul hu hi (by positivity) (by positivity)).trans_eq ?_
    rw [Real.mul_self_sqrt (by positivity)]
  have hex : -a.x-3 ≤ -(a.x+h) + (h*a.x-h^2)/a.y + (h*j-h^2)/a.y := by
    rw [add_assoc,← add_div]
    rw [← sub_le_iff_le_add',le_div_iff₀ a.ypos]
    have hj' : (j:ℝ) + i = r := by exact_mod_cast hj
    unfold y
    nlinarith [congrArg (h*·) hj', a.hx]
  have hx := a.hx
  have hy := a.ypos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (a.first_factor hh) (a.last_factor hh (show j ≤ r by omega))
      (by positivity) (by positivity)) (Real.exp_pos (-(a.x+h))).le) |>.trans_eq ?_
  · calc
      _ ≤ Real.exp (-(a.x+h) + (h*a.x-h^2)/a.y + (h*j-h^2)/a.y) * (a.x^l * a.y^j) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex) (by positivity)
      _ = _ := by rw [Real.exp_add,Real.exp_add]; ring
  · unfold density y
    rw [mul_assoc,add_assoc]

theorem lower_value (hj : j+i=r) (hi : (i:ℝ) ≤ √r) :
    √r * (Real.exp (-a.x-3) * a.x^l * a.y^j) ≤ l.factorial * value r l j := by
  obtain ⟨hint, he⟩ := value_integral r l j
  have hs : Set.Ioc a.x (a.x+√r) ⊆ Set.Ioi 0 :=
    fun t ht => a.hx.trans_lt ht.1
  rw [← he]
  refine le_trans ?_ (setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hs))
  · have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-a.x-3) * a.x^l * a.y^j)
        (Set.Ioc a.x (a.x+√r)) volume := integrableOn_const (by simp)
    have hb := setIntegral_mono_on hconst (hint.mono_set hs) measurableSet_Ioc
      (fun t ht => a.lower_density hj hi ht)
    simpa only [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,
      max_eq_left (Real.sqrt_nonneg _),smul_eq_mul] using hb
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have : 0 < t := ht
    change (0:ℝ) ≤ density r l j t
    unfold density
    positivity

end Saddle


end HypercubeSieve.Counts
