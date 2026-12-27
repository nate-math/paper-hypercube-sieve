module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Mixed differences of a running average

One running average absorbs one finite difference. We use the primitive
to bound the two endpoint integrals, so no differentiability is needed.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory intervalIntegral
open scoped BigOperators

namespace HypercubeSieve.Cutoff

variable {ι : Type*} {f : ℝ → ℝ} {b C : ℝ}

/-- Product of the operators I minus translation by c i. -/
def diff (f : ℝ → ℝ) (c : ι → ℝ) (J : Finset ι) (x : ℝ) : ℝ :=
  ∑ A ∈ J.powerset, (-1:ℝ)^A.card * f (x + ∑ i ∈ A, c i)

@[simp] theorem diff_empty (f : ℝ → ℝ) (c : ι → ℝ) : diff f c ∅ = f := by
  funext x
  simp [diff]

theorem diff_insert [DecidableEq ι] (f : ℝ → ℝ) (c : ι → ℝ) {i : ι} {J : Finset ι}
    (hi : i ∉ J) (x : ℝ) :
    diff f c (insert i J) x = diff f c J x - diff f c J (x + c i) := by
  unfold diff
  rw [sum_powerset_insert hi, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun A hA => ?_
  have h : i ∉ A := fun hm => hi (mem_powerset.mp hA hm)
  rw [card_insert_of_notMem h, pow_succ, sum_insert h, add_assoc]
  ring

theorem diff_zero (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (J : Finset ι)
    {x : ℝ} (hf : ∀ y ≥ x, f y = 0) : diff f c J x = 0 := by
  refine sum_eq_zero fun A _ => ?_
  rw [hf _ (le_add_of_nonneg_right (sum_nonneg fun i _ => hc i)), mul_zero]

/-- Uniform average on [x-b,x]. -/
def sweep (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := (∫ t in x-b..x, f t) / b

theorem sweep_const (hb : 0 < b) {x a : ℝ}
    (hf : ∀ t ∈ Set.Ioo (x-b) x, f t = a) : sweep b f x = a := by
  rw [sweep, integral_congr_Ioo_of_le (g := fun _ => a) (sub_le_self _ hb.le) hf,
    intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, mul_div_cancel_left₀ _ hb.ne']

theorem sweep_anti (hb : 0 < b) (hf : Antitone f) : Antitone (sweep b f) := by
  intro x y hxy
  unfold sweep
  refine div_le_div_of_nonneg_right ?_ hb.le
  have he : (∫ t in x-b..x, f (t + (y-x))) = ∫ t in y-b..y, f t := by
    rw [integral_comp_add_right, show x-b+(y-x) = y-b by ring, show x+(y-x) = y by ring]
  rw [← he]
  have hg : Antitone (fun t => f (t + (y-x))) := fun _ _ h => hf (add_le_add_left h _)
  exact integral_mono (sub_le_self _ hb.le) hg.intervalIntegrable hf.intervalIntegrable
    (fun t => hf (le_add_of_nonneg_right (sub_nonneg.mpr hxy)))

theorem sweep_le (hb : 0 < b) (hf : ∀ x, |f x| ≤ C) (x : ℝ) :
    |sweep b f x| ≤ C := by
  rw [sweep, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  simpa only [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hb] using
    norm_integral_le_of_norm_le_const (f := f) (a := x-b) (b := x) (C := C)
      (fun t _ => by simpa only [Real.norm_eq_abs] using hf t)

def Integrates (f : ℝ → ℝ) := ∀ a b : ℝ, IntervalIntegrable f volume a b

theorem Integrates.shift (hf : Integrates f) (u : ℝ) :
    Integrates (fun t => f (t+u)) := by
  intro a b
  simpa only [add_sub_cancel_right] using ((hf (a+u) (b+u)).comp_add_right u)

theorem integrates_diff (hf : Antitone f) (c : ι → ℝ) (J : Finset ι) :
    Integrates (diff f c J) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [diff_empty]
    exact fun _ _ => hf.intervalIntegrable
  | @insert i J hi ih =>
    simp_rw [show diff f c (insert i J) =
      fun x => diff f c J x - diff f c J (x+c i) from funext (diff_insert f c hi)]
    exact fun a b => (ih a b).sub (ih.shift _ a b)

theorem diff_sweep (hf : Antitone f) (b : ℝ) (c : ι → ℝ) (J : Finset ι) :
    diff (sweep b f) c J = sweep b (diff f c J) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    funext x
    have h := integrates_diff hf c J
    rw [diff_insert _ _ hi, ih]
    unfold sweep
    simp_rw [diff_insert _ _ hi]
    rw [integral_sub (h _ _) (h.shift (c i) _ _), integral_comp_add_right, sub_div,
      show x - b + c i = x + c i - b by ring]

theorem sweep_diff (hb : 0 < b) (hf : Integrates f) (hc : ∀ t, |f t| ≤ C)
    (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |sweep b f x - sweep b f (x + u)| ≤ 2 / b * u * C := by
  let F (y : ℝ) := ∫ t in (0:ℝ)..y, f t
  have he (y : ℝ) : sweep b f y = (F y - F (y-b)) / b := by
    rw [sweep, show F y - F (y-b) = ∫ t in y-b..y, f t
      from integral_interval_sub_left (hf _ _) (hf _ _)]
  have hF (y : ℝ) : |F y - F (y+u)| ≤ C * u := by
    rw [abs_sub_comm, show F (y+u) - F y = ∫ t in y..y+u, f t
      from integral_interval_sub_left (hf _ _) (hf _ _)]
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hu] using
      norm_integral_le_of_norm_le_const (f := f) (a := y) (b := y+u) (C := C)
        (fun t _ => by simpa only [Real.norm_eq_abs] using hc t)
  rw [he, he, ← sub_div, show x+u-b = x-b+u by ring,
    sub_sub_sub_comm, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  refine (abs_sub _ _).trans ((add_le_add (hF x) (hF (x-b))).trans_eq ?_)
  field_simp
  ring

end HypercubeSieve.Cutoff
