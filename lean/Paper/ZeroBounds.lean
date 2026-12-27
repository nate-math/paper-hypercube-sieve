module

public import Paper.CharlierSize

/-! Poisson sandwiches with simultaneous control of gap, degree and size. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

theorem mean0_le {r : ℝ} {f : ℝ → ℝ} {d : ℕ} (hr : 0 ≤ r) (hf : Poly d f)
    (h : ∀ n : ℕ, f n ≤ atZero n) : average r f ≤ Real.exp (-r) := by
  have he := hasSum_ite_eq (0:ℕ) (Real.exp (-r))
  rw [← he.tsum_eq]
  refine Summable.tsum_le_tsum (g := fun n => if n = 0 then Real.exp (-r) else 0)
    ?_ (HasSum.summable (hf.avg r)) he.summable
  intro n
  refine (mul_le_mul_of_nonneg_left (h n) (poisson_nn hr n)).trans_eq ?_
  by_cases hn : n = 0 <;> simp [atZero,hn]

theorem gap_at {x : ℝ} {r l : ℕ} (hl : Even l) (hr : 0 < r)
    (hx : 0 ≤ x) (hxr : x ≤ r) (hrx : r ≤ x+1) :
    average x (major r l) - average x (minor r l) ≤
      Real.exp 1 * min 1 x * gap r l := by
  have h := ((major_poly r l).avg x).sub ((minor_poly r l).avg x)
  have g := HasSum.mul_left (Real.exp 1 * min 1 x) (gap_formula hr l)
  rw [← (HasSum.tsum_eq h),← g.tsum_eq]
  refine Summable.tsum_le_tsum ?_ (HasSum.summable h) g.summable
  intro n
  simp only [← mul_assoc]
  cases n with
  | zero => simp [minor]
  | succ n =>
    obtain ⟨ha,hb⟩ := bracket r hl (n+1)
    exact mul_le_mul_of_nonneg_right (poisson_compare hx hr hxr hrx (by omega))
      (sub_nonneg.mpr (ha.trans hb))

structure ZeroBounds (d : ℕ) (x y e : ℝ) (lo hi : ℝ → ℝ) : Prop where
  smallLo : Small d lo
  smallHi : Small d hi
  lower : ∀ n : ℕ, lo n ≤ atZero n
  upper : ∀ n : ℕ, atZero n ≤ hi n
  thin : x = y ∨ lo = fun _ => 0
  estimate : average y hi - average y lo ≤ e

def loss : ℝ := 4 * Real.exp 1 * budget

theorem loss_pos : 0 < loss := by
  have := budget_pos
  unfold loss
  positivity

theorem log_phi_le : 2*Real.log goldenRatio ≤ 1 := by
  have h := tangent (le_refl 0) (Real.log_nonneg one_lt_goldenRatio.le)
  rw [Real.exp_neg (Real.log goldenRatio), Real.exp_log goldenRatio_pos,inv_goldenRatio] at h
  simp only [neg_zero, exp_zero] at h
  linarith [goldenRatio_add_goldenConj]

theorem phi_gap {r l m : ℕ} (hr : 0 < r) (h : l+2*r = 2*m) :
    gap r l ≤ budget * Real.exp (-Real.log goldenRatio * (2*m:ℝ)) := by
  have he : (l:ℝ)+2*r = 2*m := by exact_mod_cast h
  simpa only [he] using golden_gap hr l

theorem poisson_bounds {x : ℝ} {m : ℕ} (hx : 0 < x) (hm : 0 < m) :
    ∃ lo hi, ZeroBounds (2*m+1) x (min x m)
      (loss * (1-Real.exp (-x)) * Real.exp (-Real.log goldenRatio * (2*m:ℝ))) lo hi := by
  have hp : 0 ≤ 1-Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hb := budget_pos
  rcases le_total x (m:ℝ) with h|h
  · let r := ⌈x⌉₊
    let l := 2*(m-r)
    have hr : 0 < r := Nat.ceil_pos.mpr hx
    have hl : Even l := even_two_mul _
    have hu : r ≤ m := Nat.ceil_le.mpr h
    have he : l+2*r = 2*m := by unfold l; omega
    rw [min_eq_left h]
    refine ⟨minor r l, major r l,minor_small hr hl (by omega),
      major_small hr hl (by omega), fun n => (bracket r hl n).1,
      fun n => (bracket r hl n).2, Or.inl rfl, ?_⟩
    have hxr : x ≤ r := Nat.le_ceil _
    have hrx : (r:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one hx.le).le
    refine (gap_at hl hr hx.le hxr hrx).trans ?_
    have hg : 0 ≤ gap r l :=
      div_nonneg (fac_nn (by positivity) _) (kernel_pos _ _).le
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hit_min hx.le) (Real.exp_pos _).le)
      (phi_gap hr he) hg (by positivity)).trans ?_
    unfold loss
    linarith [show 0 ≤ Real.exp 1 * budget * (1-Real.exp (-x)) *
      Real.exp (-Real.log goldenRatio * (2*m:ℝ)) by positivity]
  · have hh : 1 ≤ 2*(1-Real.exp (-x)) := by
      have he : 1 ≤ x := le_trans (by exact_mod_cast hm : (1:ℝ) ≤ m) h
      simpa [min_eq_left he] using hit_min hx.le
    rw [min_eq_right h]
    have hl : Even 0 := by simp
    refine ⟨fun _ => 0,major m 0,⟨Poly.const _,fun n => by simp [Real.exp_nonneg]⟩,
      major_small hm hl (by omega),fun n => by unfold atZero; split <;> norm_num,
      fun n => (bracket m hl n).2,Or.inr rfl,?_⟩
    have he := gap_formula hm 0
    have ha := ((major_poly m 0).avg m).sub ((minor_poly m 0).avg m)
    have hi := (HasSum.unique ha he).le.trans (phi_gap hm (l := 0) (m := m) (by omega))
    have hminor := mean0_le (r := (m:ℝ)) (by positivity) (minor_poly m 0)
      (fun n => (bracket m hl n).1)
    have htilt : -(m:ℝ) ≤ -Real.log goldenRatio * (2*m:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right log_phi_le (show (0:ℝ) ≤ m by positivity)]
    rw [(Mean.const m 0).value, sub_zero]
    have hu : budget + 1 ≤ loss * (1-Real.exp (-x)) := by
      unfold loss
      have hh' := mul_le_mul_of_nonneg_left hh hb.le
      have hpos := mul_nonneg hb.le hp
      nlinarith [budget_one, mul_le_mul_of_nonneg_right
        (Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)) hpos]
    linarith [Real.exp_le_exp.mpr htilt, mul_le_mul_of_nonneg_right hu
      (Real.exp_pos (-Real.log goldenRatio * (2*m:ℝ))).le]


end HypercubeSieve.Counts
