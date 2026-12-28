module

public import Paper.Normalize

/-! Two-sided comparison across the threshold, with an explicit error in terms of variance. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

variable {M m N L : ℕ} [NeZero M] {Y z a b : ℝ} {f : ZMod M → ℝ}

def orient (a b : ℝ) : ℝ := if b ≤ a then 1 else -1

theorem toward (a b x : ℝ) : orient a b * x ≤ |x| := by
  unfold orient
  split
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

theorem gate_pair (m : ℕ) (hz : 0 < z) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hgap : 4*z ≤ |a-b|) {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hs : |x-a| ≤ z) :
    1 - 2 * Real.exp (-(m:ℝ)*z) - (2 / z^2) * (y-b)^2 ≤
      orient a b * (gate m ((a+b)/2) x - gate m ((a+b)/2) y) := by
  have ht : 0 < (a+b)/2 := by
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ a-b)] at hgap
      linarith [hb.1]
    · rw [abs_of_nonpos (by linarith : a-b ≤ 0)] at hgap
      linarith [ha.1]
  have ht' : (a+b)/2 ≤ 1 := by linarith [ha.2,hb.2]
  have hp := Real.exp_pos (-(m:ℝ)*z)
  by_cases htiny : |y-b| ≤ z
  · have hn : 0 ≤ 2/z^2 * (y-b)^2 := by positivity
    unfold orient
    split
    · next h =>
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hgap
      linarith [gate_high m hx.2 ht hz.le (by linarith [abs_le.mp hs]),
        gate_low m hy.1 ht ht' hz.le (by linarith [abs_le.mp htiny])]
    · next h =>
      rw [abs_of_nonpos (by linarith : a-b ≤ 0)] at hgap
      linarith [gate_low m hx.1 ht ht' hz.le (by linarith [abs_le.mp hs]),
        gate_high m hy.2 ht hz.le (by linarith [abs_le.mp htiny])]
  have hn : 2 ≤ 2 / z^2 * (y-b)^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (y-b)]
  obtain ⟨hx1,hx2⟩ := gate_prob m ht hx.1
  obtain ⟨hy1,hy2⟩ := gate_prob m ht hy.1
  unfold orient
  split <;> linarith

theorem gate_comparison (hf : Admits Y f) (hy : 1 ≤ Y) (hl : 0 < L) (hn : 0 < N)
    (hm : 0 < m) (hz : 0 < z) (hs : (N:ℝ)/L ≤ z) (u : ZMod M)
    (hg : 4*z ≤ |window L u f - 𝔼 x, f x|) :
    1 - 2 * Real.exp (-(m:ℝ)*z) - (2/z^2) *
         (𝔼 v, (window L v f - 𝔼 x, f x)^2) ≤ delta allTests N (Y^m) := by
  let a := window L u f
  let b := 𝔼 x, f x
  have ha : 0 ≤ a ∧ a ≤ 1 := hf.prob hl _
  have hb : 0 ≤ b ∧ b ≤ 1 := ⟨expect_nonneg fun _ _ => (hf.range _).1,
    expect_le univ_nonempty fun _ _ => (hf.range _).2⟩
  have ht : 0 < (a+b)/2 := by
    change 4*z ≤ |a-b| at hg
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ a-b)] at hg
      linarith [hb.1]
    · rw [abs_of_nonpos (by linarith : a-b ≤ 0)] at hg
      linarith [ha.1]
  let G := fun v => gate m ((a+b)/2) (window L v f)
  have h := (hf.randomize hl hm ht).bound (one_le_pow₀ hy) hn u
  apply le_trans _ ((toward a b _).trans h)
  change _ ≤ orient a b * (window N u G - 𝔼 x, G x)
  let D := 1 - 2 * Real.exp (-(m:ℝ)*z) - 2/z^2 * (𝔼 v, (window L v f - b)^2)
  have hj (j : ℕ) (hj : j ∈ range N) :
      D ≤ orient a b * (G (u+(j:ZMod M)) - 𝔼 x, G x) := by
    have he : |window L (u+(j:ZMod M)) f-a| ≤ z :=
      (hf.slide_bound u L j).trans ((div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity)).trans hs)
    have ht := expect_le_expect (s := univ)
      (fun v _ => gate_pair m hz ha hb hg (hf.prob hl _) (hf.prob hl v) he)
    simp_rw [expect_sub_distrib, ← mul_expect, expect_sub_distrib, Fintype.expect_const] at ht
    exact ht
  have hj' := le_expect (show (range N).Nonempty from ⟨0,mem_range.mpr hn⟩) hj
  rw [← mul_expect, expect_sub_distrib, expect_const
    (show (range N).Nonempty from ⟨0,mem_range.mpr hn⟩)] at hj'
  exact hj'


end HypercubeSieve.Amplify
