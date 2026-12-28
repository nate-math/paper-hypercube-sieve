module

public import Paper.GateComparison
public import Paper.Thirds

/-! From relative oscillation to nearly full discrepancy. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

open Real
variable {M X m : ℕ} [NeZero M] {Y d r : ℝ}

def constant := exp 1 + 2 + 4194304 * K (1/4)

theorem constant_large : exp 1 ≤ constant := by
  unfold constant
  linarith [good_quarter.one_le]

theorem loss_control (hm : (m:ℝ) ≤ r) (hd : d ≤ 1) (hp : 1 ≤ m*d) :
    2 * exp (-(m:ℝ) * (d/64)) +
        (2/(d/64)^2)*(K (1/4) / exp (r/8)) ≤
        constant * exp (-(m:ℝ)*d/64) := by
  have dm : 0 < d := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) h]
  have hr := (Nat.cast_nonneg m).trans hm
  have hk : 0 < K (1/4) := by linarith [good_quarter.one_le]
  have h₁ : (2/(d/64)^2) ≤ 8192*(m:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (n := 2) hp]
  have h₂ : (m:ℝ)^2 ≤ 512 * exp (r/16) := by
    have he := pow_div_factorial_le_exp (r/16) (by positivity) 2
    norm_num [Nat.factorial] at he
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2]
  have h₃ : exp (r/16)/exp (r/8) ≤ exp (-(m:ℝ)*d/64) := by
    rw [← exp_sub,exp_le_exp]
    nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) hd]
  rw [show -(m:ℝ)*(d/64) = -(m:ℝ)*d/64 by ring]
  refine le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right
      (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (by positivity)) _) ?_
  unfold constant
  have he := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ K (1/4) from hk.le)
  rw [← mul_div_assoc, mul_comm (K _), mul_div_assoc] at he
  linarith [mul_nonneg (exp_pos 1).le (exp_pos (-(m:ℝ)*d/64)).le]

theorem amplify_windows (s : System M) (hy : 2 ≤ Y) (hx : Y ≤ X) (hs : s.bounded Y)
    (hr : onset ≤ rho X Y) (h1 : 0 < m) (hm : (m:ℝ) ≤ rho X Y)
    (a b : ZMod M) (hp : 1/Y ≤ window X a s.hit) (hd : d ≤ 1)
    (he : d ≤ (window X a s.hit - window X b s.hit) / window X a s.hit) :
    1 - delta allTests (short X) (Y^m) ≤ constant * exp (-(m:ℝ)*d/64) := by
  have hg := thirds hy hx hr
  have hy' : 0 < Y := by linarith
  have hx' := Nat.cast_pos.mp (hy'.trans_le hx)
  have hr' := rho_pos (by linarith : 1 < Y) hx
  have hk : 0 < K (1/4) := by linarith [good_quarter.one_le]
  by_cases hmd : 1 ≤ m*d
  · have hd' : 1 / rho X Y ≤ d := by
      have hm' : 0 < (m:ℝ) := by positivity
      exact (one_div_le_one_div_of_le hm' hm).trans
        ((div_le_iff₀ hm').mpr (by linarith))
    have hp' := lt_of_lt_of_le (by positivity : 0 < 1/Y) hp
    have hd0 := lt_of_lt_of_le (by positivity : 0 < 1 / rho X Y) hd'
    have hsmall : (long X:ℝ) / X / window X a s.hit ≤ d/32 := by
      calc
        _ ≤ (long X:ℝ) / X / (1/Y) := div_le_div_of_nonneg_left (by positivity)
          (by positivity) hp
        _ = (long X:ℝ) / X * Y := by field_simp
        _ ≤ _ := hg.outer.trans (by rw [mul_comm (32:ℝ),← div_div]; linarith)
    obtain ⟨u,hu,z,hz⟩ := lift_gap (admits_hit hs) hx' hg.big a b hp' hd0 he hsmall
    have hgate := gate_comparison hu (by linarith : 1 ≤ Y) hg.big hg.pos h1
      (show 0 < d / 64 by positivity)
      (hg.inner.trans (by rw [mul_comm (64:ℝ),← div_div]; linarith)) z
      (by linarith)
    have hv : (𝔼 v, (window (long X) v u - 𝔼 x, u x)^2) ≤ K (1/4) / exp (rho X Y / 8) := by
      rw [← hu.eq_hit]
      have hb := witness_bounded (by linarith : 1 ≤ Y) u
      refine (window_variance _ hy hb hg.big).trans ?_
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hk.le (witnessSystem Y u).p_le)
        (by positivity)).trans (div_le_div_of_nonneg_left hk.le (exp_pos _) (hg.variance_scale hy))
    have hmle := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 / (d / 64)^2 by positivity)
    exact (show 1 - delta allTests (short X) (Y^m) ≤
      2 * exp (-(m:ℝ) * (d/64)) + (2/(d/64)^2)*(K (1/4) / exp (rho X Y/8))
      by linarith).trans (loss_control hm hd hmd)
  · have he' : 1 ≤ exp 1 * exp (-(m:ℝ)*d/64) := by
      rw [← exp_add]
      exact one_le_exp (by linarith)
    exact (sub_le_self _ (delta_nonneg _ _ _)).trans
      (he'.trans (mul_le_mul_of_nonneg_right constant_large (exp_pos _).le))

end HypercubeSieve.Amplify
