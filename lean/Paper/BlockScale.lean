module

public import Paper.BlockError

/-! Choosing the degree, including a bound valid over the whole range of scales. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

def effective (X : ℕ) (Y : ℝ) := Real.log X / (Real.log Y + 6)
def blockConstant := 8*(loss+2)

theorem log_phi_bounds : 0 < Real.log goldenRatio ∧ Real.log goldenRatio ≤ 1 := by
  refine ⟨Real.log_pos Real.one_lt_goldenRatio,?_⟩
  linarith [Real.log_le_sub_one_of_pos goldenRatio_pos,goldenRatio_lt_two]

variable {X m k : ℕ} {Y s γ : ℝ}

theorem choose_even (hs : 3 ≤ s) :
    ∃ m : ℕ, 0 < m ∧ (2*m+1:ℝ) ≤ s ∧ s ≤ 2*m+3 := by
  let m := ⌊(s-1)/2⌋₊
  have hm : 1 ≤ (s-1)/2 := by linarith
  exact ⟨m, Nat.floor_pos.mpr hm,
    by linarith [show (m:ℝ) ≤ (s-1)/2 from Nat.floor_le (by linarith)],
    by linarith [show (s-1)/2 < (m:ℝ) + 1 from Nat.lt_floor_add_one _]⟩

theorem rounding (s t : ℝ) (hs : s ≤ t+3) :
    Real.exp (-(Real.log goldenRatio * t)) ≤
      8 * Real.exp (-(Real.log goldenRatio * s)) := by
  have ha : Real.exp (3*Real.log goldenRatio) ≤ 8 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log goldenRatio_pos]
    exact (pow_le_pow_left₀ goldenRatio_pos.le goldenRatio_lt_two.le 3).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [log_phi_bounds.1]

theorem counting_cost (hx : 0 < X) (hy : 1 ≤ Y) (hk : (k:ℝ) ≤ effective X Y) :
    Y^k/X * Real.exp (5*k) ≤ Real.exp (-(k:ℝ)) := by
  have hx' : 0 < (X:ℝ) := by positivity
  have hy' : 0 < Y := by linarith
  rw [effective,le_div_iff₀ (by linarith [Real.log_nonneg hy] : 0 < Real.log Y+6)] at hk
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_mul
      (by positivity) (Real.exp_ne_zero _),Real.log_div (by positivity) hx'.ne',
      Real.log_pow, Real.log_exp, Real.log_exp]
  linarith

theorem effective_cost (hx : 0 < X) (hy : 1 ≤ Y) (hu : (2*m+1:ℝ) ≤ effective X Y)
    (hl : effective X Y ≤ 2*m+3) :
    Trials.cost m (Y^(2*m+1)/X) ≤
      blockConstant * Real.exp (-(Real.log goldenRatio * effective X Y)) := by
  have he := counting_cost (k := 2*m+1) hx hy (by push_cast; exact hu)
  push_cast at he
  have hv : Real.exp (-(2*m+1:ℝ)) ≤ Real.exp (-(Real.log goldenRatio*(2*m))) :=
    Real.exp_le_exp.mpr (by nlinarith [log_phi_bounds.2])
  have hr := rounding (effective X Y) (2*m) hl
  unfold Trials.cost blockConstant
  rw [neg_mul]
  linarith [mul_le_mul_of_nonneg_left hr loss_pos.le]

theorem effective_small (hs : s ≤ 3) :
    4 ≤ blockConstant * Real.exp (-(Real.log goldenRatio * s)) := by
  have hh := rounding s 0 (by linarith)
  rw [mul_zero,neg_zero,Real.exp_zero] at hh
  unfold blockConstant
  have h : 2 ≤ loss := by
    unfold loss
    nlinarith [budget_one,Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]
  nlinarith [Real.exp_pos (-(Real.log goldenRatio * s))]

theorem effective_large (hy : 1 < Y) (hx : Y ≤ (X:ℝ))
    (hg : γ < Real.log goldenRatio)
    (hu : 6*γ/(Real.log goldenRatio-γ) ≤ Real.log Y) :
    γ * rho X Y ≤ Real.log goldenRatio * effective X Y := by
  have hl := Real.log_pos hy
  rw [div_le_iff₀ (by linarith)] at hu
  rw [effective, ← mul_div_assoc, le_div_iff₀ (by positivity), ← rho_mul X hy]
  have hv : γ * (Real.log Y + 6) ≤ Real.log goldenRatio * Real.log Y := by linarith
  exact le_trans (le_of_eq (by ring : γ * rho X Y * (Real.log Y + 6) =
    γ * (Real.log Y + 6) * rho X Y)) ((mul_le_mul_of_nonneg_right hv
      (rho_pos hy hx).le).trans_eq (by ring))

namespace Blocks
open ProgressionSieve
variable {ι : Type*} {S : Finset ι} {q : ι → ℕ} {b : ι → ℤ → ℝ}

theorem bound (h : Blocks S q) (hb : Local S q b)
    (hv : ∀ i ∈ S, ∀ n, b i n = 0 ∨ b i n = 1)
    (hy : 1 ≤ Y) (hx : Y ≤ (X:ℝ)) (hu : ∀ i ∈ S, (q i:ℝ) ≤ Y) (z : ℤ) :
    |avg (window X z) (missed S b) - refMass S (frac q b)| ≤
      blockConstant * (1-refMass S (frac q b)) *
      Real.exp (-(Real.log goldenRatio * effective X Y)) := by
  have hx' : 0 < X := Nat.cast_pos.mp (by linarith : 0 < (X:ℝ))
  have ht := h.trials hb hv hx' z hy hu
  have hp := sub_nonneg.mpr (ht 1).mass_le
  rw [← uniform_avg hx',mul_comm blockConstant,mul_assoc]
  by_cases hl : 3 ≤ effective X Y
  · obtain ⟨m,hm,h1,h2⟩ := choose_even hl
    exact ((ht (2*m+1)).precise hm (by positivity)).trans
      (mul_le_mul_of_nonneg_left (effective_cost hx' hy h1 h2) hp)
  · have ha := (ht 1).simple le_rfl (by positivity)
    rw [pow_one, mul_comm (2 * _)] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (le_trans (by
      linarith [div_le_one_of_le₀ hx (Nat.cast_nonneg X)]) (effective_small (le_of_not_ge hl))) hp)

end Blocks

end HypercubeSieve.Counts
