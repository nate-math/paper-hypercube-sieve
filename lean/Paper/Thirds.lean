module

public import Paper.WindowDecay

/-! Lengths and scale comparisons for translated windows. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

open Real
variable {X m : ℕ} {Y r : ℝ}

def long (X : ℕ) := ⌊exp (2 * log X / 3)⌋₊
def short (X : ℕ) := ⌊exp (log X / 3)⌋₊

/-- The deliberately generous threshold keeps the scale estimates elementary. -/
def onset : ℝ := 1000000

theorem floor_exp_lower {u v : ℝ} (hv : 0 ≤ v) (hu : v+1 ≤ u) :
    exp v ≤ (⌊exp u⌋₊ : ℝ) := by
  have hi := exp_le_exp.mpr hu
  rw [exp_add] at hi
  have he := add_one_le_exp 1
  have hj := Nat.lt_floor_add_one (exp u)
  nlinarith [Real.one_le_exp hv]

theorem extra_room (hr : onset ≤ r) {x : ℝ} (hx : r/48 ≤ x) : 64*r ≤ exp x := by
  unfold onset at hr
  have hp : 0 ≤ r/48 := by linarith
  refine le_trans ?_ (exp_le_exp.mpr hx)
  have he := Real.pow_div_factorial_le_exp _ hp 2
  norm_num [Nat.factorial] at he
  nlinarith

structure Thirds (X : ℕ) (Y : ℝ) : Prop where
  pos : 0 < short X
  big : 0 < long X
  depth : log X / 4 ≤ log (short X)
  depth' : log X / 2 ≤ log (long X)
  outer : ((long X:ℝ) / X) * Y ≤ 1 / (32 * rho X Y)
  inner : (short X:ℝ) / long X ≤ 1 / (64 * rho X Y)

theorem thirds (hy : 2 ≤ Y) (hx : Y ≤ X) (hr : onset ≤ rho X Y) : Thirds X Y := by
  have hl := log_min hy
  have hm := rho_mul X (by linarith : 1 < Y)
  have hh : 1000000 ≤ rho X Y := hr
  have hp := rho_pos (by linarith : 1 < Y) hx
  have hx' : (0:ℝ) < X := by linarith
  have hs : rho X Y / 4 ≤ log X := by nlinarith
  have hn : exp (log X / 4) ≤ (short X:ℝ) :=
    floor_exp_lower (by linarith) (by linarith)
  have hj : exp (log X / 2) ≤ (long X:ℝ) :=
    floor_exp_lower (by linarith) (by linarith)
  have hv : (0:ℝ) < short X := (exp_pos _).trans_le hn
  have hw : (0:ℝ) < long X := (exp_pos _).trans_le hj
  refine ⟨Nat.cast_pos.mp hv,Nat.cast_pos.mp hw,?_,?_,?_,?_⟩
  · simpa using log_le_log (exp_pos _) hn
  · simpa using log_le_log (exp_pos _) hj
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hx' (by positivity), one_mul]
    have he : log Y * 12 ≤ log X := by nlinarith
    calc
      _ ≤ exp (2*log X/3) * exp (log Y) * exp (log X/3 - log Y) := by
        refine mul_le_mul (mul_le_mul (Nat.floor_le (exp_pos _).le)
          (by rw [exp_log (by linarith : 0 < Y)]) (by linarith) (by positivity))
          ((show 32 * rho X Y ≤ 64 * rho X Y by linarith).trans
            (extra_room hr (by linarith))) (by positivity) (by positivity)
      _ = _ := by rw [← exp_add,← exp_add, show 2*log X/3+log Y+(log X/3-log Y) = log X by ring,
        exp_log hx']
  · rw [div_le_div_iff₀ hw (by positivity),one_mul]
    calc
      _ ≤ exp (log X/3) * exp (log X/6) :=
        mul_le_mul (Nat.floor_le (exp_pos _).le) (extra_room hr (by linarith))
          (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_add, show log X/3+log X/6 = log X/2 by ring]; exact hj

theorem Thirds.variance_scale (h : Thirds X Y) (hy : 2 ≤ Y) :
    exp (rho X Y / 8) ≤ (long X:ℝ)^((1/4:ℝ)/log Y) := by
  have hl := log_min hy
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr h.big), Real.exp_le_exp, rho, ← mul_div_assoc,
    div_right_comm, div_le_div_iff_of_pos_right (by linarith : 0 < log Y)]
  linarith [h.depth']

end HypercubeSieve.Amplify
