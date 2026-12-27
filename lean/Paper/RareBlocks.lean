module

public import Paper.Relative
public import Paper.Coprime

/-! A finite sufficient condition for relative error. The effective degree includes the arithmetic loss. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real ProgressionSieve

variable {ι : Type*} {S : Finset ι} {q : ι → ℕ} {b : ι → ℤ → ℝ}
    {X M m : ℕ} {Y t F : ℝ}

theorem collect_relative (hx : 0 < X) (hy : 1 ≤ Y)
    (hu : (2*m+1:ℝ) ≤ effective X Y) (hl : effective X Y ≤ 2*m+3)
    (hs : 5 ≤ effective X Y) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : 0 < F) (hm : -Real.log F ≤ m) :
    F * (loss * Real.exp (-(m*t^3/2))) +
      Y^(2*m+1)/X * (2 * Real.exp (5*(2*m+1:ℝ))) ≤
    (loss + 2) * F * Real.exp (-(effective X Y*t^3/10)) := by
  have he := counting_cost (k := 2*m+1) hx hy (by push_cast; exact hu)
  push_cast at he
  have htm : (m:ℝ)*t^3 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ ht ht')
  have h2 : Real.exp (-(2*m+1:ℝ)) ≤ F * Real.exp (-(m*t^3/2)) := by
    nth_rw 1 [← Real.exp_log hf]
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hm' : effective X Y/10 ≤ m/2 := by linarith
  have h3 := Real.exp_le_exp.mpr (show -(m*t^3/2) ≤ -(effective X Y*t^3/10)
    by linarith [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ t^3)])
  have h4 := mul_le_mul_of_nonneg_left h3
    (by have := loss_pos; positivity : 0 ≤ (loss+2)*F)
  linarith

namespace Blocks
variable (h : Blocks S q) (hb : Local S q b) (hv : ∀ i ∈ S, ∀ n, b i n = 0 ∨ b i n = 1)
include h hb hv

theorem relative_bound (hy : 1 ≤ Y) (hx : Y ≤ (X:ℝ)) (hu : ∀ i ∈ S, (q i:ℝ) ≤ Y)
    (hf : 0 < refMass S (frac q b)) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 2*(-Real.log (refMass S (frac q b)))+5 ≤ effective X Y*(1-t^2)) (z : ℤ) :
    |avg (window X z) (missed S b) - refMass S (frac q b)| ≤
      (loss + 2) * refMass S (frac q b) * Real.exp (-(effective X Y*t^3/10)) := by
  have hx' : 0 < X := Nat.cast_pos.mp (by linarith : 0 < (X:ℝ))
  have htrial := h.trials hb hv hx' z hy hu
  have ha := Real.log_nonpos hf.le (htrial 1).mass_le
  have hs : 5 ≤ effective X Y := by
    have hp : 0 ≤ effective X Y := div_nonneg (Real.log_nonneg (hy.trans hx)) (by linarith [Real.log_nonneg hy])
    linarith [show 0 ≤ effective X Y*t^2 by positivity]
  obtain ⟨m,hm,h1,h2⟩ := choose_even (show 3 ≤ effective X Y by linarith)
  have hh : -Real.log (refMass S (frac q b))+1 ≤ m*(1-t^2) := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1-t^2 by nlinarith)]
  rw [← uniform_avg hx']
  refine ((htrial (2*m+1)).relative (by positivity) hf ht ht' hh).trans
    (collect_relative hx' hy h1 h2 hs ht ht' hf ?_)
  linarith [show 0 ≤ (m:ℝ)*t^2 by positivity]

theorem period_bound {N : ℕ} (hx : 0 < X) (hu : ∀ i ∈ S, q i ≤ N) (z : ℤ) :
    |avg (window X z) (missed S b) - refMass S (frac q b)| ≤
      N.factorial / (X:ℝ) * refMass S (frac q b) := by
  have hl : Local S q (fun i n => 1-b i n) := fun i hi u v e => congrArg (1 - ·) (hb i hi u v e)
  have hm : BlockMean (∏ i ∈ S, q i) (missed S b) (refMass S (frac q b)) := by
    intro x
    exact (h.product hl x).trans (congrArg _ (prod_congr rfl (h.frac_complement b)))
  have hn (n : ℤ) : 0 ≤ missed S b n := by
    refine prod_nonneg fun i hi => ?_
    rcases hv i hi n with e|e <;> simp [e]
  have hd : (∏ i ∈ S, q i) ∣ N.factorial :=
    h.divides fun i hi => Nat.dvd_factorial (h.pos i hi) (hu i hi)
  exact hm.near h.pos_prod hn hx z (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos _) hd))

end Blocks

namespace GroupedTests
variable {a : Tests} (g : GroupedTests a m M Y)
include g

theorem rare (hM : 0 < M) (hy : 1 ≤ Y) (hx : Y ≤ (X:ℝ))
    (hf : 0 < avg (window M 0) (miss a m)) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 2*(-Real.log (avg (window M 0) (miss a m)))+5 ≤ effective X Y*(1-t^2)) (z : ℤ) :
    |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
      (loss + 2) * avg (window M 0) (miss a m) * Real.exp (-(effective X Y*t^3/10)) := by
  rw [g.full hM] at hf hr ⊢
  rw [← g.same]
  exact g.blocks.relative_bound read (fun q _ => values q) hy hx g.size hf ht ht' hr z

end GroupedTests

end HypercubeSieve.Counts
