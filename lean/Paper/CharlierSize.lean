module

public import Paper.Golden

/-! Pointwise bounds for Newton coefficients and comparison of two Poisson means. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

def Small (d : ℕ) (f : ℝ → ℝ) :=
  Poly d f ∧ ∀ n : ℕ, |f n| ≤ Real.exp (4*n)

theorem major_bound {r l : ℕ} (hr : 0 < r) (hl : Even l) (n : ℕ) :
    |major r l n| ≤ Real.exp (3*n) := by
  cases n with
  | zero => simp [major_zero r hl]
  | succ n =>
    rw [major,abs_mul,abs_pow,Nat.cast_succ,add_sub_cancel_right,bin_nat,Nat.abs_cast]
    by_cases h : n < l
    · simp [Nat.choose_eq_zero_of_lt h, Real.exp_nonneg]
    have h' : l ≤ n := le_of_not_gt h
    rw [show ((n:ℝ)+1) + (-l-1:ℝ) = ((n-l:ℕ):ℝ) by rw [Nat.cast_sub h']; ring]
    have hb : (n.choose l:ℝ) ≤ Real.exp n := by
      have hsum := single_le_sum (s := range (n+1)) (f := n.choose)
        (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h'))
      rw [Nat.sum_range_choose] at hsum
      refine le_trans (show (n.choose l:ℝ) ≤ 2^n by exact_mod_cast hsum) ?_
      have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he n
    have hu := (normalized_bound hr l (n-l)).trans (Real.exp_le_exp.mpr
      (show ((n-l:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n l))
    refine (mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) hu 2)
      (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add,Real.exp_le_exp]
    push_cast
    linarith

theorem minor_bound {r l : ℕ} (hr : 0 < r) (hl : Even l) (n : ℕ) :
    |minor r l n| ≤ Real.exp (4*n) := by
  have hu : |1-n/(l+1:ℝ)| ≤ Real.exp n := by
    refine (abs_sub ..).trans ?_
    rw [abs_one,abs_of_nonneg (by positivity : (0:ℝ) ≤ n/(l+1:ℝ))]
    have h : (n:ℝ)/(l+1) ≤ n := div_le_self (by positivity) (by simp)
    linarith [Real.add_one_le_exp n]
  rw [minor, abs_mul]
  refine (mul_le_mul hu (major_bound hr hl n) (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem major_small {r l d : ℕ} (hr : 0 < r) (hl : Even l) (hd : l+2*r ≤ d) :
    Small d (major r l) :=
  ⟨(major_poly r l).mono hd, fun n => (major_bound hr hl n).trans
    (Real.exp_le_exp.mpr (by linarith))⟩

theorem minor_small {r l d : ℕ} (hr : 0 < r) (hl : Even l) (hd : l+2*r < d) :
    Small d (minor r l) :=
  ⟨(minor_poly r l).mono hd, minor_bound hr hl⟩

theorem Small.coeff_le {d j : ℕ} {f : ℝ → ℝ} (h : Small d f) (hj : j ≤ d) :
    |coeff f j| ≤ 2^j * Real.exp (4*d) := by
  refine coeff_bound _ fun n hn => (h.2 n).trans (Real.exp_le_exp.mpr ?_)
  gcongr
  omega

theorem hit_min {x : ℝ} (hx : 0 ≤ x) : min 1 x ≤ 2*(1-Real.exp (-x)) := by
  have h : Real.exp (-x) ≤ 1/(x+1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (Real.add_one_le_exp x)
  have hi : min 1 x * (x+1) ≤ 2*x := by
    rcases le_total x 1 with hl|hl
    · rw [min_eq_right hl]; nlinarith
    · rw [min_eq_left hl]; nlinarith
  have hj := (le_div_iff₀ (by linarith : 0 < x+1)).mpr hi
  have he : 2*x/(x+1) = 2*(1-1/(x+1)) := by field_simp; ring
  linarith

theorem poisson_compare {x : ℝ} {r n : ℕ} (hx : 0 ≤ x) (hr : 0 < r)
    (hxr : x ≤ r) (hrx : r ≤ x+1) (hn : 0 < n) :
    poisson x n ≤ Real.exp 1 * min 1 x * poisson r n := by
  have hu : x^n ≤ min 1 x * (r:ℝ)^n := by
    rcases n with _|n
    · omega
    rw [pow_succ',pow_succ',← mul_assoc]
    have h : x ≤ min 1 x * r := by
      rcases le_total x 1 with h|h
      · rw [min_eq_right h]
        exact le_mul_of_one_le_right hx (by exact_mod_cast hr)
      · simpa [min_eq_left h]
    exact mul_le_mul h (pow_le_pow_left₀ hx hxr _) (by positivity) (hx.trans h)
  have he : Real.exp (-x) ≤ Real.exp 1 * Real.exp (-(r:ℝ)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [poisson,poisson,fac,fac]
  refine le_trans (mul_le_mul he (div_le_div_of_nonneg_right hu
    (show (0:ℝ) ≤ n.factorial by positivity)) (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)


end HypercubeSieve.Counts
