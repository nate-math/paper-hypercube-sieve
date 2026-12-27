module

public import Paper.Christoffel

/-! Polynomial bounds for a zero count and their exact Poisson gap. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


def bin : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j+1, x => bin j x * (x - j) / (j+1:ℝ)

theorem bin_poly (j : ℕ) : Poly j (bin j) := by
  induction j with
  | zero => exact Poly.const 1
  | succ j ih => exact (ih.mul (Poly.var.sub (Poly.const _))).div _

theorem bin_neg (j : ℕ) : bin j (-1) = (-1:ℝ)^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [bin, ih, pow_succ]
    field_simp
    ring

@[simp] theorem bin_nat (n j : ℕ) : bin j n = (n.choose j:ℝ) := by
  induction j with
  | zero => simp [bin]
  | succ j ih =>
    rw [bin, ih, div_eq_iff (by positivity)]
    by_cases h : j ≤ n
    · have he := congrArg (fun t : ℕ => (t:ℝ)) (Nat.choose_succ_right_eq n j)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at he
      exact he.symm
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < j),
        Nat.choose_eq_zero_of_lt (by omega : n < j+1)]
      simp

theorem bin_shift (n j : ℕ) :
    n / (j+1:ℝ) * bin j ((n:ℝ)-1) = n.choose (j+1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.cast_succ, add_sub_cancel_right, bin_nat, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    exact_mod_cast Nat.add_one_mul_choose_eq n j

def major (r l : ℕ) (x : ℝ) :=
  bin l (x-1) * normalized r l (x + (-(l:ℝ)-1)) ^ 2
def minor (r l : ℕ) (x : ℝ) := (1-x/(l+1:ℝ)) * major r l x
def gap (r l : ℕ) := fac r (l+1) / kernel r l

theorem major_poly (r l : ℕ) : Poly (l+2*r) (major r l) := by
  rw [two_mul]
  exact ((bin_poly l).shift (-1)).mul (((normalized_poly r l).shift _).sq)

theorem minor_poly (r l : ℕ) : Poly (l+2*r+1) (minor r l) :=
  (((Poly.const 1).sub (Poly.var.div (l+1))).mul (major_poly r l)).mono (by omega)

def atZero (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem major_zero (r : ℕ) {l : ℕ} (hl : Even l) : major r l 0 = 1 := by
  simp [major,bin_neg,hl.neg_one_pow,normalized_at]

theorem bracket (r : ℕ) {l : ℕ} (hl : Even l) (n : ℕ) :
    minor r l n ≤ atZero n ∧ atZero n ≤ major r l n := by
  cases n with
  | zero => simp [minor,atZero,major_zero r hl]
  | succ n =>
    have hh : 0 ≤ major r l (n+1:ℕ) := by
      rw [major,Nat.cast_succ,add_sub_cancel_right,bin_nat]
      positivity
    simp only [atZero, Nat.succ_ne_zero, ↓reduceIte]
    refine ⟨?_,hh⟩
    by_cases h : n < l
    · simp [minor,major,Nat.cast_succ,bin_nat,Nat.choose_eq_zero_of_lt h]
    · refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) hh
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : l+1 ≤ n+1)

theorem gap_formula {r : ℕ} (hr : 0 < r) (l : ℕ) :
    Mean r (fun x => major r l x - minor r l x) (gap r l) := by
  have he (n : ℕ) : major r l n - minor r l n =
      n.choose (l+1) * normalized r l ((n:ℝ) + (-(l:ℝ)-1)) ^ 2 := by
    rw [minor, major, ← bin_shift]
    ring
  unfold Mean
  rw [← hasSum_nat_add_iff' (l+1), sum_eq_zero (fun i hi => by
    simp only [he, Nat.choose_eq_zero_of_lt (mem_range.mp hi),Nat.cast_zero,zero_mul,mul_zero]),sub_zero]
  have hz := HasSum.mul_left (fac r (l+1)) (normalized_sq hr l)
  rw [mul_one_div] at hz
  refine hz.congr_fun fun n => ?_
  simp only [he, show ((n+(l+1):ℕ):ℝ) + (-(l:ℝ)-1) = n by push_cast; ring]
  unfold poisson
  rw [← mul_assoc, mul_assoc (Real.exp _), fac_add_mul]
  ring


end HypercubeSieve.Counts
