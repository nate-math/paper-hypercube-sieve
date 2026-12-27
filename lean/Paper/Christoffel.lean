module

public import Paper.Charlier

/-! The normalized Charlier kernel at a negative integer. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


def value (r : ℝ) (l j : ℕ) : ℝ := (-1:ℝ)^j * ch r j (-(l:ℝ)-1)

@[simp] theorem value_zero (r : ℝ) (l : ℕ) : value r l 0 = 1 := by simp [value]

theorem value_step (r : ℝ) (l j : ℕ) :
    value r l (j+1) = (l+1:ℝ) * value r (l+1) j + r * value r l j := by
  simp only [value, ch_succ, pow_succ, Nat.cast_add, Nat.cast_one]
  rw [show -(l:ℝ) - 1 - 1 = -((l:ℝ) + 1) - 1 by ring]
  ring

theorem value_abs {r : ℝ} (hr : 0 ≤ r) (l j : ℕ) :
    r^j ≤ value r l j := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    rw [value_step,pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih _) hr).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) ((pow_nonneg hr _).trans (ih _))))

theorem value_eq {r : ℝ} (hr : 0 ≤ r) (l j : ℕ) :
    value r l j = |ch r j (-(l:ℝ)-1)| := by
  have h := (pow_nonneg hr j).trans (value_abs hr l j)
  conv_lhs => rw [← abs_of_nonneg h, value, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem ch_bound {r : ℝ} (hr : 0 ≤ r) (j n : ℕ) : |ch r j n| ≤ (r+n)^j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [ch_succ,pow_succ',add_mul]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,Nat.abs_cast,abs_of_nonneg hr,add_comm]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _) hr) ?_
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.cast_succ,add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left ((ih n).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)) (by positivity)

def weight (r l j : ℕ) : ℝ := ch r j (-(l:ℝ)-1) / (j.factorial * (r:ℝ)^j)
def term (r l j : ℕ) : ℝ := weight r l j * ch r j (-(l:ℝ)-1)
def kernel (r l : ℕ) : ℝ := ∑ j ∈ range (r+1), term r l j
def raw (r l : ℕ) (x : ℝ) := ∑ j ∈ range (r+1), weight r l j * ch r j x
def normalized (r l : ℕ) (x : ℝ) := raw r l x / kernel r l

theorem term_value (r l j : ℕ) :
    term r l j = value r l j ^ 2 / (j.factorial * (r:ℝ)^j) := by
  rw [value_eq (by positivity),sq_abs,term,weight]
  ring

theorem term_nn (r l j : ℕ) : 0 ≤ term r l j := by
  rw [term_value]
  positivity

theorem kernel_pos (r l : ℕ) : 0 < kernel r l := by
  have h := single_le_sum (f := term r l) (s := range (r+1))
    (fun j _ => term_nn _ _ j) (show 0 ∈ range (r+1) from by simp)
  exact lt_of_lt_of_le (by simp [term_value]) h

theorem normalized_at (r l : ℕ) : normalized r l (-(l:ℝ)-1) = 1 :=
  div_self (kernel_pos r l).ne'

theorem normalized_poly (r l : ℕ) : Poly r (normalized r l) := by
  unfold normalized raw
  refine Poly.div (Poly.sums _ ?_) _
  intro i hi
  exact ((ch_poly r i).mono (by simpa using hi)).scale _

theorem raw_ch {r : ℕ} (hr : 0 < r) (l i : ℕ) (hi : i ∈ range (r+1)) :
    Mean r (fun x => raw r l x * ch r i x) (ch r i (-(l:ℝ)-1)) := by
  have h := Mean.sums (range (r+1)) fun j _ => (ch_orthogonal r j i).scale (weight r l j)
  have hw : weight r l i * (i.factorial * (r:ℝ)^i) = ch r i (-(l:ℝ)-1) := by
    unfold weight
    field_simp
  simp only [mul_ite, mul_zero, sum_ite_eq', ite_eq_left hi, hw] at h
  unfold raw
  simp only [sum_mul, mul_assoc]
  exact h

theorem normalized_sq {r : ℕ} (hr : 0 < r) (l : ℕ) :
    Mean r (fun x => normalized r l x ^ 2) (1/kernel r l) := by
  have u := Mean.sums (range (r+1)) fun i hi => (raw_ch hr l i hi).scale (weight r l i)
  have h : Mean r (fun x => raw r l x ^ 2) (kernel r l) := by
    refine u.of_eq fun n => ?_
    simp_rw [mul_left_comm (weight r l _) (raw r l _)]
    rw [← mul_sum, pow_two]
    rfl
  have z := h.scale (1/(kernel r l)^2)
  have he : 1/(kernel r l)^2 * kernel r l = 1/kernel r l := by
    have := kernel_pos r l
    field_simp
  rw [he] at z
  exact z.of_eq fun n => by unfold normalized; ring

theorem normalized_bound {r : ℕ} (hr : 0 < r) (l n : ℕ) :
    |normalized r l n| ≤ Real.exp n := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [normalized,abs_div,abs_of_pos (kernel_pos _ _),div_le_iff₀ (kernel_pos _ _),raw,kernel,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  have h : (r + (n:ℝ)) ^ j ≤ Real.exp n * (r:ℝ)^j := by
    have hb : (r:ℝ) + n ≤ Real.exp ((n:ℝ)/r) * r := by
      have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((n:ℝ)/r)) hr'.le
      rw [add_mul,div_mul_cancel₀ _ hr'.ne',one_mul,add_comm] at this
      exact this
    refine (pow_le_pow_left₀ (by positivity) hb j).trans ?_
    rw [mul_pow,← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      have h : (j:ℝ) ≤ r := by exact_mod_cast (show j ≤ r by simpa using hj)
      field_simp
      nlinarith)) (by positivity)
  have ht := (ch_bound hr'.le j n).trans (h.trans
    (mul_le_mul_of_nonneg_left (value_abs hr'.le l j) (Real.exp_pos _).le))
  rw [value_eq hr'.le] at ht
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← abs_mul]
  exact congrArg (Real.exp n * ·) (abs_of_nonneg (term_nn r l j))


end HypercubeSieve.Counts
