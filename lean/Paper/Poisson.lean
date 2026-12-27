module

public import Paper.Newton
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Poisson masses, factorial moments, and Newton's formula under the sum. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


def fac (r : ℝ) (j : ℕ) : ℝ := r^j / j.factorial
def poisson (r : ℝ) (n : ℕ) : ℝ := Real.exp (-r) * fac r n
def average (r : ℝ) (f : ℝ → ℝ) : ℝ := ∑' n : ℕ, poisson r n * f n
def Mean (r : ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  HasSum (fun n : ℕ => poisson r n * f n) s

variable {r s u a : ℝ} {f g : ℝ → ℝ} {k : ℕ}

theorem fac_nn (hr : 0 ≤ r) (j : ℕ) : 0 ≤ fac r j := by
  unfold fac
  positivity

theorem poisson_nn (hr : 0 ≤ r) (j : ℕ) : 0 ≤ poisson r j :=
  mul_nonneg (Real.exp_pos _).le (fac_nn hr j)

@[simp] theorem fac_zero (r : ℝ) : fac r 0 = 1 := by simp [fac]
@[simp] theorem poisson_zero (r : ℝ) : poisson r 0 = Real.exp (-r) := by simp [poisson]

theorem exp_hasSum (r : ℝ) : HasSum (fac r) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

theorem poisson_hasSum (r : ℝ) : HasSum (poisson r) 1 := by
  have h := (exp_hasSum r).mul_left (Real.exp (-r))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

theorem fac_add_mul (r : ℝ) (n j : ℕ) :
    fac r (n+j) * (n+j).choose j = fac r j * fac r n := by
  have h : ((n+j).choose j:ℝ) * (j.factorial:ℝ) * (n.factorial:ℝ) =
      (n+j).factorial := by
    exact_mod_cast (show (n+j).choose j * j.factorial * n.factorial = (n+j).factorial by
      simpa using (Nat.choose_mul_factorial_mul_factorial (n := n+j) (k := j) (by omega)))
  unfold fac
  rw [pow_add]
  field_simp
  linear_combination r^n*r^j*h

theorem binomial_mean (r : ℝ) (j : ℕ) :
    HasSum (fun n : ℕ => poisson r n * n.choose j) (fac r j) := by
  rw [← hasSum_nat_add_iff' j, sum_eq_zero (fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi), Nat.cast_zero, mul_zero]), sub_zero]
  have h := (poisson_hasSum r).mul_left (fac r j)
  rw [mul_one] at h
  refine h.congr_fun fun i => ?_
  simp only [poisson, mul_assoc, fac_add_mul]
  ring

namespace Mean

theorem value (h : Mean r f s) : average r f = s := HasSum.tsum_eq h

theorem const (r a : ℝ) : Mean r (fun _ => a) a := by
  simpa only [Mean, one_mul] using (poisson_hasSum r).mul_right a

theorem add (hf : Mean r f s) (hg : Mean r g u) : Mean r (fun x => f x + g x) (s+u) :=
  (HasSum.add hf hg).congr_fun fun _ => mul_add ..

theorem sub (hf : Mean r f s) (hg : Mean r g u) : Mean r (fun x => f x - g x) (s-u) :=
  (HasSum.sub hf hg).congr_fun fun _ => mul_sub ..

theorem scale (hf : Mean r f s) (a : ℝ) : Mean r (fun x => a * f x) (a*s) :=
  (HasSum.mul_left a hf).congr_fun fun _ => mul_left_comm ..

theorem sums {ι : Type*} (S : Finset ι) {p : ι → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ S, Mean r (p i) (a i)) :
    Mean r (fun x => ∑ i ∈ S, p i x) (∑ i ∈ S, a i) :=
  (hasSum_sum (f := fun i (n : ℕ) => poisson r n * p i n) h).congr_fun fun _ => mul_sum ..

theorem le (hf : Mean r f s) (hg : Mean r g u) (hr : 0 ≤ r)
    (hle : ∀ n : ℕ, f n ≤ g n) : s ≤ u := by
  rw [← hf.value, ← hg.value]
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hle n) (poisson_nn hr n))
    (HasSum.summable hf) (HasSum.summable hg)

theorem of_eq (hf : Mean r f s) (h : ∀ n : ℕ, g n = f n) : Mean r g s :=
  HasSum.congr_fun hf fun n => congrArg _ (h n)

end Mean

theorem Poly.mean (hf : Poly k f) (r : ℝ) :
    Mean r f (∑ j ∈ range (k+1), coeff f j * fac r j) := by
  refine (hasSum_sum (s := range (k+1)) (fun j _ =>
    (binomial_mean r j).mul_left (coeff f j))).congr_fun fun n => ?_
  rw [hf.newton n, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

theorem Poly.avg (hf : Poly k f) (r : ℝ) : Mean r f (average r f) :=
  by rw [(hf.mean r).value]; exact hf.mean r

theorem average_eq (hf : Poly k f) (r : ℝ) :
    average r f = ∑ j ∈ range (k+1), coeff f j * fac r j := (hf.mean r).value


end HypercubeSieve.Counts
