module

public import Paper.Poisson

/-! Charlier orthogonality by a Poisson summation by parts. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


def ch (r : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j+1, x => x * ch r j (x-1) - r * ch r j x

@[simp] theorem ch_zero (r x : ℝ) : ch r 0 x = 1 := rfl
theorem ch_succ (r x : ℝ) (j : ℕ) :
    ch r (j+1) x = x * ch r j (x-1) - r * ch r j x := rfl

theorem ch_poly (r : ℝ) (i : ℕ) : Poly i (ch r i) := by
  induction i with
  | zero => exact Poly.const 1
  | succ i ih =>
    simp only [show ch r (i+1) = (fun x => x * ch r i (x + -1) - r * ch r i x) from rfl]
    exact ((Poly.var.mul (ih.shift (-1))).mono (by omega)).sub
      ((ih.scale r).mono (by omega))

theorem ch_diff (r : ℝ) (j : ℕ) (x : ℝ) :
    ch r (j+1) (x+1) - ch r (j+1) x = (j+1:ℝ) * ch r j x := by
  induction j generalizing x with
  | zero => simp [ch_succ]
  | succ j ih =>
    have h := ih (x-1)
    rw [sub_add_cancel] at h
    rw [ch_succ, ch_succ r x (j+1), add_sub_cancel_right, Nat.cast_add, Nat.cast_one]
    linear_combination x*h - r*(ih x) - (j+1:ℝ)*(ch_succ r x j)

theorem poisson_step (r : ℝ) (n : ℕ) :
    poisson r (n+1) * ((n:ℝ)+1) = r * poisson r n := by
  unfold poisson fac
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem Mean.raise {r s : ℝ} {f : ℝ → ℝ} (hf : Mean r f s) :
    Mean r (fun x => x * f (x-1)) (r*s) := by
  unfold Mean
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← mul_assoc, poisson_step]
  simp_rw [mul_assoc]
  exact HasSum.mul_left r hf

theorem ch_adjoint {f : ℝ → ℝ} {k : ℕ} (hf : Poly k f) (r : ℝ) (j : ℕ) :
    average r (fun x => ch r (j+1) x * f x) =
      r * average r (fun x => ch r j x * (f (x+1) - f x)) := by
  have u := ((ch_poly r j).mul (hf.shift 1)).avg r
  have v := ((ch_poly r j).mul hf).avg r
  have h := (u.raise.sub (v.scale r)).value
  have h' := (u.sub v).value
  simp only [sub_add_cancel,mul_sub] at h h' ⊢
  simp only [ch_succ, sub_mul,mul_assoc, mul_sub, h, h']

theorem ch_mean_succ (r : ℝ) (j : ℕ) : average r (ch r (j+1)) = 0 := by
  have e := ch_adjoint (Poly.const (k := 0) 1) r j
  simpa [show average r (fun _ => 0) = 0 from (Mean.const r 0).value] using e

theorem ch_orthogonal (r : ℝ) (j i : ℕ) :
    Mean r (fun x => ch r j x * ch r i x)
      (if j=i then j.factorial * r^j else 0) := by
  have H := ((ch_poly r j).mul (ch_poly r i)).avg r
  suffices h : average r (fun x => ch r j x * ch r i x) =
      (if j=i then j.factorial * r^j else 0) by rwa [h] at H
  clear H
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simpa using (Mean.const r 1).value
    | succ i => simpa using ch_mean_succ r i
  | succ j ih =>
    cases i with
    | zero => simpa using ch_mean_succ r j
    | succ i =>
      have h := ((((ch_poly r j).mul (ch_poly r i)).avg r).scale (i+1)).value
      rw [ih i] at h
      rw [ch_adjoint (ch_poly r (i+1))]
      simp only [ch_diff, mul_left_comm (ch r j _) (i+1:ℝ), h,
        Nat.succ.injEq, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      split
      · subst i; push_cast; ring
      · ring


end HypercubeSieve.Counts
