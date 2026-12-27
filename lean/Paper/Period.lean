module

public import Paper.Finite

/-! A short common period gives a relative bound even for a very rare union. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.System

open Spacing

variable {M N X : ℕ} [NeZero M] (s : System M)

omit [NeZero M] in
theorem hit_period (h : ∀ j < s.m, s.q j ∣ N) (x : ZMod M) :
    s.hit (x + N) = s.hit x := by
  have ht (j : ℕ) (hj : j < s.m) : s.test j (x + N) ↔ s.test j x := by
    obtain ⟨u,hu⟩ := h j hj
    rw [hu, Nat.cast_mul]
    exact s.periodic _ hj _ _
  have he : s.hit (x + N) = 1 ↔ s.hit x = 1 := by
    simp only [hit_iff]
    exact exists_congr fun j => and_congr_right (ht j)
  rcases s.hit_values (x+N) with h1 | h1 <;> rcases s.hit_values x with h2 | h2 <;>
    simp_all

theorem full_period (h : ∀ j < s.m, s.q j ∣ N) (x : ZMod M) :
    total N x s.hit = (N:ℝ) * s.p := by
  have step (a : ZMod M) : total N (a+1) s.hit = total N a s.hit := by
    have he : total (N+1) a s.hit = total (1+N) a s.hit := by rw [add_comm N]
    rw [total_add, total_add] at he
    simp only [show ∀ b : ZMod M, total 1 b s.hit = s.hit b by simp [total],
      Nat.cast_one, s.hit_period h] at he
    linarith
  have he (n : ℕ) : total N (x+(n:ZMod M)) s.hit = total N x s.hit := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, step, ih]
  have hconst (a : ZMod M) : total N a s.hit = total N x s.hit := by
    simpa using he (a-x).val
  have hm (j : ℕ) : 𝔼 a, s.hit (a+j) = s.p :=
    Fintype.expect_equiv (Equiv.addRight (j:ZMod M)) _ _ fun _ => rfl
  calc
    _ = 𝔼 a, total N a s.hit := by simp_rw [hconst, Fintype.expect_const]
    _ = _ := by
      unfold total
      rw [expect_sum_comm]
      simp_rw [hm]
      rw [sum_const, card_range, nsmul_eq_mul]

/-- A common period N of the tests need not be the ambient period M. -/
theorem period_compare (hN : 0 < N) (h : ∀ j < s.m, s.q j ∣ N) (hx : 0 < X) (x : ZMod M) :
    |window X x s.hit - s.p| ≤ (N:ℝ) * s.p / X := by
  have htotal (n : ℕ) : total (N*n) x s.hit = ((N*n : ℕ):ℝ) * s.p := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [Nat.mul_succ, total_add, ih, s.full_period h, Nat.cast_add, add_mul]
  have hrem (a : ZMod M) : total (X%N) a s.hit ≤ (N:ℝ) * s.p := by
    rw [← s.full_period h a]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt _ hN).le)
      fun _ _ _ => s.hit_nonneg _
  have he : total X x s.hit =
      ((N*(X/N):ℕ):ℝ)*s.p + total (X%N) (x+((N*(X/N):ℕ):ZMod M)) s.hit := by
    rw [← htotal, ← total_add, Nat.div_add_mod]
  have hx' := (Nat.cast_pos.mpr hx : (0:ℝ) < X)
  rw [window_div, div_sub' hx'.ne', abs_div, abs_of_pos hx', div_le_div_iff_of_pos_right hx', he]
  let a := x+((N*(X/N):ℕ):ZMod M)
  have hz : 0 ≤ total (X%N) a s.hit := sum_nonneg fun _ _ => s.hit_nonneg _
  have he' : ((N*(X/N):ℕ):ℝ) + ((X%N:ℕ):ℝ) = X := by exact_mod_cast Nat.div_add_mod X N
  have hlo := mul_nonneg (show (0:ℝ) ≤ ((X%N:ℕ):ℝ) by positivity) s.p_nonneg
  have hhi := mul_le_mul_of_nonneg_right
    (show ((X%N:ℕ):ℝ) ≤ N by exact_mod_cast (Nat.mod_lt X hN).le) s.p_nonneg
  exact abs_le.mpr ⟨by linarith [congrArg (· * s.p) he'], by
    linarith [congrArg (· * s.p) he', hrem a]⟩

theorem bounded_period {Y : ℝ} (hs : s.bounded Y) (hy : Y ≤ N) (hx : 0 < X) (x : ZMod M) :
    |window X x s.hit - s.p| ≤ (N.factorial:ℝ) * s.p / X := by
  apply s.period_compare (Nat.factorial_pos _) _ hx x
  intro j hj
  exact Nat.dvd_factorial (s.pos hj) (Nat.cast_le.mp ((hs j hj).trans hy))

end HypercubeSieve.System
