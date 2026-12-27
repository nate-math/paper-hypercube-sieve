module

public import Paper.Differences
public import Mathlib.Data.Nat.Factorial.Basic

/-! The common cutoff obtained by averaging at harmonic widths. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve

def harmonic (r : ℕ) : ℝ := ∑ j ∈ range r, 1 / ((j:ℝ) + 1)

theorem harmonic_one_le {r : ℕ} (hr : 1 ≤ r) : 1 ≤ harmonic r := by
  have he : harmonic 1 = 1 := by simp [harmonic]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hr) fun _ _ _ => by positivity

theorem harmonic_pos {r : ℕ} (hr : 1 ≤ r) : 0 < harmonic r :=
  lt_of_lt_of_le zero_lt_one (harmonic_one_le hr)

namespace Cutoff

/-- Start at level j+1 with n averages still to apply. -/
def profile (b a : ℝ) : ℕ → ℕ → ℝ → ℝ
  | _, 0 => fun x => if x ≤ a then 1 else 0
  | j, n+1 => sweep (b / ((j:ℝ)+1)) (profile b a (j+1) n)

variable {b : ℝ} (hb : 0 < b) (a : ℝ)

include hb

theorem profile_anti (j n : ℕ) : Antitone (profile b a j n) := by
  induction n generalizing j with
  | zero =>
    intro x y h
    simp only [profile]
    split_ifs <;> norm_num
    linarith
  | succ n ih =>
    rw [profile]
    exact sweep_anti (by positivity) (ih _)

theorem profile_left (j n : ℕ) {x : ℝ} (hx : x ≤ a) : profile b a j n x = 1 := by
  induction n generalizing j x with
  | zero => simp [profile, hx]
  | succ n ih =>
    rw [profile]
    exact sweep_const (by positivity) (fun _ ht => ih _ (le_trans ht.2.le hx))

omit hb in
theorem harmonic_step (j n : ℕ) :
    harmonic (j+(n+1)) - harmonic j =
      (harmonic (j+1+n) - harmonic (j+1)) + 1 / ((j:ℝ) + 1) := by
  rw [show j+(n+1) = j+1+n by omega, harmonic, harmonic, harmonic, sum_range_succ _ j]
  ring

theorem profile_strict (j n : ℕ) {x : ℝ}
    (hx : a + b * (harmonic (j+n) - harmonic j) < x) : profile b a j n x = 0 := by
  induction n generalizing j x with
  | zero =>
    simp only [add_zero, sub_self, mul_zero] at hx
    simp [profile, hx.not_ge]
  | succ n ih =>
    rw [profile]
    apply sweep_const (by positivity)
    intro t ht
    rw [harmonic_step, mul_add, mul_one_div] at hx
    exact ih (j+1) (by linarith [ht.1])

theorem profile_right (j n : ℕ) (hn : 1 ≤ n) {x : ℝ}
    (hx : a + b * (harmonic (j+n) - harmonic j) ≤ x) : profile b a j n x = 0 := by
  obtain _ | n := n
  · omega
  rw [profile]
  apply sweep_const (by positivity)
  intro t ht
  rw [harmonic_step, mul_add, mul_one_div] at hx
  exact profile_strict hb a (j+1) n (by linarith [ht.1])

theorem profile_bound (j n : ℕ) (x : ℝ) : |profile b a j n x| ≤ 1 := by
  induction n generalizing j x with
  | zero => simp [profile]; split <;> simp
  | succ n ih =>
    rw [profile]
    exact sweep_le (by positivity) (ih _) _

theorem profile_mixed {ι : Type*} (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (j n : ℕ) (J : Finset ι) (hj : J.card ≤ n) (x : ℝ) :
    |diff (profile b a j n) c J x| ≤
      (2/b)^J.card * (j+1).ascFactorial J.card * ∏ i ∈ J, c i := by
  classical
  induction J using Finset.induction_on generalizing j n x with
  | empty => simpa using profile_bound hb a j n x
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hj
    obtain _ | n := n
    · omega
    have ha := profile_anti hb a (j+1) n
    rw [profile, diff_insert _ _ hi, diff_sweep ha]
    refine (sweep_diff (by positivity) (integrates_diff ha _ _)
      (ih (j+1) n (Nat.le_of_succ_le_succ hj)) _ (hc i)).trans_eq ?_
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ,
      show (j+1).ascFactorial (s.card+1) = (j+1) * (j+1+1).ascFactorial s.card by
        rw [Nat.ascFactorial_eq_prod_range, prod_range_succ', Nat.ascFactorial_eq_prod_range]
        simp [add_comm, add_left_comm, mul_comm]]
    push_cast
    field_simp

omit hb in
/-- The actual function used in both the arithmetic and product arguments. -/
def kernel (r : ℕ) (δ : ℝ) := profile (δ / harmonic r) (1-δ) 0 r

omit hb in
theorem kernel_left {r : ℕ} (hr : 1 ≤ r) {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 1-δ) :
    kernel r δ x = 1 :=
  profile_left (div_pos hδ (harmonic_pos hr)) _ _ _ hx

omit hb in
theorem kernel_right {r : ℕ} (hr : 1 ≤ r) {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    kernel r δ x = 0 := by
  apply profile_right (div_pos hδ (harmonic_pos hr)) _ _ _ hr
  simpa only [zero_add, show harmonic 0 = 0 by simp [harmonic], sub_zero,
    div_mul_cancel₀ δ (harmonic_pos hr).ne', sub_add_cancel] using hx

omit hb in
theorem kernel_mixed {ι : Type*} {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (J : Finset ι) (hj : J.card ≤ r) (x : ℝ) :
    |diff (kernel r δ) c J x| ≤
      (2 * harmonic r / δ)^J.card * J.card.factorial * ∏ i ∈ J, c i := by
  simpa only [kernel, zero_add, Nat.one_ascFactorial, div_div_eq_mul_div] using
    profile_mixed (div_pos hδ (harmonic_pos hr)) (1-δ) c hc 0 r J hj x

end Cutoff
end HypercubeSieve
