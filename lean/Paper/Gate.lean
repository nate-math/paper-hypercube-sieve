module

public import Paper.Mixtures
public import Paper.WitnessSystem

/-! A scalar threshold with transition width 1/m, implemented by unions of intersections. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

variable {M N m : ℕ} [NeZero M] {x y t z Y : ℝ} {f : ZMod M → ℝ}

theorem gate_prob (m : ℕ) (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ gate m t x ∧ gate m t x ≤ 1 := by
  exact ⟨div_nonneg (pow_nonneg hx _) (by positivity),
    div_le_one_of_le₀ (le_add_of_nonneg_left (pow_nonneg ht.le _)) (by positivity)⟩

private theorem ratio (m : ℕ) (hx : 0 ≤ x) (ht : 0 < t) (ht' : t ≤ 1)
    (hz : 0 ≤ z) (hl : x+z ≤ t) :
    x^m / (t^m+x^m) ≤ Real.exp (-(m:ℝ)*z) := by
  refine (div_le_div_of_nonneg_left (pow_nonneg hx _) (pow_pos ht _)
    (le_add_of_nonneg_right (pow_nonneg hx _))).trans ?_
  rw [← div_pow, neg_mul, ← mul_neg, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ (Real.add_one_le_exp _)
  rw [div_le_iff₀ ht]
  nlinarith

theorem gate_low (m : ℕ) (hx : 0 ≤ x) (ht : 0 < t) (ht' : t ≤ 1)
    (hz : 0 ≤ z) (hl : x + z ≤ t) :
    gate m t x ≤ Real.exp (-(m:ℝ)*z) := ratio m hx ht ht' hz hl

theorem gate_high (m : ℕ) (hx : x ≤ 1) (ht : 0 < t)
    (hz : 0 ≤ z) (hl : t + z ≤ x) :
    1 - Real.exp (-(m:ℝ)*z) ≤ gate m t x := by
  have hp : 0 < x := by linarith
  have he : 1 - gate m t x = t^m / (x^m+t^m) := by
    unfold gate
    field_simp
    ring
  linarith [ratio m ht.le hp hx hz hl]

theorem gate_one_lipschitz (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |gate 1 t x - gate 1 t y| ≤ |x-y| / t := by
  have he : gate 1 t x - gate 1 t y = t * (x-y) / ((t+x)*(t+y)) := by
    simp only [gate,pow_one]
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos ht, abs_of_pos (by positivity : 0 < (t+x)*(t+y)),
    div_le_div_iff₀ (by positivity) ht]
  nlinarith [mul_le_mul_of_nonneg_right
    (show t*t ≤ (t+x)*(t+y) from mul_le_mul (by linarith) (by linarith) ht.le (by linarith))
    (abs_nonneg (x-y))]

theorem gate_gap (ht : 0 < t) (hy : 0 ≤ y) :
    (t-y)/t/4 ≤ gate 1 t t - gate 1 t y := by
  simp only [gate,pow_one]
  field_simp
  nlinarith [sq_nonneg (t-y)]

/-- Both averages are linear. The absolute discrepancy of a mixture
is bounded by the same supremum as for deterministic unions. -/
def localMean (N : ℕ) (a : ZMod M) : (ZMod M → ℝ) →ₗ[ℝ] ℝ where
  toFun g := window N a g
  map_add' u v := by simp [window,expect_add_distrib]
  map_smul' r u := by simp [window, ← mul_expect]

def globalMean (M : ℕ) [NeZero M] : (ZMod M → ℝ) →ₗ[ℝ] ℝ where
  toFun g := 𝔼 x, g x
  map_add' u v := by simp [expect_add_distrib]
  map_smul' r u := by simp [← mul_expect]

theorem Mix.bound (hf : Mix Y f) (hy : 1 ≤ Y) (hn : 0 < N) (a : ZMod M) :
    |window N a f - 𝔼 x, f x| ≤ delta allTests N Y := by
  refine abs_sub_le_iff.mpr ⟨hf (localMean N a - globalMean M) _ ?_,
    hf (globalMean M - localMean N a) _ ?_⟩
  · exact fun u hu => (abs_sub_le_iff.mp (hu.bound hy hn a)).1
  · exact fun u hu => (abs_sub_le_iff.mp (hu.bound hy hn a)).2

end HypercubeSieve.Amplify
