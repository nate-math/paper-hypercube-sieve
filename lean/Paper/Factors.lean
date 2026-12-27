module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Sine estimates for the sieve obstruction and its higher harmonics. -/

@[expose] public section

open Real

namespace ProgressionSieve

/-- The normalized local Fourier magnitude for the first half of a cyclic group. -/
noncomputable def halfRatio (q : ℕ) : ℝ :=
  sin (π * ((q / 2 : ℕ) : ℝ) / q) / (q * sin (π / q))

theorem halfRatio_lower (q : ℕ) (hq : 2 ≤ q) : 1 / π ≤ halfRatio q := by
  have hp := pi_pos
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have ha : 0 < π / q := by positivity
  have hb : π / q ≤ π / 2 := div_le_div_of_nonneg_left hp.le (by norm_num) hq'
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith)
  unfold halfRatio
  rw [div_le_div_iff₀ hp (mul_pos hq0 hs), one_mul]
  rcases (show 2 * (q / 2) = q ∨ 2 * (q / 2) + 1 = q by omega) with h | h
  · have h' : 2 * ((q / 2 : ℕ) : ℝ) = q := by exact_mod_cast h
    have he : π * ((q / 2 : ℕ) : ℝ) / q = π / 2 := by
      rw [div_eq_iff hq0.ne']
      linear_combination π / 2 * h'
    rw [he, sin_pi_div_two, one_mul]
    exact (le_div_iff₀' hq0).mp (sin_le ha.le)
  · have h' : 2 * ((q / 2 : ℕ) : ℝ) + 1 = q := by exact_mod_cast h
    have he : π * ((q / 2 : ℕ) : ℝ) / q = π / 2 - π / q / 2 := by
      field_simp
      linarith
    rw [he, sin_pi_div_two_sub]
    have hc : 0 < cos (π / q / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hd : sin (π / q) = 2 * sin (π / q / 2) * cos (π / q / 2) := by
      simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using sin_two_mul (π / q / 2)
    rw [hd]
    have hx : 2 * sin (π / q / 2) ≤ π / q := by
      linarith [sin_le (show 0 ≤ π / q / 2 by positivity)]
    rw [← mul_assoc, mul_comm (cos _) π]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hq0).mp hx) hc.le

/-- A window of length X retains at least 2/π of the first harmonic. -/
theorem kernel_lower {X M : ℝ} (hx : 1 ≤ X) (hm : 2 * X ≤ M) :
    2 / π ≤ sin (π * X / M) / (X * sin (π / M)) := by
  have hp := pi_pos
  have hx' : 0 < X := by linarith
  have hm' : 0 < M := by linarith
  have ha : 0 < π / M := by positivity
  have hb : π / M < π := (div_lt_iff₀ hm').mpr (by nlinarith)
  have hc : π * X / M ≤ π / 2 := (div_le_iff₀ hm').mpr (by nlinarith)
  rw [le_div_iff₀ (mul_pos hx' (sin_pos_of_pos_of_lt_pi ha hb))]
  calc
    _ ≤ 2 / π * (X * (π / M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sin_le ha.le) hx'.le) (by positivity)
    _ = 2 / π * (π * X / M) := by ring
    _ ≤ _ := mul_le_sin (by positivity) hc

/-- At frequencies up to half the local modulus, a geometric sum with
any cutoff has normalized magnitude at most 1/(2r). -/
theorem harmonic_upper {r q : ℝ} (hr : 0 < r) (hq : 2 * r ≤ q) (angle : ℝ) :
    |sin angle| / (q * sin (π * r / q)) ≤ 1 / (2 * r) := by
  have hp := pi_pos
  have hq' : 0 < q := by linarith
  have ht : π * r / q ≤ π / 2 := (div_le_iff₀ hq').mpr (by nlinarith)
  have hd : 2 * r ≤ q * sin (π * r / q) := by
    calc
      _ = q * (2 / π * (π * r / q)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin (by positivity) ht) hq'.le
  have h2 : 0 < 2 * r := by positivity
  rw [div_le_div_iff₀ (lt_of_lt_of_le h2 hd) h2, one_mul]
  exact (mul_le_of_le_one_left h2.le (abs_sin_le_one angle)).trans hd

end ProgressionSieve
