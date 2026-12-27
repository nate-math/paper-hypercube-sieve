module

public import Paper.Residues
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Enough prime moduli near the top of the interval, using only Chebyshev estimates. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped BigOperators

namespace HypercubeSieve.Primes

variable {Y : ℝ} {k X : ℕ}

def pool (Y : ℝ) := Nat.primesLE ⌊Y⌋₊ \ Nat.primesLE ⌊Y/256⌋₊

theorem pool_mem {p : ℕ} (hp : p ∈ pool Y) :
    p.Prime ∧ Y/256 < (p:ℝ) ∧ p ≤ ⌊Y⌋₊ := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
  exact ⟨h₄,lt_of_not_ge (fun h => h₂ (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,h₄⟩)),h₃⟩

theorem theta_lower :
    ∀ᶠ Y : ℝ in atTop, 0.69 * Y ≤ Chebyshev.theta Y := by
  filter_upwards [eventually_ge_atTop (1000:ℝ),
    Chebyshev.isLittleO_psi_sub_theta_id.bound (by norm_num : (0:ℝ) < 0.001)] with Y hy he
  have hn : 7 ≤ ⌊Y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hh := Chebyshev.psi_ge_of_seven_le hn
  have heq : Chebyshev.psi ⌊Y⌋₊ = Chebyshev.psi Y := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast]
  rw [heq] at hh
  simp only [Pi.sub_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg
    (by linarith : 0 ≤ Y)] at he
  have hmul := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) ⌊Y⌋₊)
  linarith [le_trans (le_abs_self _) he,Nat.lt_floor_add_one Y]

theorem pool_size :
    ∀ᶠ Y : ℝ in atTop, 0.68 * Y ≤ (pool Y).card * Real.log Y := by
  filter_upwards [eventually_ge_atTop (1000:ℝ),theta_lower] with Y hy hh
  have h₀ : 0 ≤ Y := by linarith
  have h₁ := Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ Y/256)
  have hl : Real.log 4 < 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have ht : 0.68 * Y ≤ Chebyshev.theta Y - Chebyshev.theta (Y/256) := by
    linarith [mul_le_mul_of_nonneg_right hl.le h₀]
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
    ← sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono (by linarith : Y/256 ≤ Y)))] at ht
  refine ht.trans ?_
  calc
    _ ≤ ∑ _p ∈ pool Y, Real.log Y := sum_le_sum fun p hp =>
      Real.log_le_log (Nat.cast_pos.mpr (pool_mem hp).1.pos)
        ((Nat.cast_le.mpr (pool_mem hp).2.2).trans (Nat.floor_le h₀))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- A prime box with a prescribed number of factors. -/
theorem choose (hy : 1 < Y) (hp : 0.68 * Y ≤ (pool Y).card * Real.log Y)
    (hk : (k:ℝ) * Real.log Y ≤ 0.68 * Y) :
    ∃ d : Box, d.mods.card = k ∧ (∀ q ∈ d.mods, q ≤ ⌊Y⌋₊) ∧
      (∀ q ∈ d.mods, q.Prime) ∧ (Y/256)^k ≤ (d.M:ℝ) := by
  have hn : k ≤ (pool Y).card :=
    Nat.cast_le.mp ((mul_le_mul_iff_left₀ (Real.log_pos hy)).mp (hk.trans hp))
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq hn
  have hpr : ∀ q ∈ s, Nat.Prime q := fun _ hq => (pool_mem (hs hq)).1
  let d : Box := ⟨s,fun q hq => (hpr q hq).two_le,fun i hi j hj hne =>
    (Nat.coprime_primes (hpr i hi) (hpr j hj)).mpr hne⟩
  refine ⟨d,he,fun _ hq => (pool_mem (hs hq)).2.2,hpr,?_⟩
  change (Y/256)^k ≤ ((∏ q ∈ s, q:ℕ):ℝ)
  rw [← he, ← prod_const,Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => by have := zero_lt_one.trans hy; positivity)
    fun _ hq => (pool_mem (hs hq)).2.1.le

end HypercubeSieve.Primes
