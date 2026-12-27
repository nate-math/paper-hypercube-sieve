module

public import Paper.Primes

/-! The number of prime factors needed at a given pair of scales. -/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Real

namespace HypercubeSieve

theorem one_le_rho {X : ℕ} {Y : ℝ} (hy : 1 < Y) (hx : Y ≤ (X:ℝ)) :
    1 ≤ rho X Y := by
  rw [rho, le_div_iff₀ (Real.log_pos hy), one_mul]
  exact Real.log_le_log (zero_lt_one.trans hy) hx

namespace Primes

variable {Y : ℝ} {X : ℕ}

def count (X : ℕ) (Y : ℝ) :=
  ⌈(Real.log X + Real.log 2) / (Real.log Y - Real.log 256)⌉₊

theorem log256 : 1 ≤ Real.log 256 ∧ Real.log 256 ≤ 6 := by
  rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow]
  push_cast
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

structure Large (Y : ℝ) : Prop where
  num : 1000 ≤ Y
  base : 101 * Real.log 256 ≤ Real.log Y
  slope : Real.log Y ≤ 0.001 * Y
  supply : 0.68 * Y ≤ (pool Y).card * Real.log Y

theorem eventually_large : ∀ᶠ Y : ℝ in atTop, Large Y := by
  filter_upwards [eventually_ge_atTop (1000:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (101 * Real.log 256)),
    Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 0.001), pool_size]
    with Y hy hb hs hp
  rw [Real.norm_eq_abs,id_eq,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Y)] at hs
  exact ⟨hy,hb,(le_abs_self _).trans hs,hp⟩

namespace Large

variable (hy : Large Y) (hx : Y ≤ (X:ℝ))
include hy

theorem one : 1 < Y := by linarith [hy.num]
theorem diff : 0 < Real.log Y - Real.log 256 := by linarith [log256.1,hy.base]

include hx

theorem product : 2 * (X:ℝ) ≤ (Y/256)^(count X Y) := by
  have hp := zero_lt_one.trans hy.one
  have hX := hp.trans_le hx
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num) hX.ne',
    Real.log_pow, Real.log_div hp.ne' (by norm_num), add_comm]
  exact (div_le_iff₀ hy.diff).mp (Nat.le_ceil _)

theorem upper :
    ((count X Y:ℝ)-1) * (Real.log Y - Real.log 256) ≤ Real.log X + Real.log 2 := by
  have h := Real.log_pos (hy.one.trans_le hx)
  have he := Nat.ceil_lt_add_one (div_nonneg
    (add_nonneg h.le (Real.log_pos (by norm_num : (1:ℝ) < 2)).le) hy.diff.le)
  rw [← le_div_iff₀ hy.diff, count]
  linarith

theorem upper' :
    (count X Y:ℝ) * Real.log Y ≤ 1.01 * (Real.log X + 1) + Real.log Y := by
  have hl : Real.log Y ≤ 1.01 * (Real.log Y - Real.log 256) := by linarith [hy.base]
  have hp : 0 < count X Y := Nat.ceil_pos.mpr (div_pos (add_pos
    (Real.log_pos (hy.one.trans_le hx)) (Real.log_pos (by norm_num))) hy.diff)
  have he := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr
    (Nat.one_le_cast.mpr hp : (1:ℝ) ≤ count X Y))
  have hi := hy.upper hx
  linarith [Real.log_two_lt_d9,log256.1,hy.base]

theorem enough (h : 1.5 * Real.log X ≤ Y) :
    (count X Y:ℝ) * Real.log Y ≤ 0.68 * Y := by
  linarith [hy.upper' hx,hy.num,hy.slope]

theorem coarse : (count X Y:ℝ) ≤ 3 * rho X Y := by
  have he := Real.log_le_log (zero_lt_one.trans hy.one) hx
  rw [rho, ← mul_div_assoc, le_div_iff₀ (Real.log_pos hy.one)]
  linarith [hy.upper' hx,hy.base,log256.1]

theorem fine : (count X Y:ℝ) ≤ rho X Y + 1 + 18 * rho X Y / Real.log Y := by
  apply (mul_le_mul_iff_left₀ (Real.log_pos hy.one)).mp
  rw [add_mul,div_mul_cancel₀ _ (Real.log_pos hy.one).ne',add_mul,rho_mul X hy.one,one_mul]
  have he := mul_le_mul_of_nonneg_left log256.2 (Nat.cast_nonneg (α := ℝ) (count X Y))
  linarith [hy.upper hx,hy.coarse hx,Real.log_two_lt_d9,log256.1]

end Large
end Primes
end HypercubeSieve
