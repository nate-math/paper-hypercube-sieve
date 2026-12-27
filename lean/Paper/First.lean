module

public import Paper.Oscillation
public import Paper.Factors

/-! First harmonic of an interval or a half-block. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Real ComplexConjugate

namespace HypercubeSieve

open Cyclic Spacing

variable {M X : ℕ} [NeZero M]

theorem first_chord (hx : X < M) :
    ‖wave (1:ZMod M) X - 1‖ = 2 * Real.sin (π * X / M) := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : π * X / M ≤ π := (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hx.le) Real.pi_pos.le)
  rw [wave_swap, chord, posn, ZMod.val_natCast_of_lt hx, ← mul_div_assoc,
    abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) he))]

theorem first_geom (hm : 1 < M) (hx : X < M) :
    ‖geom (1:ZMod M) X‖ = Real.sin (π * X / M) / Real.sin (π / M) := by
  have hp : 1 < (M:ℝ) := by exact_mod_cast hm
  have hd := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < π / M)
    (div_lt_self Real.pi_pos hp)
  have he := congrArg norm (geom_identity (1:ZMod M) X)
  rw [norm_mul, first_chord hx] at he
  have h₁ := first_chord hm
  rw [Nat.cast_one,Nat.cast_one,mul_one] at h₁
  rw [h₁] at he
  rw [eq_div_iff hd.ne']
  linarith

theorem local_lower (hm : 2 ≤ M) :
    1 / π ≤ ‖geom (1:ZMod M) (M/2)‖ / M := by
  rw [first_geom hm (by omega), div_div, mul_comm (Real.sin _)]
  exact ProgressionSieve.halfRatio_lower _ hm

theorem interval_lower (hx : 0 < X) (hm : 2 * X ≤ M) :
    2 / π ≤ ‖geom (1:ZMod M) X‖ / X := by
  rw [first_geom (by omega) (by omega), div_div, mul_comm (Real.sin _)]
  exact ProgressionSieve.kernel_lower (by exact_mod_cast hx) (by exact_mod_cast hm)

theorem obstruction (hx : 0 < X) (hm : 2 * X ≤ M) (f : ZMod M → ℝ) {B : ℝ}
    (hb : 0 ≤ B) (hf : B ≤ ‖coef (embed f) (-1)‖) :
    ∃ a b : ZMod M, 2 / π * B ≤ window X a f - 𝔼 x, f x ∧
      2 / π * B ≤ (𝔼 x, f x) - window X b f := by
  let _ := ZMod.nontrivial_iff.mpr (show M ≠ 1 by omega)
  obtain ⟨a,b,ha,hb'⟩ := both_signs hx f (neg_ne_zero.mpr one_ne_zero : (-1:ZMod M) ≠ 0)
  rw [geom_neg, Complex.norm_conj] at ha hb'
  have hd := mul_le_mul (interval_lower hx hm) hf hb (by positivity)
  exact ⟨a,b,hd.trans ha,hd.trans hb'⟩

end HypercubeSieve
