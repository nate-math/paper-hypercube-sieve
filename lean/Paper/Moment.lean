module

public import Paper.Levels

/-!
# The first-hit moment

A test is allowed to be an arbitrary union of classes. The estimate
charges the logarithm of its modulus. The tail bound is a squared norm.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve

def K (β : ℝ) := 1 + Cube.overhead (Real.exp β)

def Good (β : ℝ) := 0 < β ∧ Cube.threshold (Real.exp β) < 1

theorem Good.one_le {β : ℝ} (hb : Good β) : 1 ≤ K β :=
  le_add_of_nonneg_right (Cube.overhead_nonneg (Real.one_le_exp hb.1.le) hb.2)

namespace System

open Cyclic

variable {M : ℕ} [NeZero M] (s : System M)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def bounded (Y : ℝ) := ∀ j < s.m, (s.q j : ℝ) ≤ Y

/-- The first-hit moment for arbitrary Hilbert-space labels of norm at most one. -/
theorem moment {Y β : ℝ} (hy : 1 < Y) (hs : s.bounded Y) (hb : Good β)
    (v : ℕ → E) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ 1) (hz : v s.m = 0) :
    ∑ k, (addOrderOf k : ℝ) ^ (β / Real.log Y) * ‖coef (v ∘ s.rank) k‖^2 ≤
      K β * s.p := by
  have ha := div_pos hb.1 (Real.log_pos hy)
  have hread : ∀ j < s.m, ∀ i ∉ Level.bits M (s.q j), (s.q j : ZMod M) ∣ Level.generator i :=
    fun j hj i hi => Nat.cast_dvd_cast ((Level.inessential (s.dvd j hj) i).mpr hi)
  have hwidth (j : ℕ) (hj : j < s.m) :
      (∏ i ∈ Level.bits M (s.q j), (1 + Level.weight (β / Real.log Y) i)) ≤
        Real.exp β := by
    rw [Level.budget (s.dvd j hj), Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (s.pos hj)) (hs j hj)) ha.le).trans_eq
        (div_mul_cancel₀ β (Real.log_pos hy).ne')
  refine le_trans (le_of_eq ?_) (cyclic_moment s v hv hz Level.generator
    (fun j => Level.bits M (s.q j)) hread (Level.weight (β / Real.log Y))
    (Level.weight_nonneg ha.le) (Real.one_le_exp hb.1.le) hb.2 hwidth)
  refine sum_congr rfl fun k _ => ?_
  rw [Level.active_order, Level.budget (order_dvd k),
    Real.rpow_def_of_pos (Nat.cast_pos.mpr (order_pos k)), mul_comm (Real.log _)]

theorem moment_scaled {Y β B : ℝ} (hy : 1 < Y) (hs : s.bounded Y)
    (hb : Good β) (hB : 0 < B)
    (v : ℕ → E) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ B) (hz : v s.m = 0) :
    ∑ k, (addOrderOf k : ℝ) ^ (β / Real.log Y) * ‖coef (v ∘ s.rank) k‖^2 ≤
      B^2 * (K β * s.p) := by
  let u (j : ℕ) := (B:ℂ)⁻¹ • v j
  have hu (j : ℕ) (hj : j ≤ s.m) : ‖u j‖ ≤ 1 := by
    rw [show u j = _ from rfl, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB.le,
      inv_mul_le_iff₀ hB, mul_one]
    exact hv j hj
  have hzu : u s.m = 0 := by simp [u, hz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (s.moment hy hs hb u hu hzu) (sq_nonneg B))
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he : v ∘ s.rank = fun x => (B:ℂ) • (u ∘ s.rank) x := by
    funext x
    simp [u, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hB.ne')]
  rw [he, coef_scale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
  ring

/-- Squared Fourier tail on any set of frequencies of order at least D. -/
theorem tail {Y β B D : ℝ} (hy : 1 < Y) (hs : s.bounded Y) (hb : Good β)
    (hB : 0 < B) (v : ℕ → E) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ B) (hz : v s.m = 0)
    (A : Finset (ZMod M)) (hD : 0 < D) (hA : ∀ k ∈ A, D ≤ (addOrderOf k : ℝ)) :
    ∑ k ∈ A, ‖coef (v ∘ s.rank) k‖^2 ≤
      (B^2 * (K β * s.p)) / D ^ (β / Real.log Y) := by
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
  have ha := (div_pos hb.1 (Real.log_pos hy)).le
  refine le_trans ?_ (s.moment_scaled hy hs hb hB v hv hz)
  exact (sum_le_sum (s := A) fun k hk =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD.le (hA k hk) ha) (sq_nonneg _)).trans
      (sum_le_univ_sum_of_nonneg fun _ => by positivity)

end System
end HypercubeSieve
