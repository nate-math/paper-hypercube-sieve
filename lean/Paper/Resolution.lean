module

public import Paper.PrimeCutoff
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A common Hilbert space for all progressions

The scalar multipliers are real. We place the factors in a complex
Euclidean space so their Fourier coefficients have the same type.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace HypercubeSieve

variable {M : ℕ} {Y Q δ L T B : ℝ} {r : ℕ} {s : System M}

/-- A factorization on the actual character group. The cutoff in a row
is a function of the order after restriction to that progression. -/
structure Resolution (s : System M) (L T B : ℝ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  row : ℕ → E
  col : ZMod M → E
  mask : ℕ → ℕ → ℝ
  unit : ∀ j ≤ s.m, ‖row j‖ ≤ 1
  miss : row s.m = 0
  size : ∀ k, ‖col k‖ ≤ B
  high : ∀ k : ZMod M, T < (addOrderOf k:ℝ) → col k = 0
  low : ∀ j < s.m, ∀ k : ZMod M, (addOrderOf k:ℝ) ≤ L →
    mask j (addOrderOf (s.q j • k)) = 1
  factor : ∀ j < s.m, ∀ k : ZMod M,
    ⟪row j, col k⟫_ℂ = (mask j (addOrderOf (s.q j • k)) : ℂ)

namespace Resolution

section Vector

variable {ι : Type*} [Fintype ι]

def vec (f : ι → ℝ) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => (f i : ℂ)

theorem vec_norm (f : ι → ℝ) : ‖vec f‖^2 = ∑ i, (f i)^2 := by
  simp [vec, EuclideanSpace.norm_sq_eq, Complex.norm_real, Real.norm_eq_abs]

theorem vec_inner (f g : ι → ℝ) : ⟪vec f, vec g⟫_ℂ = ((∑ i, f i * g i : ℝ) : ℂ) := by
  simp [vec, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

omit [Fintype ι] in
@[simp] theorem vec_zero : vec (0 : ι → ℝ) = 0 := by
  ext i
  simp [vec]

theorem vec_small {f : ι → ℝ} (hf : ∑ i, (f i)^2 ≤ 2) : ‖vec f‖ ≤ Real.sqrt 2 := by
  exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr (by rwa [vec_norm])

end Vector

variable [NeZero M]

/-- Explicit normalized factors, with column norm at most two. -/
def smooth (s : System M) (hY : 1 < Y) (hy : s.bounded Y) (hr : s.rankBound r)
    (hQ : 1 < Q) (hn : Cutoff.Narrow r δ (Real.log Y / Real.log Q)) :
    Resolution s (Q ^ (1-δ)) (Y*Q) 2 (EuclideanSpace ℂ (Finset (Level M))) where
  row j := if j < s.m then (Real.sqrt 2 : ℂ)⁻¹ • vec (Level.v M Y Q (s.q j)) else 0
  col k := (Real.sqrt 2 : ℂ) • vec (Level.w r δ Y Q k)
  mask _ d := Cutoff.kernel r δ (Real.log d / Real.log Q)
  unit := by
    intro j _
    split
    · next hj =>
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          inv_mul_le_iff₀ (by positivity), mul_one]
        exact vec_small (Level.row_norm hY hQ (s.dvd j hj) (hy j hj))
    · simp
  miss := by simp
  size := by
    intro k
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (vec_small (Level.column_norm hQ hn k))
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by norm_num))
  high := by
    intro k h
    rw [Level.column_vanish hY hQ k h, vec_zero, smul_zero]
  low := by
    intro j _ k hk
    exact Level.kernel_low hQ hn.rank hn.width _ k hk
  factor := by
    intro j hj k
    rw [ite_eq_left hj, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0)), one_mul, vec_inner,
      Level.progression_factor hQ hn (s.dvd j hj) (hy j hj) (hr j hj)]

/-- All conditions in one statement with the harmonic scale explicit. -/
theorem smooth_exists (s : System M) (hY : 1 < Y) (hy : s.bounded Y)
    (hr : 1 ≤ r) (hs : s.rankBound r) (hQ : 1 < Q) (hδ : 0 < δ) (hd : δ ≤ 1)
    (h : 32 * (harmonic r)^2 * (Real.log Y / Real.log Q) ≤ δ^2) :
    Nonempty (Resolution s (Q ^ (1-δ)) (Y*Q) 2 (EuclideanSpace ℂ (Finset (Level M)))) :=
  ⟨smooth s hY hy hs hQ (Cutoff.narrow_of_harmonic hr hδ hd
    (div_pos (Real.log_pos hY) (Real.log_pos hQ)) h)⟩

end Resolution
end HypercubeSieve
