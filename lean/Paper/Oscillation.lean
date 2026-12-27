module

public import Paper.Finite

/-! A nonconstant Fourier coefficient forces defects of both signs. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

namespace HypercubeSieve

open Cyclic Spacing

variable {M X : ℕ} [NeZero M] {k : ZMod M}

theorem coef_mass (f : ZMod M → ℝ) (hf : ∀ x, 0 ≤ f x) (k : ZMod M) :
    ‖coef (embed f) k‖ ≤ 𝔼 x, f x := by
  rw [coef, norm_smul, norm_inv, Complex.norm_natCast, Fintype.expect_eq_sum_div_card,
    ZMod.card, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  exact sum_le_sum fun x _ => by simp [embed, Complex.norm_real, Real.norm_of_nonneg (hf x)]

/-- Subtract the minimum or subtract from the maximum to get a
nonnegative function with the same Fourier magnitude. -/
theorem oscillation (f : ZMod M → ℝ) (hk : k ≠ 0) :
    ∃ a b : ZMod M, ‖coef (embed f) k‖ ≤ f a - 𝔼 x, f x ∧
      ‖coef (embed f) k‖ ≤ (𝔼 x, f x) - f b := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_min_image univ f univ_nonempty
  have hu := coef_mass (fun x => f a - f x) (fun x => sub_nonneg.mpr (ha x (mem_univ _))) k
  have hl := coef_mass (fun x => f x - f b) (fun x => sub_nonneg.mpr (hb x (mem_univ _))) k
  rw [expect_sub_distrib, Fintype.expect_const,
    show embed (fun x => f a - f x) = (fun x => (f a:ℂ) - embed f x) by ext; simp [embed],
    coef_sub, coef_const, ite_eq_right hk.symm, zero_sub, norm_neg] at hu
  rw [expect_sub_distrib, Fintype.expect_const,
    show embed (fun x => f x - f b) = (fun x => embed f x - (f b:ℂ)) by ext; simp [embed],
    coef_sub, coef_const, ite_eq_right hk.symm, sub_zero] at hl
  exact ⟨a,b,hu,hl⟩

def rolling (X : ℕ) (f : ZMod M → ℝ) (a : ZMod M) := window X a f

theorem rolling_mean (hx : 0 < X) (f : ZMod M → ℝ) :
    𝔼 a, rolling X f a = 𝔼 x, f x := by
  have he (j : ℕ) : 𝔼 a, f (a+j) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addRight (j:ZMod M)) _ _ fun _ => rfl
  unfold rolling window
  rw [expect_comm]
  simp_rw [he]
  exact expect_const (show (range X).Nonempty from ⟨0,mem_range.mpr hx⟩) _

theorem rolling_coef (X : ℕ) (f : ZMod M → ℝ) (k : ZMod M) :
    coef (embed (rolling X f)) k = (geom k X / X) * coef (embed f) k := by
  have he : embed (rolling X f) =
      fun a => (X:ℂ)⁻¹ • ∑ j ∈ range X, embed f (a+j) := by
    funext a
    simp only [embed,rolling,window_div,total,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,Complex.ofReal_sum,smul_eq_mul,div_eq_inv_mul]
  rw [he, coef_scale, coef_sum _ (fun j : ℕ => fun a : ZMod M => embed f (a+j))]
  simp_rw [coef_shift,smul_eq_mul]
  rw [← sum_mul, geom, div_eq_inv_mul, mul_assoc]

theorem rolling_magnitude (X : ℕ) (f : ZMod M → ℝ) (k : ZMod M) :
    ‖coef (embed (rolling X f)) k‖ = ‖geom k X‖ / X * ‖coef (embed f) k‖ := by
  rw [rolling_coef,norm_mul,norm_div,Complex.norm_natCast]

theorem both_signs (hx : 0 < X) (f : ZMod M → ℝ) (hk : k ≠ 0) :
    ∃ a b : ZMod M, ‖geom k X‖ / X * ‖coef (embed f) k‖ ≤ window X a f - 𝔼 x, f x ∧
      ‖geom k X‖ / X * ‖coef (embed f) k‖ ≤ (𝔼 x, f x) - window X b f := by
  have h := oscillation (rolling X f) hk
  simp only [rolling_magnitude, rolling_mean hx] at h
  exact h

end HypercubeSieve
