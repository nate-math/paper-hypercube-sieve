module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Ring

/-! Normalized, vector-valued Fourier series on a finite cyclic group. -/

@[expose] public section
noncomputable section

open Finset ZMod
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace HypercubeSieve.Cyclic

variable {M : ℕ} [NeZero M]

/-- Character at the frequency k/M. -/
def wave (k x : ZMod M) : ℂ := stdAddChar (k*x)

@[simp] theorem wave_zero (k : ZMod M) : wave k 0 = 1 := by
  simp [wave, AddChar.map_zero_eq_one]

@[simp] theorem zero_wave (x : ZMod M) : wave 0 x = 1 := by
  simp [wave, AddChar.map_zero_eq_one]

theorem wave_swap (x y : ZMod M) : wave x y = wave y x := by rw [wave, wave, mul_comm]

@[simp] theorem wave_norm (k x : ZMod M) : ‖wave k x‖ = 1 :=
  AddChar.norm_apply _ _

theorem wave_add (k x y : ZMod M) : wave k (x+y) = wave k x * wave k y := by
  rw [wave, mul_add, AddChar.map_add_eq_mul]; rfl

theorem add_wave (k l x : ZMod M) : wave (k+l) x = wave k x * wave l x := by
  rw [wave, add_mul, AddChar.map_add_eq_mul]; rfl

theorem wave_neg (k x : ZMod M) : wave k (-x) = conj (wave k x) := by
  rw [wave, mul_neg, AddChar.map_neg_eq_conj]; rfl

theorem neg_wave (k x : ZMod M) : wave (-k) x = conj (wave k x) := by
  rw [wave, neg_mul, AddChar.map_neg_eq_conj]; rfl

theorem wave_mul (k x y : ZMod M) : wave k (x*y) = wave (k*x) y := by
  rw [wave, wave, mul_assoc]

theorem wave_one_iff (k x : ZMod M) : wave k x = 1 ↔ k*x = 0 := by
  rw [wave, ← (stdAddChar (N := M)).map_zero_eq_one, injective_stdAddChar.eq_iff]

theorem wave_sum (k : ZMod M) :
    ∑ x, wave k x = if k = 0 then (M:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M h)

theorem wave_mean (k : ZMod M) :
    𝔼 x, wave k x = if k = 0 then (1:ℂ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card, wave_sum, ZMod.card]
  split_ifs <;> simp [NeZero.ne M]

section Series

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def synth (a : ZMod M → E) (x : ZMod M) : E := ∑ k, wave k x • a k

def coef (f : ZMod M → E) (k : ZMod M) : E :=
  (M:ℂ)⁻¹ • ∑ x, wave k (-x) • f x

theorem inversion (f : ZMod M → E) : synth (coef f) = f := by
  funext x
  have hs (y : ZMod M) :
      ∑ k, wave k (x + -y) = if y = x then (M:ℂ) else 0 := by
    simp_rw [wave_swap _ (x + -y)]
    simp only [wave_sum, ← sub_eq_add_neg, sub_eq_zero, eq_comm (a := x)]
  simp only [synth, coef, smul_comm (wave _ _) ((M:ℂ)⁻¹), ← smul_sum]
  simp only [smul_sum, ← mul_smul, ← wave_add]
  rw [sum_comm]
  simp only [← sum_smul, ← mul_sum, hs, mul_ite, mul_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  rw [inv_mul_cancel₀ (NeZero.ne (M:ℂ)), one_smul]

theorem coef_synth (a : ZMod M → E) : coef (synth a) = a := by
  funext k
  have h (j : ZMod M) (x : ZMod M) : wave k (-x) * wave j x = wave (j-k) x := by
    rw [sub_eq_add_neg, add_wave, neg_wave, wave_neg, mul_comm]
  simp only [coef, synth, smul_sum, ← mul_smul, h]
  rw [sum_comm]
  simp only [← sum_smul, ← mul_sum, wave_sum, sub_eq_zero, mul_ite, mul_zero, ite_smul, zero_smul, sum_ite_eq',
    mem_univ, ite_true]
  rw [inv_mul_cancel₀ (NeZero.ne (M:ℂ)), one_smul]

theorem coef_zero (f : ZMod M → E) : coef f 0 = (M:ℂ)⁻¹ • ∑ x, f x := by
  simp [coef]

theorem coef_mean (f : ZMod M → ℂ) : coef f 0 = 𝔼 x, f x := by
  rw [coef_zero, Fintype.expect_eq_sum_div_card, ZMod.card, smul_eq_mul, div_eq_inv_mul]

theorem coef_add (f g : ZMod M → E) (k : ZMod M) :
    coef (fun x => f x + g x) k = coef f k + coef g k := by
  simp only [coef, smul_add, sum_add_distrib]

theorem coef_sub (f g : ZMod M → E) (k : ZMod M) :
    coef (fun x => f x - g x) k = coef f k - coef g k := by
  simp only [coef, smul_sub, sum_sub_distrib]

theorem coef_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod M → E) (k : ZMod M) :
    coef (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, coef (f i) k := by
  simp only [coef, smul_sum]
  rw [sum_comm]

theorem coef_scale (a : ℂ) (f : ZMod M → E) (k : ZMod M) :
    coef (fun x => a • f x) k = a • coef f k := by
  unfold coef
  rw [smul_comm a]
  congr 1
  rw [smul_sum]
  simp_rw [smul_comm a (wave _ _)]

theorem coef_shift (f : ZMod M → E) (h k : ZMod M) :
    coef (fun x => f (x+h)) k = wave k h • coef f k := by
  unfold coef
  rw [smul_comm (wave k h)]
  congr 1
  rw [smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun x => ?_
  change wave k (-x) • f (x+h) = wave k h • wave k (-(x+h)) • f (x+h)
  rw [← mul_smul, ← wave_add, show h + -(x+h) = -x by abel]

end Series

section Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem synth_inner (a b : ZMod M → E) (x : ZMod M) :
    ⟪synth a x, synth b x⟫_ℂ =
      ∑ k, ∑ j, wave (j-k) x * ⟪a k, b j⟫_ℂ := by
  unfold synth
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right,
    sub_eq_add_neg, add_wave, neg_wave, mul_assoc]

theorem mean_inner (a b : ZMod M → E) :
    𝔼 x, ⟪synth a x, synth b x⟫_ℂ = ∑ k, ⟪a k, b k⟫_ℂ := by
  simp_rw [synth_inner, expect_sum_comm, ← expect_mul, wave_mean]
  simp [sub_eq_zero, ite_mul]

theorem ofReal_mean {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ((𝔼 x, f x : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem norm_sq_complex (x : E) : ((‖x‖^2 : ℝ) : ℂ) = ⟪x,x⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem energy (a : ZMod M → E) : 𝔼 x, ‖synth a x‖^2 = ∑ k, ‖a k‖^2 := by
  apply Complex.ofReal_injective
  rw [ofReal_mean, Complex.ofReal_sum]
  simp_rw [norm_sq_complex]
  exact mean_inner a a

theorem parseval (f : ZMod M → E) : 𝔼 x, ‖f x‖^2 = ∑ k, ‖coef f k‖^2 := by
  simpa only [inversion] using energy (coef f)

end Energy

end HypercubeSieve.Cyclic
