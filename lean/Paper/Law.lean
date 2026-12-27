module

public import Paper.Comparison
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Averages in finite probability spaces

All probabilities are real numbers. We allow letters of probability
zero, since the constructed sandwiches are pointwise on the whole space.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace HypercubeSieve

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law
variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ : Law Ω)

def mean (f : Ω → E) : E := ∑ x, μ.mass x • f x

theorem mean_real (f : Ω → ℝ) : μ.mean f = ∑ x, μ.mass x * f x := by
  simp [mean]

@[simp] theorem const (c : E) : (μ.mean fun _ => c) = c := by
  rw [mean, ← sum_smul, μ.total, one_smul]

theorem congr {f g : Ω → E} (h : ∀ x, f x = g x) : μ.mean f = μ.mean g :=
  congrArg _ (funext h)

theorem mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem add (f g : Ω → E) : μ.mean (fun x => f x + g x) = μ.mean f + μ.mean g := by
  simp [mean, smul_add, sum_add_distrib]

theorem sub (f g : Ω → E) : μ.mean (fun x => f x - g x) = μ.mean f - μ.mean g := by
  simp [mean, smul_sub, sum_sub_distrib]

theorem scale (a : ℝ) (f : Ω → E) : μ.mean (fun x => a • f x) = a • μ.mean f := by
  rw [mean, mean, smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

theorem mul (a : ℝ) (f : Ω → ℝ) : μ.mean (fun x => a * f x) = a * μ.mean f :=
  μ.scale a f

theorem sums {ι : Type*} (S : Finset ι) (f : Ω → ι → E) :
    μ.mean (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, μ.mean fun x => f x i := by
  simp only [mean, smul_sum]
  exact sum_comm

theorem mean_comm {Ω' : Type*} [Fintype Ω'] (ν : Law Ω') (f : Ω → Ω' → E) :
    (μ.mean fun x => ν.mean (f x)) = ν.mean (fun y => μ.mean fun x => f x y) := by
  simp only [mean, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem pair_real (f : Ω → Ω → ℝ) :
    (μ.mean fun x => μ.mean fun y => f x y) =
      ∑ xy : Ω × Ω, (μ.mass xy.1 * μ.mass xy.2) * f xy.1 xy.2 := by
  simp only [mean_real, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem change_pair (e : Equiv.Perm (Ω × Ω))
    (h : ∀ x y, μ.mass (e (x,y)).1 * μ.mass (e (x,y)).2 = μ.mass x * μ.mass y)
    (f : Ω → Ω → E) :
    (μ.mean fun x => μ.mean fun y => f (e (x,y)).1 (e (x,y)).2) =
      μ.mean fun x => μ.mean fun y => f x y := by
  have hp (g : Ω → Ω → E) :
      (μ.mean fun x => μ.mean fun y => g x y) =
        ∑ xy : Ω × Ω, (μ.mass xy.1 * μ.mass xy.2) • g xy.1 xy.2 := by
    simp only [mean, Fintype.sum_prod_type, smul_sum, mul_smul]
  rw [hp, hp]
  exact Fintype.sum_equiv e _ _ fun ⟨x,y⟩ => by rw [h]

section Inner
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem left (y : F) (f : Ω → F) :
    (μ.mean fun x => ⟪f x,y⟫) = ⟪μ.mean f,y⟫ := by
  simp [mean, sum_inner, real_inner_smul_left]

theorem right (y : F) (f : Ω → F) :
    (μ.mean fun x => ⟪y,f x⟫) = ⟪y,μ.mean f⟫ := by
  simp [mean, inner_sum, inner_smul_right]

end Inner
end Law
end HypercubeSieve
