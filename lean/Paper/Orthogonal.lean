module

public import Paper.Components

/-! Orthogonality, Parseval and the covariance of a coupled pair. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable (π : ∀ i, Law (α i)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {S T : Finset ι}

def Pure (S : Finset ι) (f : World α → F) :=
  ∀ A x, project π A f x = if S ⊆ A then f x else 0

theorem pure_part (f : World α → F) (S : Finset ι) : Pure π S (part π f S) :=
  fun A => project_part π A f S

variable {π} {f g : World α → F}

theorem Pure.reads (h : Pure π S f) : Reads S f := by
  have he : project π S f = f := funext fun x => by simp [h S]
  rw [← he]
  exact project_reads _ _ _

theorem Pure.zero : Pure π S (fun _ => (0:F)) := by
  intro A x
  simp [project]

theorem Pure.scalar {t : World α → ℝ} (h : Pure π S t) (v : F) :
    Pure π S (fun x => t x • v) := by
  intro A x
  rw [project_scale, h]
  split <;> simp

theorem Pure.inner (h : Pure π S f) (v : F) : Pure π S (fun x => ⟪v, f x⟫) := by
  intro A x
  rw [project, Law.right, show ((law π).mean fun y => f (mix A x y)) =
    _ from h A x]
  split <;> simp

theorem Pure.orthogonal (hf : Pure π S f) (hg : Pure π T g) (h : S ≠ T) :
    ((law π).mean fun x => ⟪f x,g x⟫) = 0 := by
  by_cases ha : T ⊆ S
  · have hb : ¬ S ⊆ T := fun hb => h (Subset.antisymm hb ha)
    have he := adjoint π T f g
    simp only [hf T, hg T, ite_eq_right hb, subset_refl, ↓reduceIte,
      inner_zero_left, Law.const] at he
    exact he.symm
  · have he := adjoint π S f g
    simp only [hf S, hg S, ite_eq_right ha, subset_refl, ↓reduceIte,
      inner_zero_right, Law.const] at he
    exact he

def energy (π : ∀ i, Law (α i)) (f : World α → F) (S : Finset ι) :=
  (law π).mean fun x => ‖part π f S x‖^2

theorem energy_nonneg (π : ∀ i, Law (α i)) (f : World α → F) (S : Finset ι) :
    0 ≤ energy π f S :=
  (show 0 = (law π).mean (fun _ => (0:ℝ)) by simp).trans_le
    ((law π).mono fun _ => sq_nonneg _)

variable (π) (f)

theorem diag (S : Finset ι) :
    ((law π).mean fun x => ⟪f x,part π f S x⟫) = energy π f S := by
  have he : (fun x => ⟪f x,part π f S x⟫) =
      fun x => ∑ T, ⟪part π f T x, part π f S x⟫ := by
    funext x
    rw [← sum_inner, full]
  rw [he, Law.sums, Fintype.sum_eq_single S]
  · simp [energy]
  · exact fun T h => (pure_part π f T).orthogonal (pure_part π f S) h

theorem coupled (A : Finset ι) :
    ((law π).mean fun x => (law π).mean fun y => ⟪f x, f (mix A x y)⟫) =
      ∑ S ∈ A.powerset, energy π f S := by
  have h (x : World α) : ((law π).mean fun y => ⟪f x, f (mix A x y)⟫) =
      ∑ S ∈ A.powerset, ⟪f x,part π f S x⟫ := by
    rw [Law.right, ← inner_sum, parts]
    rfl
  simp_rw [h, Law.sums, diag]

theorem parseval (V : Finset ι → World α → F) (hv : ∀ S, Pure π S (V S)) :
    ((law π).mean fun x => ‖∑ S, V S x‖^2) =
      ∑ S, (law π).mean fun x => ‖V S x‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, Law.sums]
  refine sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_eq_single S]
  exact fun T ht => (hv T).orthogonal (hv S) ht

end HypercubeSieve.Product
