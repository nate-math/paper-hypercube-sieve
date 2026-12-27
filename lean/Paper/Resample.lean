module

public import Paper.Law

/-!
# Keeping coordinates and averaging the rest

The independence calculation is an involution on two samples. It works
for arbitrary finite alphabets with unrelated letter probabilities.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable (π : ∀ i, Law (α i)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


abbrev World {ι : Type*} (α : ι → Type*) := (i : ι) → α i

def law : Law (World α) where
  mass x := ∏ i, (π i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (π i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (π i).mass)]
    simp [Law.total]

def mix (A : Finset ι) (x y : World α) : World α := fun i =>
  if i ∈ A then x i else y i

omit [Fintype ι] [∀ i, Fintype (α i)] in
theorem mix_twice (A : Finset ι) (x y : World α) :
    mix A (mix A x y) (mix A y x) = x := by
  ext i
  by_cases h : i ∈ A <;> simp [mix,h]

def exchange (A : Finset ι) : Equiv.Perm (World α × World α) :=
  (show Function.Involutive (fun p : World α × World α =>
    (mix A p.1 p.2, mix A p.2 p.1)) from fun ⟨_,_⟩ => Prod.ext
      (mix_twice _ _ _) (mix_twice _ _ _)).toPerm _

theorem swap (A : Finset ι) (f : World α → World α → E) :
    ((law π).mean fun x => (law π).mean fun y => f (mix A x y) (mix A y x)) =
      (law π).mean fun x => (law π).mean fun y => f x y := by
  refine (law π).change_pair (exchange A) ?_ f
  intro x y
  change (∏ i, (π i).mass (mix A x y i)) * (∏ i, (π i).mass (mix A y x i)) = _
  simp only [law, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [mix,h,mul_comm]

theorem mixed (A : Finset ι) (f : World α → E) :
    ((law π).mean fun x => (law π).mean fun y => f (mix A x y)) = (law π).mean f := by
  simpa using swap π A (fun x _ => f x)

def Reads {F : Type*} (A : Finset ι) (f : World α → F) :=
  ∀ x y : World α, (∀ i ∈ A, x i = y i) → f x = f y

def project (A : Finset ι) (f : World α → E) (x : World α) : E :=
  (law π).mean fun y => f (mix A x y)

theorem project_reads (A : Finset ι) (f : World α → E) :
    Reads A (project π A f) := by
  intro x y h
  refine (law π).congr fun z => congrArg f ?_
  funext i
  by_cases hi : i ∈ A <;> simp [mix,hi,h]

theorem project_fix {A : Finset ι} {f : World α → E} (h : Reads A f) :
    project π A f = f := by
  funext x
  have he : (fun y => f (mix A x y)) = fun _ : World α => f x :=
    funext fun _ => h _ _ (fun i hi => by simp [mix,hi])
  rw [project,he,Law.const]

@[simp] theorem project_all (f : World α → E) : project π univ f = f :=
  project_fix π (fun _ _ h => congrArg f (funext fun i => h i (mem_univ i)))

theorem project_twice (A B : Finset ι) (f : World α → E) :
    project π A (project π B f) = project π (A ∩ B) f := by
  funext x
  rw [project,project,← mixed π B (fun y => f (mix (A ∩ B) x y))]
  refine (law π).congr fun y => ?_
  rw [project]
  refine (law π).congr fun z => congrArg f ?_
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [mix, ha,hb]

theorem project_sum {κ : Type*} (A : Finset ι) (S : Finset κ) (f : κ → World α → E) :
    project π A (fun x => ∑ j ∈ S, f j x) = fun x => ∑ j ∈ S, project π A (f j) x := by
  funext x
  simp [project,Law.sums]

theorem project_sub (A : Finset ι) (f g : World α → E) :
    project π A (fun x => f x - g x) = fun x => project π A f x - project π A g x := by
  funext x
  simp [project,Law.sub]

theorem project_scale (A : Finset ι) (f : World α → ℝ) (v : E) (x : World α) :
    project π A (fun z => f z • v) x = project π A f x • v := by
  simp only [project, Law.mean, smul_eq_mul, sum_smul, mul_smul]

theorem adjoint {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : Finset ι) (f g : World α → F) :
    ((law π).mean fun x => ⟪project π A f x,g x⟫) =
      (law π).mean fun x => ⟪f x,project π A g x⟫ := by
  simp only [project, ← Law.left, ← Law.right]
  rw [← swap π A (fun x y => ⟪f x,g (mix A x y)⟫)]
  simp only [mix_twice]

end HypercubeSieve.Product
