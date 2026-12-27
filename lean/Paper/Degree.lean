module

public import Paper.Resample

/-!
# Degree on arbitrary alphabets

A polynomial of degree at most k is a sum of functions each reading
at most k variables. This definition has the same meaning on every
letter of the space, including a letter of mass zero.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*}
variable {E F G : Type*} [AddCommMonoid E] [AddCommMonoid F] [AddCommMonoid G]
variable {k l : ℕ}

/-- Closure under sums of functions of at most k coordinates. -/
inductive Degree (k : ℕ) : (World α → E) → Prop where
  | term {S : Finset ι} {f : World α → E} (hc : S.card ≤ k) (h : Reads S f) : Degree k f
  | add {f g : World α → E} (hf : Degree k f) (hg : Degree k g) : Degree k (fun x => f x + g x)

namespace Degree
variable {f g : World α → E}

theorem const (v : E) : Degree k (fun _ : World α => v) :=
  term (S := ∅) (by simp) (fun _ _ _ => rfl)

theorem mono (hf : Degree k f) (hk : k ≤ l) : Degree l f := by
  induction hf with
  | term hc h => exact term (hc.trans hk) h
  | add _ _ h h' => exact add h h'

theorem sums {κ : Type*} (A : Finset κ) (V : κ → World α → E)
    (h : ∀ i ∈ A, Degree k (V i)) : Degree k (fun x => ∑ i ∈ A, V i x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (const (α := α) (k := k) (0:E))
  | @insert a A ha ih =>
    simp only [sum_insert ha]
    exact add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem map (u : E → F) (hu : ∀ a b, u (a+b) = u a + u b) (hf : Degree k f) :
    Degree k (fun x => u (f x)) := by
  induction hf with
  | term hc h => exact term hc fun x y he => congrArg u (h x y he)
  | add _ _ h h' => simp only [hu]; exact add h h'

theorem pair [DecidableEq ι] {v : World α → F} (u : E → F → G)
    (hu : ∀ a b c, u (a+b) c = u a c + u b c)
    (hu' : ∀ a b c, u a (b+c) = u a b + u a c)
    (hf : Degree k f) (hv : Degree l v) : Degree (k+l) (fun x => u (f x) (v x)) := by
  induction hf with
  | @term S f hc h =>
    induction hv with
    | @term T v hc' h' =>
      refine term ((card_union_le S T).trans (Nat.add_le_add hc hc')) fun x y he => ?_
      exact congrArg₂ u (h x y fun i hi => he i (mem_union_left _ hi))
        (h' x y fun i hi => he i (mem_union_right _ hi))
    | add _ _ ha hb => simp only [hu']; exact add ha hb
  | add _ _ ha hb => simp only [hu]; exact add ha hb

theorem sub {H : Type*} [AddCommGroup H] {a b : World α → H}
    (ha : Degree k a) (hb : Degree k b) : Degree k (fun x => a x - b x) := by
  simp only [sub_eq_add_neg]
  exact add ha (hb.map (fun t => -t) neg_add)

theorem scale (c : ℝ) {a : World α → ℝ} (ha : Degree k a) :
    Degree k (fun x => c * a x) := ha.map (c * ·) (mul_add c)

theorem sq [DecidableEq ι] {a : World α → ℝ} (ha : Degree k a) :
    Degree (k+k) (fun x => (a x)^2) := by
  simp only [pow_two]
  exact pair (· * ·) add_mul mul_add ha ha

theorem norm_sq [DecidableEq ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : World α → H} (ha : Degree k a) : Degree (k+k) (fun x => ‖a x‖^2) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact pair (inner ℝ) inner_add_left inner_add_right ha ha

end Degree

variable [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]

/-- Agreement on every marginal of order at most k, tested against all
real functions of the selected coordinates. -/
def Matches (k : ℕ) (μ ν : Law (World α)) :=
  ∀ S : Finset ι, S.card ≤ k → ∀ f : World α → ℝ, Reads S f → μ.mean f = ν.mean f

theorem Matches.poly {μ ν : Law (World α)} (h : Matches k μ ν)
    {f : World α → ℝ} (hf : Degree k f) : μ.mean f = ν.mean f := by
  induction hf with
  | term hc h' => exact h _ hc _ h'
  | add _ _ ha hb => rw [Law.add,Law.add,ha,hb]

structure Sandwich (k : ℕ) (ν : Law (World α)) (f : World α → ℝ) (ε : ℝ)
    (a b : World α → ℝ) : Prop where
  lower : Degree k a
  upper : Degree k b
  minor : ∀ x, a x ≤ f x
  major : ∀ x, f x ≤ b x
  gap : ν.mean (fun x => b x - a x) ≤ ε

theorem Sandwich.compare {μ ν : Law (World α)} {f a b : World α → ℝ} {ε : ℝ}
    (h : Sandwich k ν f ε a b) (hm : Matches k μ ν) :
    |μ.mean f - ν.mean f| ≤ ε := by
  have ha := (hm.poly h.lower).symm.trans_le (μ.mono h.minor)
  have hb := (μ.mono h.major).trans_eq (hm.poly h.upper)
  have hg := h.gap
  rw [Law.sub] at hg
  rw [abs_le]
  constructor <;> linarith [ν.mono h.minor, ν.mono h.major]

end HypercubeSieve.Product
