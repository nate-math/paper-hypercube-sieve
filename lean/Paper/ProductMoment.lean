module

public import Paper.ProductFaces
public import Paper.Moment

/-!
# A moment for unions of events in a finite product

Each test can use any part of its input alphabet. Only its set of
coordinates counts towards the width.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable (π : ∀ i, Law (α i)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]


structure Family {ι : Type*} (α : ι → Type*) where
  m : ℕ
  vars : ℕ → Finset ι
  test : ℕ → World α → Prop
  local_test : ∀ j < m, Reads (vars j) (test j)

theorem mean_expect {κ : Type*} [Fintype κ] (f : World α → κ → ℝ) :
    ((law π).mean fun x => 𝔼 y, f x y) =
      𝔼 y, (law π).mean fun x => f x y := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul, Law.mul, Law.sums]

theorem transfer (V : World α → F) (t : ℝ) :
    ((law π).mean fun x => (law π).mean fun y => ∑ J : Finset ι, (∏ _i ∈ J, t / 2) *
        (𝔼 u, ‖Cube.face (sample V x y) J u‖^2)) =
      ∑ S, (1+t)^S.card * energy π V S := by
  simp_rw [Law.sums, Law.mul, mean_expect, product_faces, Fintype.expect_const, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [← mul_assoc, ← sum_mul, Cyclic.subsets_weight (fun _ => t), prod_const]

namespace Family
variable (s : Family α)

def rank (x : World α) := firstHit s.m s.test x

def hit (x : World α) : ℝ := if s.rank x < s.m then 1 else 0

def width (w : ℕ) := ∀ j < s.m, (s.vars j).card ≤ w

def prob (π : ∀ i, Law (α i)) := (law π).mean s.hit

omit [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)] in
theorem hit_iff (x : World α) : s.hit x = 1 ↔ ∃ j < s.m, s.test j x := by
  rw [← firstHit_lt, hit, rank]
  split <;> simp_all

theorem prob_nonneg : 0 ≤ s.prob π :=
  ((law π).const 0).ge.trans ((law π).mono fun x => by unfold hit; split <;> simp)

omit [Fintype ι] [∀ i, Fintype (α i)] in
theorem sampled (x y : World α) (j : ℕ) (hj : j < s.m) (u A : Finset ι)
    (ha : Disjoint A (s.vars j)) (h : s.test j (mix u x y)) :
    s.test j (mix (u ∆ A) x y) := by
  apply (s.local_test j hj (mix u x y) _ ?_).mp h
  intro i hi
  have hn : i ∉ A := fun hh => disjoint_left.mp ha hh hi
  simp [mix, mem_symmDiff, hn]

theorem moment {w : ℕ} {β : ℝ} (hw : 1 ≤ w) (hs : s.width w) (hb : Good β)
    (v : ℕ → F) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ 1) (hz : v s.m = 0) :
    ∑ S, Real.exp (β/w * S.card) * energy π (v ∘ s.rank) S ≤
      K β * s.prob π := by
  let b := β/w
  let t := Real.exp b - 1
  have hb' : 0 ≤ b := div_nonneg hb.1.le (by positivity)
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.one_le_exp hb')
  have ht' : 1+t = Real.exp b := by unfold t; ring
  have hh (j : ℕ) (hj : j < s.m) :
      (∏ _i ∈ s.vars j, (1+t)) ≤ Real.exp β := by
    rw [prod_const, ht', ← Real.exp_nat_mul, Real.exp_le_exp, mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs j hj)) hb').trans_eq
      (div_mul_cancel₀ β (by positivity))
  have h (x y : World α) :
      (∑ J : Finset ι, (∏ _i ∈ J, t / 2) *
        (𝔼 u, ‖Cube.face (sample (v ∘ s.rank) x y) J u‖^2)) ≤
      K β * 𝔼 u, s.hit (mix u x y) :=
    Cube.weighted s.m (fun j u => s.test j (mix u x y)) s.vars (s.sampled x y)
      v hv hz (fun _ => t) (fun _ => ht) (Real.one_le_exp hb.1.le) hb.2 hh
  have hm := (law π).mono (fun x => (law π).mono (h x))
  rw [transfer] at hm
  simp_rw [Law.mul, mean_expect, mixed, Fintype.expect_const] at hm
  refine le_trans (le_of_eq ?_) hm
  refine sum_congr rfl fun S _ => ?_
  rw [ht', ← Real.exp_nat_mul, mul_comm b]

end Family
end HypercubeSieve.Product
