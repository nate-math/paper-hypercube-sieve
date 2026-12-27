module

public import Paper.Polynomials
public import Paper.RankMoment

/-! The periodic mean of the polynomial envelope is a squared spectral tail. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators InnerProductSpace

namespace HypercubeSieve

open Cyclic

variable {M : ℕ} [NeZero M] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : System M} {L T B β Y : ℝ}

theorem parseval_real (f : ZMod M → ℝ) :
    𝔼 x, (f x)^2 = ∑ k, ‖coef (embed f) k‖^2 := by
  rw [← parseval]
  simp only [embed, Complex.norm_real, Real.norm_eq_abs, sq_abs]

def above (M : ℕ) [NeZero M] (L : ℝ) : Finset (ZMod M) :=
  univ.filter fun k => L < (addOrderOf k:ℝ)

theorem tail_mem (k : ZMod M) (h : k ∈ above M L) : L ≤ (addOrderOf k:ℝ) :=
  (mem_filter.mp h).2.le

theorem tail_sum {f g : ZMod M → ℝ} (h : ∀ k,
    f k ≤ if (addOrderOf k:ℝ) ≤ L then 0 else B^2 * g k) :
    ∑ k, f k ≤ B^2 * ∑ k ∈ above M L, g k := by
  rw [above, mul_sum, sum_filter]
  refine sum_le_sum fun k _ => (h k).trans_eq ?_
  by_cases he : (addOrderOf k:ℝ) ≤ L
  · rw [ite_eq_left he, ite_eq_right he.not_gt]
  · rw [ite_eq_right he, ite_eq_left (not_le.mp he)]

namespace Resolution

variable (a : Resolution s L T B E)

/-- Squared norm of the part of W above the retained orders. -/
theorem W_tail :
    𝔼 x, (a.W x - s.P L x)^2 ≤
      B^2 * ∑ k ∈ above M L, ‖coef (a.row ∘ s.rank) k‖^2 := by
  rw [parseval_real (fun x => a.W x - s.P L x)]
  apply tail_sum
  intro k
  have he : embed (fun x => a.W x - s.P L x) = fun x => embed a.W x - embed (s.P L) x :=
    funext (fun _ => Complex.ofReal_sub _ _)
  rw [he, coef_sub, s.coef_P]
  split
  · next hk => rw [a.coef_W_low hk, sub_self, norm_zero]; norm_num
  · rw [sub_zero, a.coef_W_inner, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (a.size k) (norm_nonneg _))) _

theorem Z_tail :
    𝔼 x, ‖a.Z x‖^2 ≤ B^2 * ∑ k ∈ above M L, ‖coef (embed s.hit) k‖^2 := by
  rw [parseval]
  apply tail_sum
  intro k
  rw [a.coef_Z, zcoef]
  split
  · simp
  · rw [norm_smul, mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (a.size k) (norm_nonneg _)) _

/-- Only the loss from the column norm remains. There is no factor for
the number of tests and no square root in the tail exponent. -/
theorem envelope {C : ℝ} (hy : 1 < Y) (hs : s.bounded Y) (hb : s.allows β C) (hl : 0 < L) :
    𝔼 x, budget a.W (s.P L) a.Z x ≤
      2 * B^2 * ((C * s.p) / L ^ (β / Real.log Y)) := by
  have h1 := s.tail_at hy hs hb a.row a.unit a.miss (above M L) hl tail_mem
  have hu (j : ℕ) (_ : j ≤ s.m) : ‖s.oneLabel j‖ ≤ 1 := by
    unfold System.oneLabel
    split <;> simp
  have h2 := s.tail_at hy hs hb s.oneLabel hu (by simp [System.oneLabel]) (above M L) hl tail_mem
  rw [s.one_eq] at h2
  unfold budget
  rw [expect_add_distrib, mul_assoc, two_mul]
  exact add_le_add (a.W_tail.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)))
    (a.Z_tail.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))

attribute [local instance] InnerProductSpace.rclikeToReal

theorem mass_W (hl : 1 ≤ L) : s.p ≤ 𝔼 x, (a.W x)^2 := by
  have h := (a.witness hl).center (univ_nonempty (α := ZMod M)) 0
  simp only [a.mean_W hl, sub_zero] at h
  have h0 : 0 ≤ 𝔼 x, (s.hit x - a.W x)^2 := expect_nonneg fun _ _ => sq_nonneg _
  unfold System.p at *
  linarith

end Resolution
end HypercubeSieve
