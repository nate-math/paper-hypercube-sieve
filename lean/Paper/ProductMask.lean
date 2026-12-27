module

public import Paper.Outside
public import Paper.Factorization
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Specialize the factorization on products of chains to one level per letter. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace

namespace HypercubeSieve.Product.Mask
open Cutoff

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] {w : ℕ} {δ Q : ℝ}

def single (ι : Type*) : Chains ι ι where
  key := id
  index _ := 0
  unique _ _ h _ := h

omit [DecidableEq ι] [Fintype ι] in
theorem closed (S : Finset ι) : (single ι).Closed S := by
  intro i hi j hj _
  change j = i at hj
  exact hj.symm ▸ hi

omit [DecidableEq ι] [Fintype ι] in
theorem total (S : Finset ι) : ∑ _i ∈ S, (1:ℝ)/Q = S.card/Q := by
  rw [sum_const,nsmul_eq_mul,mul_one_div]

def vec (v : Finset ι → ℝ) : EuclideanSpace ℝ (Finset ι) := WithLp.toLp 2 v

omit [DecidableEq ι] in
theorem small {v : Finset ι → ℝ} (h : ∑ i, (v i)^2 ≤ 2) : ‖vec v‖ ≤ √2 := by
  apply (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr
  simpa [vec, EuclideanSpace.norm_sq_eq,Real.norm_eq_abs] using h

omit [DecidableEq ι] in
theorem dot (v w : Finset ι → ℝ) :
    ⟪vec v,vec w⟫ = ∑ i, v i * w i := by
  simp [vec,PiLp.inner_apply, RCLike.inner_apply,mul_comm]

variable (s : Family α)

def smooth (hs : s.width w) (hq : 0 < Q) (hδ : δ ≤ 1) (hn : Narrow w δ (w/Q)) :
    Mask s ((1-δ)*Q) (Q+w) (EuclideanSpace ℝ (Finset ι)) where
  row j := if j < s.m then (√2)⁻¹ • vec ((single ι).row (fun _ => 1/Q) (w/Q) (s.vars j)) else 0
  col S := √2 • vec ((single ι).column (fun _ => 1/Q) w δ (w/Q) S)
  weight S := kernel w δ (S.card/Q)
  unit := by
    intro j _
    split
    · next hj =>
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          inv_mul_le_iff₀ (by positivity), mul_one]
      refine small ((single ι).row_bound _ (fun _ => by positivity) hn.scale _ ?_)
      rw [total]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs j hj)) hq.le
    · simp
  miss := by simp
  size := by
    intro S
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left
      (small ((single ι).column_bound (fun _ => 1/Q) hn (fun _ => by positivity) S))
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by norm_num))
  high := by
    intro S hS
    have hh : 1+w/Q < ∑ _i ∈ S, (1:ℝ)/Q := by
      rw [total,← div_self hq.ne',← add_div,div_lt_div_iff_of_pos_right hq]
      exact hS
    have hz := (single ι).column_zero (r := w) (δ := δ) _ S hh
    rw [show (single ι).column (fun _ => 1/Q) w δ (w/Q) S = 0 from funext hz]
    ext i
    simp [vec]
  one := by
    exact kernel_left hn.rank hn.width (by

      simp only [card_empty,Nat.cast_zero,zero_div]
      exact sub_nonneg.mpr hδ)
  low := by
    intro j _ S h
    apply kernel_left hn.rank hn.width
    rw [div_le_iff₀ hq]
    exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans h
  factor := by
    intro j hj S
    rw [ite_eq_left hj,real_inner_smul_left,inner_smul_right,← mul_assoc,
        inv_mul_cancel₀ (by positivity : √(2:ℝ) ≠ 0),one_mul,dot]
    have ht := hs j hj
    have hS : ∑ _i ∈ s.vars j, (1:ℝ)/Q ≤ w/Q := by
      rw [total]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) hq.le
    rw [(single ι).factor _ hn (fun _ => by positivity) _ _ (closed _) (closed _) hS
      (by simpa [single] using ht), inter_comm, ← sum_sdiff_eq_sub (inter_subset_left),
      sdiff_inter_self_left, total]

end HypercubeSieve.Product.Mask
