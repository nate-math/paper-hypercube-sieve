module

public import Paper.BlockCRT

/-! Relative counting errors for incomplete periods. Even one surviving residue suffices. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open ProgressionSieve
variable {M N X : ℕ} {f : ℤ → ℝ} {p : ℝ}

theorem tally_add (N X : ℕ) (z : ℤ) (f : ℤ → ℝ) :
    tally (N+X) z f = tally N z f + tally X (z+N) f := by
  simp only [tally,sum_range_add,Nat.cast_add,add_assoc]

def BlockMean (N : ℕ) (f : ℤ → ℝ) (p : ℝ) := ∀ z : ℤ, tally N z f = (N:ℝ)*p

namespace BlockMean
variable (h : BlockMean N f p)
include h

theorem multiples (hd : N ∣ M) : BlockMean M f p := by
  obtain ⟨m,rfl⟩ := hd
  intro z
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [Nat.mul_succ,tally_add,ih,h _,Nat.cast_add,add_mul]

theorem avg_eq (hx : 0 < X) (hd : N ∣ X) (z : ℤ) : avg (window X z) f = p := by
  rw [avg_tally, h.multiples hd z, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hx.ne')]

theorem nonnegative (hn : 0 < N) (hf : ∀ n, 0 ≤ f n) : 0 ≤ p := by
  have h0 : 0 ≤ tally N 0 f := sum_nonneg fun _ _ => hf _
  rw [h 0] at h0
  exact nonneg_of_mul_nonneg_right h0 (Nat.cast_pos.mpr hn)

theorem near (hn : 0 < N) (hf : ∀ n, 0 ≤ f n) (hx : 0 < X) (z : ℤ) {D : ℝ} (hd : N ≤ D) :
    Near (D/X) (avg (window X z) f) p := by
  have hp := h.nonnegative hn hf
  let a := z + ((N*(X/N):ℕ):ℤ)
  have he : tally X z f = ((N*(X/N):ℕ):ℝ)*p + tally (X%N) a f := by
    rw [← h.multiples (dvd_mul_right N (X/N)) z,← tally_add,Nat.div_add_mod]
  have hrem : tally (X%N) a f ≤ (N:ℝ)*p := by
    rw [← h a]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt _ hn).le) fun _ _ _ => hf _
  have hz : 0 ≤ tally (X%N) a f := sum_nonneg fun _ _ => hf _
  have he' : ((N*(X/N):ℕ):ℝ) + ((X%N:ℕ):ℝ) = X := by exact_mod_cast Nat.div_add_mod X N
  have hlo := mul_nonneg (show (0:ℝ) ≤ ((X%N:ℕ):ℝ) by positivity) hp
  have hhi := mul_le_mul_of_nonneg_right
    (show ((X%N:ℕ):ℝ) ≤ N by exact_mod_cast (Nat.mod_lt X hn).le) hp
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr hx
  rw [Near,avg_tally, div_sub' hx'.ne',abs_div,abs_of_pos hx',div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hx',he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd hp)
  exact abs_le.mpr ⟨by linarith [congrArg (· * p) he'], by linarith [congrArg (· * p) he']⟩

end BlockMean

namespace Blocks
variable {ι : Type*} {S : Finset ι} {q : ι → ℕ} {b : ι → ℤ → ℝ}
  (h : Blocks S q) (hb : Local S q b) (hv : ∀ i ∈ S, ∀ n, b i n = 0 ∨ b i n = 1)
include h

theorem frac_complement (b : ι → ℤ → ℝ) (i : ι) (hi : i ∈ S) :
    frac q (fun j n => 1-b j n) i = 1 - frac q b i := by
  rw [frac,frac,← uniform_avg (h.pos i hi),← uniform_avg (h.pos i hi),Law.sub,Law.const]

include hb in
theorem exact_miss (hM : 0 < M) (hd : ∀ i ∈ S, q i ∣ M) (z : ℤ) :
    avg (window M z) (missed S b) = refMass S (frac q b) := by
  have hl : Local S q (fun i n => 1-b i n) := fun i hi u v e => congrArg (1 - ·) (hb i hi u v e)
  have hm : BlockMean (∏ i ∈ S, q i) (missed S b) (refMass S (frac q b)) := by
    intro x
    exact (h.product hl x).trans (congrArg _ (prod_congr rfl (h.frac_complement b)))
  exact hm.avg_eq hM (h.divides hd) z

include hv in
theorem frac_le (i : ι) (hi : i ∈ S) : 0 ≤ frac q b i ∧ frac q b i ≤ 1 := by
  rw [frac, ← uniform_avg (h.pos i hi)]
  constructor
  · refine le_trans ((uniform (h.pos i hi)).const 0).symm.le
      ((uniform (h.pos i hi)).mono fun n => ?_)
    rcases hv i hi n.val with e|e <;> simp [e]
  · refine le_trans ((uniform (h.pos i hi)).mono fun n => ?_) ((uniform (h.pos i hi)).const 1).le
    rcases hv i hi n.val with e|e <;> simp [e]

include hb hv in
theorem trials (hx : 0 < X) (z : ℤ) {Y : ℝ} (hy : 1 ≤ Y)
    (hu : ∀ i ∈ S, (q i:ℝ) ≤ Y) (k : ℕ) :
    Trials (uniform hx) S (fun i n => b i (z+n.val)) (frac q b) k (Y^k/X) where
  bits i hi n := hv i hi _
  prob := h.frac_le hv
  intersect T ht hc := by
    have g := h.restrict ht
    have hm : BlockMean (∏ i ∈ T, q i) (joint b T) (∏ i ∈ T, frac q b i) :=
      g.product fun i hi => hb i (ht hi)
    have hn (n : ℤ) : 0 ≤ joint b T n := by
      refine prod_nonneg fun i hi => ?_
      rcases hv i (ht hi) n with e|e <;> simp [e]
    have hq : ((∏ i ∈ T, q i:ℕ):ℝ) ≤ Y^k := by
      rw [Nat.cast_prod]
      refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i hi => hu i (ht hi)).trans ?_
      rw [prod_const]
      exact pow_le_pow_right₀ hy hc
    have he := hm.near g.pos_prod hn hx z hq
    rw [← uniform_avg hx] at he
    exact he

end Blocks

end HypercubeSieve.Counts
