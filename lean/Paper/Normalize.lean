module

public import Paper.Gate
public import Paper.WindowDecay

/-! Normalize rare hits by comparing two windows of one randomized union. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

variable {M X N : ℕ} [NeZero M] {Y d : ℝ} {f : ZMod M → ℝ}

omit [NeZero M] in
theorem Admits.slide_bound (hf : Admits Y f) (a : ZMod M) (X n : ℕ) :
    |window X (a+(n:ZMod M)) f - window X a f| ≤ n / (X:ℝ) := by
  have ht (b : ZMod M) : 0 ≤ total n b f ∧ total n b f ≤ (n:ℝ) := by
    refine ⟨sum_nonneg fun _ _ => (hf.range _).1, ?_⟩
    simpa [total,nsmul_eq_mul] using
      sum_le_sum (s := Finset.range n) (fun i _ => (hf.range (b+(i:ZMod M))).2)
  have he : total (X+n) a f = total (n+X) a f := by rw [add_comm X]
  rw [total_add,total_add] at he
  rw [window_div,window_div,← sub_div,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [ht a, ht (a+(X:ZMod M))], by linarith [ht a, ht (a+(X:ZMod M))]⟩) (by positivity)

omit [NeZero M] in
theorem Admits.slow (hf : Admits Y f) {t : ℝ} (ht : 0 < t) (a : ZMod M)
    (hx : 0 < X) (hn : 0 < N) :
    |window N a (fun x => gate 1 t (window X x f)) - gate 1 t (window X a f)| ≤ N / (X:ℝ) / t := by
  have ne : (Finset.range N).Nonempty := ⟨0,mem_range.mpr hn⟩
  have hi (i : ℕ) (hi : i ∈ Finset.range N) :
      |gate 1 t (window X (a+(i:ZMod M)) f) - gate 1 t (window X a f)| ≤ N / (X:ℝ) / t :=
    (gate_one_lipschitz ht (hf.prob hx _).1 (hf.prob hx _).1).trans
      (div_le_div_of_nonneg_right ((hf.slide_bound a X i).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) (by positivity))) ht.le)
  unfold window at *
  rw [← expect_const ne (gate 1 t _), ← expect_sub_distrib]
  exact abs_le.mpr ⟨le_expect ne (fun i h => (abs_le.mp (hi i h)).1),
    expect_le ne (fun i h => (abs_le.mp (hi i h)).2)⟩

theorem lift_gap (hf : Admits Y f) (hx : 0 < X) (hn : 0 < N) (a b : ZMod M)
    (hp : 0 < window X a f) (hd : 0 < d)
    (hgap : d ≤ (window X a f - window X b f) / window X a f)
    (hsmall : N / (X:ℝ) / window X a f ≤ d/32) :
    ∃ u : ZMod M → ℝ, Admits Y u ∧ ∃ z, d/16 ≤ |window N z u - 𝔼 x, u x| := by
  let t := window X a f
  let v := fun x => gate 1 t (window X x f)
  have hv : Mix Y v := by simpa only [pow_one] using hf.randomize hx Nat.one_pos hp
  have h : d/4 ≤ gate 1 t (window X a f) - gate 1 t (window X b f) :=
    (div_le_div_of_nonneg_right hgap (by norm_num)).trans
      (gate_gap hp (hf.prob hx b).1)
  have lo : d/8 < window N a v - window N b v := by
    have ha := abs_le.mp (hf.slow hp a hx hn)
    have hb := abs_le.mp (hf.slow hp b hx hn)
    dsimp only [t] at h
    dsimp only [v,t]
    linarith
  by_contra! he
  have hi : window N a v - window N b v ≤ d/8 := by
    refine hv (localMean N a - localMean N b) _ fun u hu => ?_
    change window N a u - window N b u ≤ d/8
    linarith [(abs_lt.mp (he u hu a)).2, (abs_lt.mp (he u hu b)).1]
  exact lo.not_ge hi

end HypercubeSieve.Amplify
