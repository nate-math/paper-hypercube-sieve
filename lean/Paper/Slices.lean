module

public import Paper.Multiplier
public import Paper.Resolution

/-! First-hit slices and the polynomial supported on the union. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace HypercubeSieve

open Cyclic

variable {M : ℕ} [NeZero M] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace System

variable (s : System M)

def slice (j : ℕ) (x : ZMod M) : ℝ := if j = s.rank x then 1 else 0

omit [NeZero M] in
theorem hit_values (x : ZMod M) : s.hit x = 0 ∨ s.hit x = 1 := by
  unfold hit
  split <;> simp

omit [NeZero M] in
theorem hit_along {x : ZMod M} {j : ℕ} (hj : j < s.m) (hx : s.test j x)
    (t : ZMod M) : s.hit (x + (s.q j : ZMod M)*t) = 1 :=
  (s.hit_iff _).mpr ⟨j,hj,(s.periodic j hj x t).mpr hx⟩

omit [NeZero M] in
theorem slice_miss {x : ZMod M} (hx : s.hit x = 0) {j : ℕ} (hj : j < s.m)
    (t : ZMod M) : s.slice j (x + (s.q j : ZMod M)*t) = 0 := by
  unfold slice
  split
  · next he =>
      have h := firstHit_spec s.m s.test (x + (s.q j : ZMod M)*t)
      change j = firstHit _ _ _ at he
      rw [← he] at h
      have hh := (s.hit_iff x).mpr
        ⟨j,hj,(s.periodic j hj x t).mp (h.resolve_left hj.ne).2⟩
      exact (zero_ne_one (hx.symm.trans hh)).elim
  · rfl

omit [NeZero M] in
theorem label_eq (v : ℕ → E) (hz : v s.m = 0) :
    v ∘ s.rank = fun x => ∑ j ∈ range s.m, embed (s.slice j) x • v j := by
  funext x
  rcases (s.rank_le x).eq_or_lt with h | h
  · simp [slice, embed, h, hz]
  · simp [slice, embed, ite_smul, h]

theorem coef_label (v : ℕ → E) (hz : v s.m = 0) (k : ZMod M) :
    coef (v ∘ s.rank) k = ∑ j ∈ range s.m, coef (embed (s.slice j)) k • v j := by
  rw [s.label_eq v hz, coef_sum _ (fun j x => embed (s.slice j) x • v j)]
  refine sum_congr rfl fun j _ => ?_
  simp only [coef, smul_eq_mul, ← mul_smul, ← sum_smul]

theorem coef_hit (k : ZMod M) :
    coef (embed s.hit) k = ∑ j ∈ range s.m, coef (embed (s.slice j)) k := by
  have he : embed s.hit = fun x => ∑ j ∈ range s.m, embed (s.slice j) x := by
    funext x
    simp [embed, hit, slice, apply_ite Complex.ofReal]
  rw [he, coef_sum _ (fun j => embed (s.slice j))]

def oneLabel (j : ℕ) : ℂ := if j < s.m then 1 else 0

omit [NeZero M] in
theorem one_eq : s.oneLabel ∘ s.rank = embed s.hit := by
  funext x
  simp [oneLabel, embed, hit, apply_ite Complex.ofReal]

theorem tail_hit {Y β D : ℝ} (hy : 1 < Y) (hs : s.bounded Y) (hb : Good β)
    (A : Finset (ZMod M)) (hD : 0 < D) (hA : ∀ k ∈ A, D ≤ (addOrderOf k : ℝ)) :
    ∑ k ∈ A, ‖coef (embed s.hit) k‖^2 ≤ (K β * s.p) / D ^ (β / Real.log Y) := by
  have hu (j : ℕ) (_ : j ≤ s.m) : ‖s.oneLabel j‖ ≤ 1 := by
    unfold oneLabel
    split <;> simp
  simpa only [one_pow, one_mul, s.one_eq] using
    s.tail hy hs hb zero_lt_one s.oneLabel hu (by simp [oneLabel]) A hD hA

end System

namespace Resolution

variable {s : System M} {L T B : ℝ} (a : Resolution s L T B E)

/-- The row multiplier on the original group. -/
def symbol (j : ℕ) (k : ZMod M) := a.mask j (addOrderOf (s.q j • k))

omit [NeZero M] in
theorem symbol_even (j : ℕ) (k : ZMod M) : a.symbol j (-k) = a.symbol j k := by
  rw [symbol, symbol, smul_neg, addOrderOf_neg]

omit [NeZero M] in
theorem mask_one (hl : 1 ≤ L) {j : ℕ} (hj : j < s.m) : a.mask j 1 = 1 := by
  simpa using a.low j hj 0 (by simpa using hl)

/-- Each slice is treated on the progression of its own test. -/
def W (x : ZMod M) := ∑ j ∈ range s.m, op (a.symbol j) (s.slice j) x

theorem W_zero (hl : 1 ≤ L) {x : ZMod M} (hx : s.hit x = 0) : a.W x = 0 := by
  refine sum_eq_zero fun j hj => ?_
  exact op_constant (a.mask j) (a.mask_one hl (mem_range.mp hj)) _ _ _
    (s.slice_miss hx (mem_range.mp hj))

theorem coef_W (k : ZMod M) :
    coef (embed a.W) k = ∑ j ∈ range s.m,
      (a.symbol j k : ℂ) * coef (embed (s.slice j)) k := by
  have he : embed a.W =
      fun x => ∑ j ∈ range s.m, embed (op (a.symbol j) (s.slice j)) x := by
    funext x
    simp [embed, W]
  rw [he, coef_sum _ (fun j => embed (op (a.symbol j) (s.slice j)))]
  exact sum_congr rfl fun j _ => coef_op (a.symbol_even j) _ _

theorem coef_W_low {k : ZMod M} (hk : (addOrderOf k:ℝ) ≤ L) :
    coef (embed a.W) k = coef (embed s.hit) k := by
  rw [a.coef_W, s.coef_hit]
  refine sum_congr rfl fun j hj => ?_
  rw [symbol, a.low j (mem_range.mp hj) k hk, Complex.ofReal_one, one_mul]

theorem mean_W (hl : 1 ≤ L) : (𝔼 x, a.W x) = s.p := by
  have h := a.coef_W_low (k := 0) (by simpa using hl)
  rw [coef_embed_zero, coef_embed_zero] at h
  exact Complex.ofReal_injective h

/-- The vector coefficient is formed before taking a norm. -/
theorem coef_W_inner (k : ZMod M) :
    coef (embed a.W) k = ⟪a.col k, coef (a.row ∘ s.rank) k⟫_ℂ := by
  rw [a.coef_W, s.coef_label _ a.miss, inner_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [inner_smul_right, ← inner_conj_symm, a.factor j (mem_range.mp hj), Complex.conj_ofReal,
    mul_comm]
  rfl

theorem coef_W_high {k : ZMod M} (hk : T < (addOrderOf k:ℝ)) :
    coef (embed a.W) k = 0 := by
  rw [a.coef_W_inner, a.high k hk, inner_zero_left]

end Resolution
end HypercubeSieve
