module

public import Paper.Finite

/-! A sharp free cutoff, charged once per distinct modulus. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve

variable {M X : ℕ} [NeZero M] {Y Q β : ℝ}

def System.moduli (s : System M) := (range s.m).image s.q

namespace Resolution

variable (s : System M)

omit [NeZero M] in
theorem mem_moduli {j : ℕ} (hj : j < s.m) : s.q j ∈ s.moduli :=
  mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩

def marker (j : ℕ) (q : ↥s.moduli) : ℝ := if q.val = s.q j then 1 else 0

omit [NeZero M] in
theorem select {j : ℕ} (hj : j < s.m) (f : ↥s.moduli → ℝ) :
    ∑ q, marker s j q * f q = f ⟨s.q j,mem_moduli s hj⟩ := by
  rw [sum_eq_single ⟨s.q j,mem_moduli s hj⟩]
  · simp [marker]
  · intro q _ h
    simp [marker, show q.val ≠ s.q j from fun he => h (Subtype.ext he)]
  · simp

theorem high_order (hs : s.bounded Y) (hq : 1 ≤ Q) (k : ZMod M)
    (ht : Y*Q < (addOrderOf k:ℝ)) (q : ↥s.moduli) :
    Q < (addOrderOf (q.val • k) : ℝ) := by
  obtain ⟨j,hj,he⟩ := mem_image.mp q.property
  have hy : (q.val:ℝ) ≤ Y := he ▸ hs j (mem_range.mp hj)
  have hp : 0 < q.val := he ▸ s.pos (mem_range.mp hj)
  have hd := Nat.gcd_dvd_left (addOrderOf k) q.val
  have hg := Nat.gcd_pos_of_pos_left q.val (order_pos k)
  have hg' : ((addOrderOf k).gcd q.val : ℝ) ≤ Y :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hp (Nat.gcd_dvd_right _ _))).trans hy
  rw [addOrderOf_nsmul, Nat.cast_div hd (Nat.cast_ne_zero.mpr hg.ne'),
    lt_div_iff₀ (Nat.cast_pos.mpr hg), mul_comm]
  exact (mul_le_mul_of_nonneg_right hg' (zero_le_one.trans hq)).trans_lt ht

def step (Q : ℝ) (d : ℕ) : ℝ := if (d:ℝ) ≤ Q then 1 else 0

def sharp (hs : s.bounded Y) (hq : 1 ≤ Q) :
    Resolution s Q (Y*Q) (√(s.moduli.card:ℝ)) (EuclideanSpace ℂ ↥s.moduli) where
  row j := if j < s.m then vec (marker s j) else 0
  col k := vec fun q : ↥s.moduli => step Q (addOrderOf (q.val • k))
  mask _ := step Q
  unit j _ := by
    split
    · rename_i hj
      apply le_of_sq_le_sq _ zero_le_one
      rw [vec_norm]
      simp_rw [pow_two]
      rw [select s hj]
      simp [marker]
    · simp
  miss := by simp
  size k := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [vec_norm]
    calc
      _ ≤ ∑ _q : ↥s.moduli, (1:ℝ) := sum_le_sum fun q _ => by unfold step; split <;> simp
      _ = _ := by simp
  high k hk := by
    have h : (fun q : ↥s.moduli => step Q (addOrderOf (q.val • k))) = 0 := by
      funext q
      exact ite_eq_right (high_order s hs hq k hk q).not_ge
    rw [h, vec_zero]
  low j _ k hk := by
    have he : (addOrderOf (s.q j • k):ℝ) ≤ (addOrderOf k:ℝ) := by
      rw [addOrderOf_nsmul]
      exact_mod_cast Nat.div_le_self _ _
    exact ite_eq_left (he.trans hk)
  factor j hj k := by rw [ite_eq_left hj, vec_inner, select s hj]

end Resolution

open Spacing

theorem System.sharp_compare (s : System M) (hy : 1 < Y) (hs : s.bounded Y) (hb : Good β)
    (hq : 1 ≤ Q) (hx : 0 < X) (x : ZMod M) :
    |window X x s.hit - s.p| ≤
      3 * loss (Y*Q) X * (s.p * (1-s.p)) + (2 + 8 * loss (Y*Q) X) *
        (2 * (s.moduli.card:ℝ) * ((K β * s.p) / Q ^ (β / Real.log Y))) := by
  have h₁ := le_mul_of_one_le_left (zero_le_one.trans hq) hy.le
  have h₂ := le_mul_of_one_le_right (zero_le_one.trans hy.le) hq
  simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using
    (Resolution.sharp s hs hq).compare hy hs (Or.inl ⟨hb,rfl⟩) hq h₁ h₂ hx x

end HypercubeSieve
