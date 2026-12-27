module

public import Paper.Slices
public import Paper.Comparison

/-! A scalar low-order projection and a vector polynomial for the discarded orders. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace HypercubeSieve

open Cyclic

variable {M : ℕ} [NeZero M] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : System M} {L T B : ℝ}

/-- A polynomial with no frequencies of order greater than T. -/
def Band (T : ℝ) (V : ZMod M → E) := ∀ k : ZMod M, T < (addOrderOf k:ℝ) → coef V k = 0

theorem Band.sub {U V : ZMod M → E} (hu : Band T U) (hv : Band T V) :
    Band T (fun x => U x - V x) := by
  intro k h
  rw [coef_sub, hu k h, hv k h, sub_self]

theorem Band.real_sub {U V : ZMod M → ℝ} (hu : Band T (embed U)) (hv : Band T (embed V)) :
    Band T (embed (fun x => U x - V x)) := by
  rw [show embed (fun x => U x - V x) = fun x => embed U x - embed V x from
    funext (fun _ => Complex.ofReal_sub _ _)]
  exact hu.sub hv

theorem Band.sub_const {U : ZMod M → ℝ} (hu : Band T (embed U)) (ht : 1 ≤ T) (c : ℝ) :
    Band T (embed (fun x => U x - c)) := by
  refine hu.real_sub ?_
  intro k hk
  change coef (fun _ => (c:ℂ)) k = 0
  rw [coef_const, ite_eq_right]
  intro h
  subst k
  simp only [addOrderOf_zero, Nat.cast_one] at hk
  exact hk.not_ge ht

namespace System

def sharp (L : ℝ) (k : ZMod M) : ℝ := if (addOrderOf k:ℝ) ≤ L then 1 else 0

omit [NeZero M] in
theorem sharp_even (L : ℝ) (k : ZMod M) : sharp L (-k) = sharp L k := by
  simp [sharp, addOrderOf_neg]

/-- The low-order part of the union indicator. -/
def P (s : System M) (L : ℝ) : ZMod M → ℝ := op (sharp L) s.hit

theorem coef_P (s : System M) (L : ℝ) (k : ZMod M) :
    coef (embed (s.P L)) k = if (addOrderOf k:ℝ) ≤ L then coef (embed s.hit) k else 0 := by
  rw [P, coef_op (sharp_even L)]
  unfold sharp
  split <;> simp

theorem P_band (s : System M) (h : L ≤ T) : Band T (embed (s.P L)) := by
  intro k hk
  rw [coef_P, ite_eq_right (lt_of_le_of_lt h hk).not_ge]

end System

namespace Resolution

variable (a : Resolution s L T B E)

def zcoef (k : ZMod M) : E :=
  if (addOrderOf k:ℝ) ≤ L then 0 else coef (embed s.hit) k • a.col k

def Z := synth a.zcoef

theorem coef_Z (k : ZMod M) : coef a.Z k = a.zcoef k := by
  rw [Z, coef_synth]

theorem W_band : Band T (embed a.W) := fun _ => a.coef_W_high

theorem Z_band : Band T a.Z := by
  intro k hk
  simp [coef_Z, zcoef, a.high k hk]

theorem decompose {j : ℕ} (hj : j < s.m) (x : ZMod M) :
    (op (a.symbol j) s.hit x : ℂ) = (s.P L x : ℂ) + ⟪a.row j, a.Z x⟫_ℂ := by
  change embed (op (a.symbol j) s.hit) x =
    embed (op (System.sharp L) s.hit) x + ⟪a.row j, synth a.zcoef x⟫_ℂ
  rw [op_real (a.symbol_even j), op_real (System.sharp_even _)]
  simp only [synth, inner_sum, inner_smul_right, smul_eq_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold zcoef System.sharp symbol
  split
  · next hk => rw [a.low j hj k hk]; simp
  · rw [inner_smul_right, a.factor j hj]
    simp [mul_comm]

attribute [local instance] InnerProductSpace.rclikeToReal

/-- Both support and the unit-ball witness are consequences of the
arithmetic construction. -/
theorem witness (hl : 1 ≤ L) : Witness s.hit a.W (s.P L) a.Z := by
  intro x
  rcases s.hit_values x with h | h
  · exact Or.inl ⟨h,a.W_zero hl h⟩
  · obtain ⟨j,hj,hx⟩ := (s.hit_iff x).mp h
    refine Or.inr ⟨h, a.row j, a.unit j hj.le, ?_⟩
    have h1 : op (a.symbol j) s.hit x = 1 :=
      op_constant (a.mask j) (a.mask_one hl hj) (s.q j) _ _ (s.hit_along hj hx)
    have he := a.decompose hj x
    rw [h1] at he
    rw [real_inner_eq_re_inner ℂ]
    change s.P L x + (⟪a.row j, a.Z x⟫_ℂ).re = 1
    simpa only [Complex.add_re, Complex.ofReal_re] using congrArg Complex.re he.symm

theorem centered_band (hl : 1 ≤ L) (ht : L ≤ T) :
    Band T (embed (fun x => a.W x - s.p)) := a.W_band.sub_const (hl.trans ht) _

theorem boundary_band (ht : L ≤ T) :
    Band T (embed (fun x => a.W x - s.P L x)) := a.W_band.real_sub (s.P_band ht)

end Resolution
end HypercubeSieve
