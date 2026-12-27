module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The two-sided comparison by a squared error

All analytic estimates enter via averages of the polynomials W, (W-p)^2
and (W-P)^2 + ‖Z‖^2. Pointwise we use just support on the union and a
unit-ball witness at each hit. Centering W at p gives a factor p(1-p).
-/

@[expose] public section

namespace HypercubeSieve

open Finset
open scoped BigOperators RealInnerProductSpace

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A miss forces W to vanish. On a hit a unit-ball label recovers 1 from P and Z. -/
def Witness (U W P : α → ℝ) (Z : α → E) : Prop :=
  ∀ x, (U x = 0 ∧ W x = 0) ∨
    (U x = 1 ∧ ∃ v : E, ‖v‖ ≤ 1 ∧ P x + ⟪v, Z x⟫ = 1)

variable {U W P : α → ℝ} {Z : α → E} {s t : Finset α} {p D : ℝ}

/-- A pointwise estimate valid even where P is large or negative. -/
theorem Witness.charge (h : Witness U W P Z) (x : α) :
    (U x - W x)^2 ≤ 2 * ((W x - P x)^2 + ‖Z x‖^2) := by
  rcases h x with ⟨hu,hw⟩ | ⟨hu,v,hv,he⟩
  · rw [hu, hw, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have hv' := (abs_real_inner_le_norm v (Z x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)
    have ha : |1 - P x| ≤ ‖Z x‖ := by rwa [show 1 - P x = ⟪v, Z x⟫ by linarith]
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hb
    rw [hu]
    nlinarith [sq_nonneg (1 - P x + (W x - P x))]

/-- Centered identity for the hit probability on any nonempty sample. -/
theorem Witness.center (h : Witness U W P Z) (hs : s.Nonempty) (c : ℝ) :
    (𝔼 x ∈ s, U x) =
      2 * (1-c) * (𝔼 x ∈ s, W x) + c^2 - (𝔼 x ∈ s, (W x - c)^2) +
        (𝔼 x ∈ s, (U x - W x)^2) := by
  have iden (x : α) :
      U x = 2 * (1-c) * W x + c^2 - (W x - c)^2 + (U x - W x)^2 := by
    rcases h x with ⟨hu,hw⟩ | ⟨hu,_⟩
    · rw [hu,hw]; ring
    · rw [hu]; ring
  calc
    _ = 𝔼 x ∈ s, (2 * (1-c) * W x + c^2 - (W x - c)^2 + (U x - W x)^2) :=
      expect_congr rfl fun x _ => iden x
    _ = _ := by
      rw [expect_add_distrib, expect_sub_distrib, expect_add_distrib,
          expect_const hs, mul_expect]

/-- The polynomial envelope of the squared error. -/
noncomputable def budget (W P : α → ℝ) (Z : α → E) (x : α) :=
  (W x - P x)^2 + ‖Z x‖^2

theorem Witness.mean_charge (h : Witness U W P Z) (s : Finset α) :
    (𝔼 x ∈ s, (U x - W x)^2) ≤ 2 * 𝔼 x ∈ s, budget W P Z x := by
  rw [mul_expect]
  exact expect_le_expect fun x _ => h.charge x

/-- Comparison of two samples. The three spacing inequalities are needed
only for W and two nonnegative quadratic polynomials. -/
theorem squareComparisonMap {κ : Type*} {t : Finset κ} (a : κ → α)
    (h : Witness U W P Z) (hs : s.Nonempty) (ht : t.Nonempty)
    (hp : (𝔼 x ∈ s, U x) = p) (hw : (𝔼 x ∈ s, W x) = p)
    (hd : 0 ≤ D)
    (linear : |(𝔼 x ∈ t, W (a x)) - p| ≤ D * (𝔼 x ∈ s, (W x)^2))
    (square : |(𝔼 x ∈ t, (W (a x) - p)^2) - (𝔼 x ∈ s, (W x - p)^2)| ≤
      D * (𝔼 x ∈ s, (W x - p)^2))
    (boundary : (𝔼 x ∈ t, budget W P Z (a x)) ≤ (1+D) * (𝔼 x ∈ s, budget W P Z x)) :
    |(𝔼 x ∈ t, U (a x)) - p| ≤
      3 * D * (p * (1-p)) + (2 + 8 * D) * (𝔼 x ∈ s, budget W P Z x) := by
  have hm : Witness (fun x => U (a x)) (fun x => W (a x))
      (fun x => P (a x)) (fun x => Z (a x)) := fun x => h (a x)
  have h0 : 0 ≤ p := hp ▸ expect_nonneg fun x _ => by
    rcases h x with ⟨a,_⟩ | ⟨a,_⟩ <;> simp [a]
  have h1 : p ≤ 1 := hp ▸ expect_le hs fun x _ => by
    rcases h x with ⟨a,_⟩ | ⟨a,_⟩ <;> simp [a]
  let e := 𝔼 x ∈ s, budget W P Z x
  let r := 𝔼 x ∈ s, (U x - W x)^2
  let r' := 𝔼 x ∈ t, (U (a x) - W (a x))^2
  have he : 0 ≤ e := expect_nonneg fun _ _ => by unfold budget; positivity
  have hr : 0 ≤ r := expect_nonneg fun _ _ => sq_nonneg _
  have hr' : 0 ≤ r' := expect_nonneg fun _ _ => sq_nonneg _
  have hu : r ≤ 2 * e := h.mean_charge s
  have hu' : r' ≤ 2 * ((1+D) * e) :=
    (hm.mean_charge t).trans (mul_le_mul_of_nonneg_left boundary (by norm_num))
  have error : |r' - r| ≤ 2 * ((1+D) * e) :=
    abs_le.mpr ⟨by linarith [mul_nonneg hd he], by linarith⟩
  have mass : (𝔼 x ∈ s, (W x)^2) = p + r := by
    have hz := h.center hs 0
    simp only [sub_zero, hp, hw] at hz
    unfold r
    linarith
  have var : (𝔼 x ∈ s, (W x - p)^2) = p*(1-p) + r := by
    have hz := h.center hs p
    rw [hp, hw] at hz
    unfold r
    linarith
  have iden : (𝔼 x ∈ t, U (a x)) - p =
      2 * (1-p) * ((𝔼 x ∈ t, W (a x)) - p) -
      ((𝔼 x ∈ t, (W (a x) - p)^2) - (𝔼 x ∈ s, (W x - p)^2)) + (r' - r) := by
    rw [hm.center ht p, var]
    unfold r'
    ring
  have hlin := mul_le_mul_of_nonneg_left linear
    (show 0 ≤ 2 * (1-p) by linarith)
  rw [← abs_of_nonneg (show 0 ≤ 2 * (1-p) by linarith), ← abs_mul] at hlin
  rw [abs_of_nonneg (show 0 ≤ 2 * (1-p) by linarith)] at hlin
  rw [iden]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add hlin square)) error).trans ?_)
  rw [mass, var]
  change _ ≤ 3 * D * (p * (1-p)) + (2 + 8 * D) * e
  linarith [mul_le_mul_of_nonneg_left hu hd, mul_nonneg (mul_nonneg hd h0) hr]

/-- Comparison of two samples. The three spacing inequalities are needed
only for W and two nonnegative quadratic polynomials. -/
theorem squareComparison (h : Witness U W P Z) (hs : s.Nonempty) (ht : t.Nonempty)
    (hp : (𝔼 x ∈ s, U x) = p) (hw : (𝔼 x ∈ s, W x) = p)
    (hd : 0 ≤ D)
    (linear : |(𝔼 x ∈ t, W x) - p| ≤ D * (𝔼 x ∈ s, (W x)^2))
    (square : |(𝔼 x ∈ t, (W x - p)^2) - (𝔼 x ∈ s, (W x - p)^2)| ≤
      D * (𝔼 x ∈ s, (W x - p)^2))
    (boundary : (𝔼 x ∈ t, budget W P Z x) ≤ (1+D) * (𝔼 x ∈ s, budget W P Z x)) :
    |(𝔼 x ∈ t, U x) - p| ≤
      3 * D * (p * (1-p)) + (2 + 8 * D) * (𝔼 x ∈ s, budget W P Z x) :=
  squareComparisonMap id h hs ht hp hw hd linear square boundary

end HypercubeSieve
