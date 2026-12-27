module

public import Paper.Gram

/-! Passing from averaged translates to a sharp interval. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve.Spacing

open Cyclic

variable {M H X : ℕ} [NeZero M] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : ℝ}

/-- Sample on X consecutive integers starting at residue a. -/
def window (X : ℕ) (a : ZMod M) (f : ZMod M → ℝ) := 𝔼 t ∈ range X, f (a+t)

def total (X : ℕ) (a : ZMod M) (f : ZMod M → ℝ) := ∑ t ∈ range X, f (a+t)

omit [NeZero M] in
theorem window_div (a : ZMod M) (f : ZMod M → ℝ) : window X a f = total X a f / X := by
  rw [window, expect_eq_sum_div_card, card_range]
  rfl

omit [NeZero M] in
theorem total_add (a : ZMod M) (f : ZMod M → ℝ) (d X : ℕ) :
    total (d+X) a f = total d a f + total X (a+(d:ZMod M)) f := by
  simp only [total, sum_range_add, Nat.cast_add, add_assoc]

omit [NeZero M] in
theorem contains {f : ZMod M → ℝ} (hf : ∀ x, 0 ≤ f x)
    {n d m : ℕ} (h : d+n ≤ m) (a : ZMod M) :
    total n (a+(d:ZMod M)) f ≤ total m a f := by
  have h0 : 0 ≤ total d a f := sum_nonneg fun _ _ => hf _
  refine (le_add_of_nonneg_left h0).trans ?_
  rw [← total_add]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => hf _

omit [NeZero M] in
theorem upper_cover {f : ZMod M → ℝ} (hf : ∀ x, 0 ≤ f x) (a : ZMod M) :
    (H:ℝ) * total X a f ≤ ∑ u ∈ range H, total (X+H) (a-(H:ZMod M)+(u:ZMod M)) f := by
  calc
    _ = ∑ _ ∈ range H, total X a f := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun u hu => ?_
      have h := (mem_range.mp hu).le
      have he : a - (H:ZMod M) + (u:ZMod M) + ((H - u : ℕ):ZMod M) = a := by rw [Nat.cast_sub h]; abel
      simpa only [he] using (contains hf (n := X) (m := X+H) (d := H-u)
        (by omega) (a-(H:ZMod M)+(u:ZMod M)))

omit [NeZero M] in
theorem lower_cover {f : ZMod M → ℝ} (hf : ∀ x, 0 ≤ f x) (a : ZMod M) (h : H ≤ X) :
    ∑ u ∈ range H, total (X-H) (a+(u:ZMod M)) f ≤ (H:ℝ) * total X a f := by
  calc
    _ ≤ ∑ _ ∈ range H, total X a f := by
      refine sum_le_sum fun u hu => ?_
      have := mem_range.mp hu
      exact contains (d := u) hf (by omega) a
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem square_total {P : ZMod M → E} (hp : Band T P) (hh : 0 < H)
    (ht : T^2 ≤ (H:ℝ)) (X : ℕ) (a : ZMod M) :
    |total X a (fun x => ‖P x‖^2) - (X:ℝ) * (𝔼 x, ‖P x‖^2)| ≤
      3 * (H:ℝ) * (𝔼 x, ‖P x‖^2) := by
  let f (x : ZMod M) := ‖P x‖^2
  have hf (x : ZMod M) : 0 ≤ f x := sq_nonneg _
  have h0 : 0 ≤ 𝔼 x, f x := expect_nonneg fun _ _ => hf _
  have hh' : (0:ℝ) < H := Nat.cast_pos.mpr hh
  change |total X a f - (X:ℝ) * (𝔼 x, f x)| ≤ 3 * (H:ℝ) * (𝔼 x, f x)
  refine abs_le.mpr ⟨?_,?_⟩
  · by_cases h : H ≤ X
    · have hl := lower_cover hf a h
      have hu := (abs_le.mp (averaged_square hp hh ht (X-H) a)).1
      rw [Nat.cast_sub h] at hu
      apply (mul_le_mul_iff_right₀ hh').mp
      unfold total f at *
      linarith
    · have h0' : (X:ℝ) ≤ H := by exact_mod_cast le_of_not_ge h
      have h1 : 0 ≤ total X a f := sum_nonneg fun _ _ => hf _
      linarith [mul_le_mul_of_nonneg_right h0' h0, mul_nonneg hh'.le h0]
  · have hu := upper_cover (X := X) (H := H) hf a
    have hl := (abs_le.mp (averaged_square hp hh ht (X+H) (a-H))).2
    rw [Nat.cast_add] at hl
    apply (mul_le_mul_iff_right₀ hh').mp
    unfold total f at *
    linarith

/-- Two-sided interval estimate with explicit endpoint loss 3H/X. -/
theorem square {P : ZMod M → E} (hp : Band T P) (hh : 0 < H)
    (ht : T^2 ≤ (H:ℝ)) (hx : 0 < X) (a : ZMod M) :
    |window X a (fun x => ‖P x‖^2) - (𝔼 x, ‖P x‖^2)| ≤
      (3 * (H:ℝ) / X) * (𝔼 x, ‖P x‖^2) := by
  have hx' := (Nat.cast_pos.mpr hx : (0:ℝ) < X)
  rw [window_div, div_sub' hx'.ne', abs_div, abs_of_pos hx',
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right hx']
  exact square_total hp hh ht _ _

theorem square_real {P : ZMod M → ℝ} (hp : Band T (embed P)) (hh : 0 < H)
    (ht : T^2 ≤ (H:ℝ)) (hx : 0 < X) (a : ZMod M) :
    |window X a (fun x => (P x)^2) - (𝔼 x, (P x)^2)| ≤
      (3 * (H:ℝ) / X) * (𝔼 x, (P x)^2) := by
  simpa only [embed, Complex.norm_real, Real.norm_eq_abs, sq_abs] using square hp hh ht hx a

end HypercubeSieve.Spacing
