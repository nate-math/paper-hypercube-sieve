module

public import Paper.Sandwich
public import Paper.BitMoment

/-! The squared error of the two polynomials is controlled by two moments. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable (π : ∀ i, Law (α i)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]


def mass (V : World α → F) (b : ℝ) :=
  ∑ S, Real.exp (b * S.card) * energy π V S

theorem tail_square {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (V : World α → F) (g : Finset ι → World α → G)
    (hg : ∀ S, Pure π S (g S)) {L b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ S : Finset ι, (S.card:ℝ) ≤ L → ∀ x, g S x = 0)
    (hc : ∀ S x, ‖g S x‖ ≤ 2 * ‖part π V S x‖) :
    ((law π).mean fun x => ‖∑ S, g S x‖^2) ≤ 4 * Real.exp (-(b*L)) * mass π V b := by
  rw [parseval π g hg, mass,mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases h : (S.card:ℝ) ≤ L
  · simp only [hl S h, norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Law.const]
    exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (energy_nonneg _ _ _))
  have he : 1 ≤ Real.exp (-(b*L)) * Real.exp (b * S.card) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hb])
  calc
    _ ≤ 4 * energy π V S := by
      rw [energy,← Law.mul]
      refine (law π).mono fun x => ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (hc S x) 2).trans_eq (by ring)
    _ ≤ 4 * (Real.exp (-(b*L)) * Real.exp (b * S.card)) * energy π V S :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) he) (energy_nonneg _ _ _)
    _ = _ := by ring

namespace Mask

variable {s : Family α} {L T : ℝ} (a : Mask s L T F)

theorem tail_D {b : ℝ} (hb : 0 ≤ b) :
    ((law π).mean fun x => (a.D π x)^2) ≤
      4 * Real.exp (-(b*L)) * mass π (a.row ∘ s.rank) b := by
  simp_rw [← sq_abs (a.D π _), ← Real.norm_eq_abs]
  refine tail_square π _ _ (a.pure_high π) hb ?_ ?_
  · exact fun S h x => by simp [highPiece,h.not_gt]
  intro S x
  unfold highPiece
  split
  · rw [piece]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (a.size _) (norm_nonneg _))
  · simp

theorem tail_Z {b : ℝ} (hb : 0 ≤ b) :
    ((law π).mean fun x => ‖a.Z π x‖^2) ≤ 4 * Real.exp (-(b*L)) * mass π s.hit b := by
  refine tail_square π _ _ (a.pure_vector π) hb ?_ ?_
  · exact fun S h x => by simp [vector,h.not_gt]
  intro S x
  unfold vector
  split
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (a.size _) (norm_nonneg _)
  · simp

theorem bound {k : ℕ} (hk : 2*T ≤ k) {b C : ℝ} (hb : 0 ≤ b)
    (hg : mass π (a.row ∘ s.rank) b ≤ C) (hu : mass π s.hit b ≤ C) :
    Sandwich k (law π) s.hit (16 * Real.exp (-(b*L)) * C) (a.lower π) (a.upper π) := by
  obtain ⟨ha,ha'⟩ := a.degree π hk
  refine ⟨ha,ha',fun x => (a.sandwich π x).1,fun x => (a.sandwich π x).2,?_⟩
  unfold upper
  simp only [add_sub_cancel_left,Law.mul,Law.add]
  have hd := (a.tail_D π hb).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hz := (a.tail_Z π hb).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  linarith

end Mask

namespace Family
variable (s : Family α)

def labelOne (j : ℕ) : ℝ := if j < s.m then 1 else 0

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] in
theorem one : s.labelOne ∘ s.rank = s.hit := rfl

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] in
theorem unitOne (j : ℕ) (_ : j ≤ s.m) : ‖s.labelOne j‖ ≤ 1 := by
  unfold labelOne
  split <;> simp

variable {w k : ℕ} {β Q δ : ℝ}

theorem sandwich (hw : 1 ≤ w) (hs : s.width w) (hb : Good β)
    (hq : 0 < Q) (hd : 0 < δ) (hd' : δ ≤ 1) (hk : 2*(Q+w) ≤ k)
    (hn : 32 * (harmonic w)^2 * (w/Q) ≤ δ^2) :
    ∃ a b, Sandwich k (law π) s.hit
      (16 * Real.exp (-(β/w*((1-δ)*Q))) * (K β * s.prob π)) a b := by
  let A := Mask.smooth s hs hq hd'
    (Cutoff.narrow_of_harmonic hw hd hd' (by positivity) hn)
  refine ⟨_,_,A.bound π hk (div_nonneg hb.1.le (by positivity)) ?_ ?_⟩
  · exact s.moment π hw hs hb _ A.unit A.miss
  · exact s.moment π hw hs hb s.labelOne s.unitOne (by simp [labelOne])

theorem bit_sandwich (t : Family (fun _ : ι => Bool))
    (hw : 1 ≤ w) (hs : t.width w) (hb : Good β)
    (hq : 0 < Q) (hd : 0 < δ) (hd' : δ ≤ 1) (hk : 2*(Q+w) ≤ k)
    (hn : 32 * (harmonic w)^2 * (w/Q) ≤ δ^2) :
    ∃ a b, Sandwich k (law fair) t.hit
      (16 * Real.exp (-(2*β/w*((1-δ)*Q))) * (K β * t.prob fair)) a b := by
  let A := Mask.smooth t hs hq hd'
    (Cutoff.narrow_of_harmonic hw hd hd' (by positivity) hn)
  refine ⟨_,_,A.bound fair hk (div_nonneg (mul_nonneg (by norm_num) hb.1.le)
    (by positivity)) ?_ ?_⟩
  · exact t.bit_moment hw hs hb _ A.unit A.miss
  · exact t.bit_moment hw hs hb t.labelOne t.unitOne (by simp [labelOne])

end Family
end HypercubeSieve.Product
