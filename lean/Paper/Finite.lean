module

public import Paper.Linear
public import Paper.Density

/-!
# The finite arithmetic comparison

Here we instantiate the abstract squared-error lemma. The two samples
are a full period and a sequence of consecutive residues. The latter may
repeat, and can start anywhere. The last result constructs all the
required polynomials from the moduli and the scales.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve

open Spacing

variable {M H X : ℕ} [NeZero M] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : System M} {L T B β Y Q δ : ℝ}

def loss (T : ℝ) (X : ℕ) := 3 * (⌈T^2⌉₊:ℝ) / X

theorem loss_nonneg (T : ℝ) (X : ℕ) : 0 ≤ loss T X := by unfold loss; positivity

theorem loss_le (ht : 1 ≤ T) (X : ℕ) : loss T X ≤ 6 * T^2 / X := by
  unfold loss
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [Nat.ceil_lt_add_one (sq_nonneg T), one_le_pow₀ ht (n := 2)]

namespace Resolution

variable (a : Resolution s L T B E)

theorem envelope_window (hlt : L ≤ T) (hh : 0 < H) (ht : T^2 ≤ (H:ℝ))
    (hx : 0 < X) (x : ZMod M) :
    window X x (budget a.W (s.P L) a.Z) ≤
      (1 + 3*(H:ℝ)/X) * (𝔼 n, budget a.W (s.P L) a.Z n) := by
  have h1 := (abs_le.mp (square_real (a.boundary_band hlt) hh ht hx x)).2
  have h2 := (abs_le.mp (square a.Z_band hh ht hx x)).2
  unfold window at *
  simp only [budget, expect_add_distrib]
  linarith

attribute [local instance] InnerProductSpace.rclikeToReal

include a in
theorem compare {C : ℝ} (hy : 1 < Y) (hs : s.bounded Y) (hb : s.allows β C) (hl : 1 ≤ L)
    (hlt : L ≤ T) (hyt : Y ≤ T) (hx : 0 < X) (x : ZMod M) :
    |window X x s.hit - s.p| ≤
      3 * loss T X * (s.p * (1-s.p)) + (2 + 8 * loss T X) *
        (2 * B^2 * ((C * s.p) / L ^ (β / Real.log Y))) := by
  have ht := hl.trans hlt
  have hd := loss_nonneg T X
  have hp := s.p_nonneg
  have hq := s.p_le
  have hc := (System.allows.bounds s hb).2
  have hf := sub_nonneg.mpr hq
  have hK := zero_le_one.trans hc
  by_cases h : ∃ y, s.hit y = 1
  · obtain ⟨y, h⟩ := h
    have hm := (one_div_le_one_div_of_le (zero_lt_one.trans hy) hyt).trans
      ((s.p_lower (zero_lt_one.trans hy) hs y h).trans (a.mass_W hl))
    have hh := Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le ht) 2)
    have he := linear a.W_band ht (Nat.le_ceil (T^2)) hx x hm
    rw [a.mean_W hl] at he
    have hl' := zero_lt_one.trans_le hl
    refine (squareComparisonMap (fun t : ℕ => x+t) (a.witness hl) univ_nonempty
      (t := range X) ⟨0, mem_range.mpr hx⟩ (p := s.p) rfl (a.mean_W hl) hd he
      (square_real (a.centered_band hl hlt) hh (Nat.le_ceil _) hx x)
      (a.envelope_window hlt hh (Nat.le_ceil _) hx x)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.envelope hy hs hb hl') (by positivity))
  · have he (y : ZMod M) : s.hit y = 0 := (s.hit_values y).resolve_right (not_exists.mp h y)
    simp [window, System.p, he]

end Resolution

namespace System

/-- Explicit bound with either numerical restriction on the exponent. -/
theorem smooth_compare_at {C : ℝ} (s : System M) (hy : 1 < Y) (hs : s.bounded Y) (hb : s.allows β C)
    {r : ℕ} (hr : 1 ≤ r) (hrank : s.rankBound r)
    (hq : 1 < Q) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : 32 * (harmonic r)^2 * (Real.log Y / Real.log Q) ≤ δ^2)
    (hx : 0 < X) (x : ZMod M) :
    |window X x s.hit - s.p| ≤
      3 * loss (Y*Q) X * (s.p * (1-s.p)) + (2 + 8 * loss (Y*Q) X) *
        (8 * ((C * s.p) / (Q ^ (1-δ)) ^ (β / Real.log Y))) := by
  obtain ⟨a⟩ := Resolution.smooth_exists s hy hs hr hrank hq hd hd' hn
  have hL : 1 ≤ Q ^ (1-δ) := Real.one_le_rpow hq.le (sub_nonneg.mpr hd')
  have hq' := zero_lt_one.trans hq
  have hT : Q ^ (1-δ) ≤ Y*Q :=
    (Real.rpow_le_self_of_one_le hq.le (sub_le_self _ hd.le)).trans
      (le_mul_of_one_le_left hq'.le hy.le)
  have hY : Y ≤ Y*Q := le_mul_of_one_le_right (zero_le_one.trans hy.le) hq.le
  simpa only [show (2:ℝ) * 2^2 = 8 by norm_num] using a.compare hy hs hb hL hT hY hx x

/-- Explicit interval bound with an arbitrary admissible scale Q.
There are no analytic or combinatorial inputs. -/
theorem smooth_compare (s : System M) (hy : 1 < Y) (hs : s.bounded Y) (hb : Good β)
    {r : ℕ} (hr : 1 ≤ r) (hrank : s.rankBound r)
    (hq : 1 < Q) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : 32 * (harmonic r)^2 * (Real.log Y / Real.log Q) ≤ δ^2)
    (hx : 0 < X) (x : ZMod M) :
    |window X x s.hit - s.p| ≤
      3 * loss (Y*Q) X * (s.p * (1-s.p)) + (2 + 8 * loss (Y*Q) X) *
        (8 * ((K β * s.p) / (Q ^ (1-δ)) ^ (β / Real.log Y))) :=
  s.smooth_compare_at hy hs (Or.inl ⟨hb,rfl⟩) hr hrank hq hd hd' hn hx x

end System
end HypercubeSieve
