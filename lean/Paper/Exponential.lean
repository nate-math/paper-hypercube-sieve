module

public import Paper.Scale
public import Paper.RankRate

/-! The interval theorem with a single constant uniform in all system data. -/

@[expose] public section
noncomputable section
open Finset

namespace HypercubeSieve

open Spacing

variable {M X r : ℕ} [NeZero M] {Y β γ u c C : ℝ}

theorem Scale.collect {p D E L : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ C)
    (hd : 0 ≤ D) (hd' : D ≤ 6 * E) (he : E ≤ 1) (he' : 0 ≤ E)
    (hl : L⁻¹ ≤ E) :
    3 * D * (p * (1-p)) + (2 + 8 * D) * (8 * ((C * p) / L)) ≤
      (18 + 400 * C) * p * E := by
  rw [div_eq_mul_inv]
  calc
    _ ≤ 3 * (6 * E) * p + 50 * (8 * (C * p * E)) := by
      refine add_le_add ?_ ?_
      · exact (mul_le_mul_of_nonneg_left (by nlinarith : p * (1-p) ≤ p)
          (by positivity : 0 ≤ 3 * D)).trans
            (mul_le_mul_of_nonneg_right (by linarith) hp)
      · refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
            (mul_nonneg hK hp)) (by norm_num)) (by positivity : 0 ≤ 2 + 8 * D)).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

namespace System

variable (s : System M)

theorem large_moduli (hy : 1 < Y) (hx : Y ≤ (X:ℝ)) (hs : s.bounded Y) (hb : s.allows β C)
    (hr : 1 ≤ r) (hrank : s.rankBound r) (hg : 0 < γ) (hc : 0 < c) (hc' : c < 1)
    (hu : 0 < u) (hu' : 2*u = 1-c) (hrate : γ ≤ β*u*(1-c))
    (hy' : 2*γ/c ≤ Real.log Y) (hmin : 4/c ≤ rho X Y)
    (hlarge : 32/(u*c^2) * (harmonic r)^2 ≤ rho X Y) (x : ZMod M) :
    |window X x s.hit - s.p| ≤ (18 + 400 * C) * s.p * Real.exp (-(γ * rho X Y)) := by
  have hq := Real.one_lt_exp_iff.mpr (mul_pos hu (Real.log_pos (hy.trans_le hx)))
  have hX := Nat.cast_pos.mp (zero_lt_one.trans (hy.trans_le hx))
  exact (s.smooth_compare_at hy hs hb hr hrank hq hc hc'.le (Scale.taper hy hx hu hc hlarge)
    hX x).trans (Scale.collect s.p_nonneg (zero_le_one.trans (allows.bounds s hb).2) (loss_nonneg _ _)
      (Scale.saving hy hx hmin hc hu hu' hy') (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_pos hg (rho_pos hy hx)).le)) (Real.exp_pos _).le
          (Scale.spectral hy hx hrate))

theorem small_moduli {N : ℕ} (hy : 2 ≤ Y) (hx : Y ≤ (X:ℝ)) (hs : s.bounded Y)
    (hN : Y ≤ (N:ℝ)) (hg : γ ≤ Real.log 2) (x : ZMod M) :
    |window X x s.hit - s.p| ≤ N.factorial * s.p * Real.exp (-(γ * rho X Y)) := by
  have hy' : 1 < Y := by linarith
  have hx' := zero_lt_one.trans (hy'.trans_le hx)
  refine (s.bounded_period hs hN (Nat.cast_pos.mp hx') x).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_log hx', ← Real.exp_neg]
  have := s.p_nonneg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, neg_le_neg_iff, mul_comm γ, ← rho_mul X hy']
  exact mul_le_mul_of_nonneg_left (hg.trans (Real.log_le_log (by norm_num) hy))
    (rho_pos hy' hx).le

end System

theorem interval_at (D : ℝ) (hg : 0 < γ) (hlog : γ ≤ Real.log 2)
    (hc : 0 < c) (hc' : c < 1) (hu : 0 < u) (hu' : 2*u = 1-c)
    (hrate : γ ≤ β*u*(1-c)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℕ} [NeZero M] (s : System M) {X : ℕ} {Y : ℝ} {r : ℕ},
      2 ≤ Y → Y ≤ (X:ℝ) → s.bounded Y → 1 ≤ r → s.rankBound r → s.allows β D →
      C * (harmonic r)^2 ≤ rho X Y → ∀ x : ZMod M,
      |window X x s.hit - s.p| ≤ C * s.p * Real.exp (-(γ * rho X Y)) := by
  let N := ⌈Real.exp (2*γ/c)⌉₊
  let C := max (max 1 (N.factorial:ℝ)) (max (18 + 400 * D) (max (4/c) (32/(u*c^2))))
  have hC : 1 ≤ C ∧ (N.factorial:ℝ) ≤ C ∧ (18 + 400 * D) ≤ C ∧ 4/c ≤ C ∧
      32/(u*c^2) ≤ C := by
    unfold C
    simp only [le_max_iff, le_refl, true_or, or_true, and_true]
  obtain ⟨hone,hN,hK,hmin,hlarge⟩ := hC
  refine ⟨C,hone,?_⟩
  intro M inst s X Y r hy hx hs hr hrank hb h x
  have hmul (a : ℝ) (ha : a ≤ C) :
      a * s.p * Real.exp (-(γ * rho X Y)) ≤ C * s.p * Real.exp (-(γ * rho X Y)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha s.p_nonneg) (Real.exp_pos _).le
  by_cases hy' : 2*γ/c ≤ Real.log Y
  · have h₁ := (le_mul_of_one_le_right (zero_le_one.trans hone)
      (one_le_pow₀ (harmonic_one_le hr) (n := 2))).trans h
    exact (s.large_moduli (by linarith) hx hs hb hr hrank hg hc hc' hu hu' hrate hy'
      (hmin.trans h₁) ((mul_le_mul_of_nonneg_right hlarge (sq_nonneg _)).trans h) x).trans
        (hmul _ hK)
  · have hny := ((Real.log_le_iff_le_exp (by linarith : 0 < Y)).mp
      (le_of_not_ge hy')).trans (Nat.le_ceil _)
    exact (s.small_moduli hy hx hs hny hlog x).trans (hmul _ hN)

/-- Uniform relative error for the hit probability. The constant is
chosen before the period, the list, both scales, the rank and the start. -/
theorem interval (hg : 0 < γ) (hg' : γ < betaStar/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℕ} [NeZero M] (s : System M) {X : ℕ} {Y : ℝ} {r : ℕ},
      2 ≤ Y → Y ≤ (X:ℝ) → s.bounded Y → 1 ≤ r → s.rankBound r →
      C * (harmonic r)^2 ≤ rho X Y → ∀ x : ZMod M,
      |window X x s.hit - s.p| ≤ C * s.p * Real.exp (-(γ * rho X Y)) := by
  obtain ⟨β,c,u,hb,hc,hc',hu,hu',hrate⟩ := Scale.choose hg hg'
  obtain ⟨C,hC,h⟩ := interval_at (K β) hg (by linarith [betaStar_lt_log_two]) hc hc' hu hu' hrate
  refine ⟨C,hC,?_⟩
  intro M inst s X Y r hy hx hs hr hrank
  exact h s hy hx hs hr hrank (Or.inl ⟨hb,rfl⟩)

/-- Sharper rate for each fixed rank. -/
theorem interval_rank (hr : 1 ≤ r) (hg : 0 < γ) (hg' : γ < betaRank r/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℕ} [NeZero M] (s : System M) {X : ℕ} {Y : ℝ},
      2 ≤ Y → Y ≤ (X:ℝ) → s.bounded Y → s.rankBound r →
      C * (harmonic r)^2 ≤ rho X Y → ∀ x : ZMod M,
      |window X x s.hit - s.p| ≤ C * s.p * Real.exp (-(γ * rho X Y)) := by
  obtain ⟨β,c,u,hb,hc,hc',hu,hu',hrate⟩ := Scale.choose_under hg hg'
  obtain ⟨C,hC,h⟩ := interval_at (rankK r β) hg (by linarith [(betaRank_bounds hr).2])
    hc hc' hu hu' hrate
  refine ⟨C,hC,?_⟩
  intro M inst s X Y hy hx hs hrank
  exact h s hy hx hs hr hrank (Or.inr ⟨r,hr,hrank,(goodRank_iff hr).mpr hb,rfl⟩)

end HypercubeSieve
