module

public import Paper.FixedGap

/-! A gap at a single power gives a uniform relative bound on all integer lists. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

open Real ProgressionSieve
variable {M X m : ℕ} [NeZero M] {Y ε B : ℝ}

theorem relative (s : System M) (hy : 2 ≤ Y) (hx : Y ≤ X) (hs : s.bounded Y)
    (hr : onset ≤ rho X Y) (hm : 0 < m) (hm' : (m:ℝ) ≤ rho X Y)
    (hd : delta allTests (short X) (Y^m) ≤ 1 - ε) (hε : 0 < ε)
    (hb : 64 * (log constant - log ε) ≤ B)
    (hb' : 0 < B) (hlarge : 2*B ≤ m) (z : ZMod M) :
    |Spacing.window X z s.hit - s.p| ≤ 2*B / m * s.p := by
  have hp : 0 < Y := by linarith
  have hx' := Nat.cast_pos.mp (hp.trans_le hx)
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  by_cases h : ∃ x, s.hit x = 1
  swap
  · have hz (x : ZMod M) : s.hit x = 0 :=
      (s.hit_values _).resolve_right (fun e => h ⟨x,e⟩)
    simp [Spacing.window, System.p,hz]
  obtain ⟨x,hx1⟩ := h
  let f := rolling X s.hit
  obtain ⟨a,_,ha⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨b,_,hmin⟩ := exists_min_image univ f univ_nonempty
  have hmean : 𝔼 v, f v = s.p := rolling_mean hx' s.hit
  have hpa : s.p ≤ f a := hmean ▸ expect_le univ_nonempty ha
  have hpb : f b ≤ s.p := hmean ▸ le_expect univ_nonempty hmin
  have hua : 1/Y ≤ f a := (s.p_lower hp hs x hx1).trans hpa
  have hp0 := (by positivity : 0 < 1/Y).trans_le hua
  have hba : 0 ≤ f b := ((admits_hit hs).prob hx' _).1
  let d := (f a - f b) / f a
  have hd1 : d ≤ 1 := div_le_one_of_le₀ (sub_le_self _ hba) hp0.le
  have hgap := amplify_windows s hy hx hs hr hm hm' a b hua hd1 le_rfl
  have he : (m:ℝ) * d ≤ B :=
    (gap_log hε m d ((show ε ≤ 1 - delta allTests (short X) (Y^m) by linarith).trans
      hgap)).trans hb
  have hd' : d ≤ B/m := (le_div_iff₀ hm0).mpr (by linarith)
  have hd2 : B/m ≤ (1:ℝ)/2 := (div_le_iff₀ hm0).mpr (by linarith)
  have hhi : f a - f b ≤ B/m * f a := (div_le_iff₀ hp0).mp hd'
  have hfa : f a ≤ 2*s.p := by
    linarith [mul_le_mul_of_nonneg_right hd2 hp0.le]
  have hza : |f z-s.p| ≤ f a-f b :=
    abs_le.mpr ⟨by linarith [hmin z (mem_univ _)], by linarith [ha z (mem_univ _)]⟩
  refine hza.trans (hhi.trans ?_)
  exact (mul_le_mul_of_nonneg_left hfa (by positivity : 0 ≤ B/m)).trans_eq (by ring)

/-- Uniform relative hit error for lists of integer residue sets. -/
def Reciprocal : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X : ℕ) (Y : ℝ),
    0 < M → Divides a m M → 2 ≤ Y → Y ≤ X →
    (∀ i < m, ((a i).q:ℝ) ≤ Y) → C ≤ rho X Y → ∀ z : ℤ,
    |avg (ProgressionSieve.window X z) (miss a m) - avg (ProgressionSieve.window M 0) (miss a m)| ≤
      C / rho X Y * (1 - avg (ProgressionSieve.window M 0) (miss a m))

theorem FixedGap.reciprocal (h : FixedGap) : Reciprocal := by
  obtain ⟨R, ε,hr,he,h⟩ := h
  obtain ⟨T,hT,h⟩ := gap_index hr h
  let B := max 1 (64 * (log constant-log ε))
  have hb : 1 ≤ B := le_max_left _ _
  have hb' : 0 < B := by linarith
  have hr' : 0 < R := by linarith
  have ht : 1 ≤ T := le_trans (by norm_num [onset] : 1 ≤ onset) hT
  let C := max T (2*B*(8*R))
  refine ⟨C, ht.trans (le_max_left _ _),?_⟩
  intro a j M X Y hM hd hy hx hs hc z
  have hY : 1 < Y := by linarith
  have hx' := Nat.cast_pos.mp ((zero_lt_one.trans hY).trans_le hx)
  obtain ⟨h1,h2⟩ := max_le_iff.mp hc
  obtain ⟨m,hm,hm',hm'',he'⟩ := h X Y hy hx h1
  let : NeZero M := ⟨hM.ne'⟩
  have hs' := asSystem_size hd hY.le hs
  have hlarge : 2*B ≤ m := le_of_mul_le_mul_right (h2.trans hm'') (by positivity)
  rw [miss_gap hd hx',avg_full hd, sub_sub_cancel]
  refine (relative _ hy hx hs' (hT.trans h1) hm hm' he' he (le_max_right _ _) hb' hlarge z).trans ?_
  apply mul_le_mul_of_nonneg_right _ (System.p_nonneg _)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (rho_pos hY hx)]
  have hb'' : 2 * B * (8 * R) ≤ C := le_max_right _ _
  nlinarith only [mul_le_mul_of_nonneg_left hm'' (by positivity : 0 ≤ 2*B),
    mul_le_mul_of_nonneg_right hb'' (Nat.cast_nonneg (α := ℝ) m)]

end HypercubeSieve.Amplify
