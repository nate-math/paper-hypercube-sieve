module

public import Paper.Amplification

/-! Monotonicity and scale selection for a single fixed power. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

open Filter Real ProgressionSieve
variable {X m : ℕ} {Y Z R ε : ℝ}

theorem delta_increases (hx : 0 < X) (hy : 1 ≤ Y) (hz : Y ≤ Z) :
    delta allTests X Y ≤ delta allTests X Z := by
  apply delta_le (delta_nonneg _ _ _)
  intro a h _ z
  have hd := grouped_divides h
  let : NeZero (⌊Y⌋₊.factorial) := ⟨(Nat.factorial_pos _).ne'⟩
  have hs := asSystem_size hd hy (grouped_size (zero_le_one.trans hy) h)
  have hu : (asSystem hd).bounded Z := fun i hi => (hs i hi).trans hz
  rw [gap,periodSet,miss_gap hd hx]
  exact (admits_hit hu).bound (hy.trans hz) hx z

def gapAt (R ε : ℝ) := ∀ᶠ N : ℕ in atTop,
  delta allTests N ((N:ℝ)^(1/R)) ≤ 1 - ε

def FixedGap : Prop := ∃ R ε : ℝ, 1 ≤ R ∧ 0 < ε ∧ gapAt R ε

theorem gap_index (hr : 1 ≤ R) (h : gapAt R ε) :
    ∃ T : ℝ, onset ≤ T ∧ ∀ (X : ℕ) (Y : ℝ), 2 ≤ Y → Y ≤ X → T ≤ rho X Y →
      ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ rho X Y ∧ rho X Y ≤ (m:ℝ)*(8*R) ∧
        delta allTests (short X) (Y^m) ≤ 1-ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hr' : 0 < R := by linarith
  refine ⟨max onset (max (8*R) (16*N)),le_max_left _ _,?_⟩
  intro X Y hy hx ht
  obtain ⟨ho,h8,h16⟩ := (show onset ≤ rho X Y ∧ 8 * R ≤ rho X Y ∧ 16 * N ≤ rho X Y by
    simpa only [max_le_iff] using ht)
  have hs := thirds hy hx ho
  have hl := log_min hy
  have hrho := rho_mul X (by linarith : 1 < Y)
  have hrho' := rho_pos (by linarith : 1 < Y) hx
  have hlarge : N ≤ short X := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hlog := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (short X))
    nlinarith [hs.depth]
  let m := ⌊rho X Y / (4*R)⌋₊
  have hm₁ : (m:ℝ)*(4*R) ≤ rho X Y := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity : 0 ≤ rho X Y / (4*R)))
  have hm₂ : rho X Y ≤ (m:ℝ)*(8*R) := by
    have h' := (div_lt_iff₀ (by positivity : 0 < 4*R)).mp (Nat.lt_floor_add_one (rho X Y/(4*R)))
    dsimp [m]; linarith
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hm₂; norm_num at hm₂; linarith)
  refine ⟨m,hm,by nlinarith [Nat.cast_nonneg (α := ℝ) m],hm₂,?_⟩
  refine le_trans (delta_increases hs.pos (one_le_pow₀ (by linarith : 1 ≤ Y)) ?_) (hN _ hlarge)
  have hy' : 0 < Y := by linarith
  have hn : (0:ℝ) < short X := Nat.cast_pos.mpr hs.pos
  rw [← log_le_log_iff (pow_pos hy' _) (rpow_pos_of_pos hn _),log_pow,log_rpow hn,
    one_div,inv_mul_eq_div,le_div_iff₀ hr']
  nlinarith only [hs.depth,hrho,mul_le_mul_of_nonneg_right hm₁ (by linarith : 0 ≤ log Y)]

theorem gap_log (hε : 0 < ε) (m : ℕ) (d : ℝ)
    (h : ε ≤ constant * exp (-(m:ℝ)*d/64)) :
    (m:ℝ)*d ≤ 64 * (log constant - log ε) := by
  have hc : 0 < constant := (exp_pos 1).trans_le constant_large
  have h' := log_le_log hε h
  rw [log_mul hc.ne' (exp_ne_zero _),log_exp] at h'
  linarith

end HypercubeSieve.Amplify
