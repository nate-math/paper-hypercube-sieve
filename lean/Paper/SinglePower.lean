module

public import Paper.Reciprocal
public import Paper.Subpower

/-! Three equivalent statements of the unrestricted subpower question. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

open Filter Real Asymptotics ProgressionSieve
open scoped Topology

def Subpower : Prop := ∀ p : Scales, p.logY =o[atTop] p.logX →
  Tendsto (p.err allTests) atTop (𝓝 0)

def SinglePower : Prop :=
  ∃ R : ℝ, 1 ≤ R ∧ limsup (fun n : ℕ => delta allTests n ((n:ℝ)^(1/R))) atTop < 1

theorem fixed_iff : FixedGap ↔ SinglePower := by
  constructor
  · rintro ⟨R,ε,hR,hε,h⟩
    refine ⟨R,hR,lt_of_le_of_lt (limsup_le_of_le ?_ h) (by linarith)⟩
    exact (isBoundedUnder_of_eventually_ge (a := (0:ℝ))
      (Eventually.of_forall fun _ => delta_nonneg _ _ _)).isCoboundedUnder_le
  · rintro ⟨R,hR,h⟩
    obtain ⟨b,hb,hb'⟩ := exists_between h
    refine ⟨R,1-b,hR,by linarith,?_⟩
    have ht := eventually_lt_of_limsup_lt hb (isBoundedUnder_of_eventually_le (a := (1:ℝ))
      (Eventually.of_forall fun _ => delta_one _ _ _))
    unfold gapAt
    filter_upwards [ht] with n hn
    rw [sub_sub_cancel]
    exact hn.le

theorem Subpower.fixed (h : Subpower) : FixedGap := by
  by_contra hf
  have bad (n : ℕ) : ∃ X : ℕ, n ≤ X ∧ 2 ≤ (X:ℝ)^(1/((n:ℝ)+1)) ∧
      (X:ℝ)^(1/((n:ℝ)+1)) ≤ X ∧ 1/2 < delta allTests X ((X:ℝ)^(1/((n:ℝ)+1))) := by
    let R := (n:ℝ)+1
    have hr : 1 ≤ R := le_add_of_nonneg_left (by positivity)
    have hr' : 0 < R := zero_lt_one.trans_le hr
    have hn : ¬ gapAt R (1/2) := fun hg => hf ⟨R,1/2,hr,by norm_num,hg⟩
    unfold gapAt at hn
    obtain ⟨X,hX,hbad⟩ := frequently_atTop.mp (not_eventually.mp hn)
      (max n ⌈(2:ℝ)^R⌉₊)
    obtain ⟨hx,hx'⟩ := max_le_iff.mp hX
    have hs := (Nat.le_ceil ((2:ℝ)^R)).trans (Nat.cast_le.mpr hx')
    have h1 : (1:ℝ) ≤ X := (one_le_rpow (by norm_num) hr'.le).trans hs
    have h2 : 2 ≤ (X:ℝ)^(1/R) := by
      have he := rpow_le_rpow (by positivity) hs (one_div_nonneg.mpr hr'.le)
      rwa [← rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_one_div_cancel hr'.ne', rpow_one] at he
    refine ⟨X,hx,h2,Real.rpow_le_self_of_one_le h1 (one_div_le_one_div_of_le zero_lt_one hr |>.trans
      (by norm_num)),?_⟩
    change 1/2 < delta allTests X ((X:ℝ)^(1/R))
    linarith only [lt_of_not_ge hbad]
  choose X hx hy hu hb using bad
  let p : Scales := ⟨X, fun n => (X n:ℝ)^(1/((n:ℝ)+1)),
    tendsto_atTop_mono hx tendsto_id,hy,hu⟩
  have ho : p.logY =o[atTop] p.logX := by
    refine isLittleO_iff.mpr fun δ hδ => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/δ))] with n hn
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (p.lypos n),abs_of_pos (p.lxpos n)]
    change log ((X n:ℝ)^(1/((n:ℝ)+1))) ≤ δ * log (X n)
    have hX : (0:ℝ) < X n := (p.ypos n).trans_le (p.upper n)
    rw [log_rpow hX]
    apply mul_le_mul_of_nonneg_right _ (p.lxpos n).le
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    linarith [(div_le_iff₀ hδ).mp hn]
  obtain ⟨n,hn⟩ := ((tendsto_order.mp (h p ho)).2 _ (by norm_num : (0:ℝ)<1/2)).exists
  exact (hb n).not_ge hn.le

theorem Reciprocal.subpower (h : Reciprocal) : Subpower := by
  obtain ⟨C,hC,h⟩ := h
  intro p hp
  have hg := p.ratio_grows hp
  have hzero : Tendsto (fun n => C/p.ratio n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hzero (Eventually.of_forall fun _ => delta_nonneg _ _ _) ?_
  filter_upwards [hg.eventually (eventually_ge_atTop C)] with n hn
  have hb : 0 ≤ C / p.ratio n := div_nonneg (by linarith) (by linarith)
  apply delta_le hb
  intro a ha _ z
  refine (h a _ _ _ _ (Nat.factorial_pos _) (grouped_divides ha) (p.lower n) (p.upper n)
    (grouped_size (p.ypos n).le ha) hn z).trans ?_
  exact mul_le_of_le_one_right hb (sub_le_self _ (miss_bounds _ _ _).1)

/-- Unconditional equivalence. No individual assertion is assumed or concluded. -/
theorem equivalent :
    (Subpower ↔ SinglePower) ∧ (SinglePower ↔ Reciprocal) ∧ (Reciprocal ↔ Subpower) :=
  ⟨⟨fun h => fixed_iff.mp h.fixed, fun h => (fixed_iff.mpr h).reciprocal.subpower⟩,
   ⟨fun h => (fixed_iff.mpr h).reciprocal, fun h => fixed_iff.mp h.subpower.fixed⟩,
   ⟨fun h => h.subpower, fun h => h.fixed.reciprocal⟩⟩

end HypercubeSieve.Amplify
