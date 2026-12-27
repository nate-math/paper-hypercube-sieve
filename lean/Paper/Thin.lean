module

public import Paper.Trials

/-! Conditioning on positive counts and thinning to a smaller Poisson mean. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real
variable {ι Ω : Type*} [Fintype Ω]
    {μ : Law Ω} {S : Finset ι} {b : ι → Ω → ℝ} {p : ι → ℝ} {d : ℕ}
    {ε x y e : ℝ}

def ratioBit (p : ι → ℝ) (b : ι → Ω → ℝ) (i : ι) (ω : Ω) := b i ω / p i
def times (p : ι → ℝ) (x y : ℝ) (i : ι) := y/x * rate (p i)

theorem exp_rate {p : ℝ} (hp : p < 1) : 1-Real.exp (-rate p) = p := by
  rw [rate,neg_neg,Real.exp_log (sub_pos.mpr hp)]
  ring

namespace Trials

theorem input (h : Trials μ S b p d ε) (hp : ∀ i ∈ S, 0 < p i) (hu : ∀ i ∈ S, p i < 1)
    (hx : 0 < x) (hy : 0 ≤ y) (he : y ≤ x) :
    Input μ S (ratioBit p b) (times p x y) d ε where
  close R hR hc := by
    have hv : 0 < ∏ i ∈ R, p i := prod_pos fun i hi => hp i (hR hi)
    have hg : joint (ratioBit p b) R =
        fun ω => (1 / (∏ i ∈ R, p i)) * joint b R ω := by
      ext ω
      unfold joint ratioBit
      rw [prod_div_distrib,one_div,div_eq_inv_mul]
    have ha := (h.intersect R hR hc).mul (show 0 ≤ 1 / (∏ i ∈ R, p i) by positivity)
    rw [one_div_mul_cancel hv.ne'] at ha
    rw [hg,Law.mul]
    exact ha
  sizes i hi := mul_nonneg (div_nonneg hy hx.le) (h.rate_nn hi)
  nonneg i hi ω := div_nonneg (h.bit hi ω).1 (hp i hi).le
  cap i hi ω := by
    have hts : times p x y i ≤ rate (p i) :=
      mul_le_of_le_one_left (h.rate_nn hi) ((div_le_one hx).mpr he)
    have hb : 1-Real.exp (-times p x y i) ≤ p i :=
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hts)) _).trans_eq (exp_rate (hu i hi))
    unfold ratioBit
    have hpi := hp i hi
    refine (mul_le_mul_of_nonneg_left hb (div_nonneg (h.bit hi ω).1 hpi.le)).trans ?_
    rw [div_mul_cancel₀ _ hpi.ne']
    exact (h.bit hi ω).2

theorem transfer (h : Trials μ S b p d ε) (hp : ∀ i ∈ S, 0 < p i)
    (hu : ∀ i ∈ S, p i < 1) (he : 0 ≤ ε)
    (hs : ∑ i ∈ S, rate (p i) = x) (hx : 0 < x) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hd : 2*y ≤ d) {lo hi : ℝ → ℝ} (bounds : ZeroBounds d x y e lo hi) :
    |μ.mean (missed S b) - refMass S p| ≤ e + transferCost d ε x := by
  have hi' := h.input hp hu hx hy hxy
  obtain ⟨w,a,L⟩ := hi'.lift (Subset.refl S)
  have ht : ∑ i ∈ S, times p x y i = y := by
    simp only [times, ← mul_sum, hs, div_mul_cancel₀ _ hx.ne']
  rw [mass_sum hu,hs]
  refine L.compare he ht hy hxy hd bounds h.nonneg ?_ ?_
  · intro ω
    rw [L.zero]
    refine prod_le_prod₀ (fun _ hi => sub_nonneg.mpr (h.bit hi ω).2) fun i hi => ?_
    apply sub_le_sub_left
    have hts : times p x y i ≤ rate (p i) :=
      mul_le_of_le_one_left (h.rate_nn hi) ((div_le_one hx).mpr hxy)
    have hb : 1-Real.exp (-times p x y i) ≤ p i :=
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hts)) _).trans_eq (exp_rate (hu i hi))
    exact (mul_le_mul_of_nonneg_left hb (hi'.nonneg i hi ω)).trans_eq
      (div_mul_cancel₀ _ (hp i hi).ne')
  · intro eq ω
    subst y
    rw [L.zero]
    refine prod_congr rfl fun i hi => ?_
    rw [times, div_self hx.ne',one_mul,exp_rate (hu i hi),ratioBit,
      div_mul_cancel₀ _ (hp i hi).ne']

end Trials


end HypercubeSieve.Counts
