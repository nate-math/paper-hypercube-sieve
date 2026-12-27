module

public import Paper.CountError

/-! Finite indicator families with approximate or exact intersection probabilities. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real

variable {ι Ω : Type*} [Fintype Ω]

def refMass (S : Finset ι) (p : ι → ℝ) := ∏ i ∈ S, (1 - p i)
def missed (S : Finset ι) (b : ι → Ω → ℝ) (ω : Ω) := ∏ i ∈ S, (1 - b i ω)
def rate (p : ℝ) := -Real.log (1-p)

structure Trials (μ : Law Ω) (S : Finset ι) (b : ι → Ω → ℝ)
    (p : ι → ℝ) (d : ℕ) (ε : ℝ) : Prop where
  bits : ∀ i ∈ S, ∀ ω, b i ω = 0 ∨ b i ω = 1
  prob : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1
  intersect : ∀ T ⊆ S, T.card ≤ d →
    Near ε (μ.mean (joint b T)) (∏ i ∈ T, p i)

namespace Trials
variable {μ : Law Ω} {S T : Finset ι} {b : ι → Ω → ℝ} {p : ι → ℝ} {d : ℕ} {ε : ℝ}
variable (h : Trials μ S b p d ε)
include h

theorem restrict (ht : T ⊆ S) : Trials μ T b p d ε :=
  ⟨fun i hi => h.bits i (ht hi),fun i hi => h.prob i (ht hi),
   fun R hR => h.intersect R (hR.trans ht)⟩

theorem bit {i : ι} (hi : i ∈ S) (ω : Ω) : 0 ≤ b i ω ∧ b i ω ≤ 1 := by
  rcases h.bits i hi ω with e|e <;> simp [e]

theorem nonneg (ω : Ω) : 0 ≤ missed S b ω :=
  prod_nonneg fun _ hi => sub_nonneg.mpr (h.bit hi ω).2

theorem single {i : ι} (hi : i ∈ S) (hd : 1 ≤ d) :
    |μ.mean (b i) - p i| ≤ ε * p i := by
  simpa [Near, show joint b {i} = b i by ext; simp [joint]] using h.intersect {i} (singleton_subset_iff.mpr hi) (by simpa using hd)

theorem remove_zero (hd : 1 ≤ d) :
    let A := S.filter (fun i => 0 < p i)
    refMass A p = refMass S p ∧ μ.mean (missed A b) = μ.mean (missed S b) := by
  let A := S.filter (fun i => 0 < p i)
  have z {i : ι} (hi : i ∈ S) (hi' : i ∉ A) : p i = 0 :=
    le_antisymm (le_of_not_gt (fun e => hi' (mem_filter.mpr ⟨hi,e⟩))) (h.prob i hi).1
  refine ⟨prod_subset (filter_subset _ _) fun i hi hi' => by rw [z hi hi',sub_zero],?_⟩
  rw [Law.mean_real,Law.mean_real]
  refine sum_congr rfl fun ω _ => ?_
  rcases (μ.nonneg ω).eq_or_lt with hv|hv
  · rw [← hv,zero_mul,zero_mul]
  refine congrArg (μ.mass ω * ·) (prod_subset (filter_subset _ _) fun i hi hi' => ?_)
  have h0 := h.single hi hd
  rw [z hi hi',mul_zero,sub_zero,abs_nonpos_iff,Law.mean_real] at h0
  have hv' := single_le_sum (s := univ) (f := fun x => μ.mass x * b i x)
    (fun x _ => mul_nonneg (μ.nonneg x) (h.bit hi x).1) (mem_univ ω)
  have hb : b i ω ≤ 0 :=
    le_of_mul_le_mul_left ((hv'.trans_eq h0).trans_eq (mul_zero _).symm) hv
  rw [le_antisymm hb (h.bit hi ω).1,sub_zero]

theorem one {i : ι} (hi : i ∈ S) (h1 : p i = 1) (hd : 1 ≤ d) :
    refMass S p = 0 ∧ μ.mean (missed S b) ≤ ε := by
  classical
  refine ⟨prod_eq_zero hi (by rw [h1,sub_self]),?_⟩
  have hs := h.single hi hd
  rw [h1,mul_one] at hs
  have hm : μ.mean (missed S b) ≤ μ.mean (fun x => 1 - b i x) := by
    refine μ.mono fun x => ?_
    unfold missed
    rw [← mul_prod_erase _ _ hi]
    refine mul_le_of_le_one_right (sub_nonneg.mpr (h.bit hi x).2)
      (prod_le_one₀ ?_ ?_)
    · exact fun _ hj => sub_nonneg.mpr (h.bit (mem_of_mem_erase hj) x).2
    · exact fun _ hj => sub_le_self _ (h.bit (mem_of_mem_erase hj) x).1
  rw [Law.sub, Law.const] at hm
  linarith [(abs_le.mp hs).1]

theorem mass_nn : 0 ≤ refMass S p := prod_nonneg fun i hi => sub_nonneg.mpr (h.prob i hi).2

theorem mass_le : refMass S p ≤ 1 :=
  prod_le_one₀ (fun i hi => sub_nonneg.mpr (h.prob i hi).2)
    (fun i hi => sub_le_self _ (h.prob i hi).1)

theorem rate_nn {i : ι} (hi : i ∈ S) : 0 ≤ rate (p i) :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (h.prob i hi).2)
    (sub_le_self _ (h.prob i hi).1))

omit h in
theorem mass_sum (hlt : ∀ i ∈ S, p i < 1) :
    refMass S p = Real.exp (-(∑ i ∈ S, rate (p i))) := by
  unfold refMass rate
  rw [sum_neg_distrib,neg_neg,Real.exp_sum]
  exact prod_congr rfl fun i hi => (Real.exp_log (sub_pos.mpr (hlt i hi))).symm

end Trials


end HypercubeSieve.Counts
