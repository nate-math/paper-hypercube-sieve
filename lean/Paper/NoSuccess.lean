module

public import Paper.Bernoulli

/-! Application to k-wise independent events on any finite probability space. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real
variable {ι Ω : Type*} [Fintype Ω]

def prob (μ : Law Ω) (E : Set Ω) : ℝ := by
  classical
  exact μ.mean fun x => if x ∈ E then (1:ℝ) else 0

theorem prob_unit (μ : Law Ω) (E : Set Ω) :
    0 ≤ prob μ E ∧ prob μ E ≤ 1 := by
  classical
  unfold prob
  refine ⟨(μ.const 0).symm.le.trans (μ.mono ?_), (μ.mono ?_).trans_eq (μ.const 1)⟩ <;>
    intro x <;> split <;> norm_num

/-- The implied constant in the absolute error is uniform even when
the marginals vary or approach zero. Matching the probabilities of
the all-success intersections is sufficient. -/
theorem no_success (μ : Law Ω) (A : ι → Set Ω) (S : Finset ι) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ T ⊆ S, T.card ≤ k →
      prob μ {ω | ∀ i ∈ T, ω ∈ A i} = ∏ i ∈ T, prob μ (A i)) :
    let F := ∏ i ∈ S, (1 - prob μ (A i))
    |prob μ {ω | ∀ i ∈ S, ω ∉ A i} - F| ≤ 4 * loss * (1-F) / goldenRatio^k := by
  classical
  let b : ι → Ω → ℝ := fun i ω => if ω ∈ A i then 1 else 0
  have hb (i : ι) (x : Ω) : b i x = 0 ∨ b i x = 1 := by
    unfold b; split <;> simp
  have hi (T : Finset ι) :
      prob μ {ω | ∀ i ∈ T, ω ∈ A i} = μ.mean (joint b T) := by
    unfold prob
    refine μ.congr fun ω => ?_
    by_cases e : ∀ i ∈ T, ω ∈ A i
    · rw [ite_eq_left (show ω ∈ {x | ∀ i ∈ T, x ∈ A i} from e)]
      exact (prod_eq_one fun i hi => ite_eq_left (e i hi)).symm
    · rw [ite_eq_right (show ω ∉ {x | ∀ i ∈ T, x ∈ A i} from e)]
      push Not at e
      obtain ⟨i,hT,ha⟩ := e
      exact (prod_eq_zero hT (show b i ω = 0 by simp [b,ha])).symm
  have hn : prob μ {ω | ∀ i ∈ S, ω ∉ A i} = μ.mean (missed S b) := by
    unfold prob
    refine μ.congr fun ω => ?_
    by_cases e : ∀ i ∈ S, ω ∉ A i
    · rw [ite_eq_left (show ω ∈ {x | ∀ i ∈ S, x ∉ A i} from e)]
      exact (prod_eq_one fun i hi => show 1 - b i ω = 1 by simp [b,e i hi]).symm
    · rw [ite_eq_right (show ω ∉ {x | ∀ i ∈ S, x ∉ A i} from e)]
      push Not at e
      obtain ⟨i,hT,ha⟩ := e
      exact (prod_eq_zero hT (show 1-b i ω = 0 by simp [b,ha])).symm
  have hm : Trials μ S b (fun i => prob μ (A i)) k 0 := by
    refine ⟨fun i _ => hb i,fun i _ => prob_unit μ _,fun T hT ht => ?_⟩
    rw [Near, ← hi, h T hT ht,sub_self, abs_zero,zero_mul]
  dsimp only
  rw [hn]
  refine (hm.bounded hk).trans_eq ?_
  rw [neg_mul,mul_comm (Real.log _),Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log goldenRatio_pos,← div_eq_mul_inv]
  rfl


end HypercubeSieve.Counts
