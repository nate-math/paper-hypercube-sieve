module

public import Paper.Accuracy

/-! Conditioning on odd total parity preserves all proper marginals. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Product

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def parity (x : ι → Bool) : ℝ := ∏ i, if x i then (-1:ℝ) else 1

omit [DecidableEq ι] in
theorem parity_abs (x : ι → Bool) : |parity x| = 1 := by
  unfold parity
  rw [abs_prod]
  refine prod_eq_one fun i _ => ?_
  split <;> simp

omit [DecidableEq ι] in
theorem parity_cases (x : ι → Bool) : parity x = 1 ∨ parity x = -1 := by
  rcases le_total 0 (parity x) with h | h
  · exact Or.inl ((abs_of_nonneg h).symm.trans (parity_abs _))
  · have ha := parity_abs x
    rw [abs_of_nonpos h] at ha
    exact Or.inr (by linarith)

theorem parity_mean (hi : 0 < Fintype.card ι) :
    (law (fair (ι := ι))).mean parity = 0 := by
  rw [Law.mean_real]
  simp only [law,parity,← prod_mul_distrib]
  let g := fun i : ι => fun b : Bool => (fair i).mass b * (if b then (-1:ℝ) else 1)
  rw [← Fintype.prod_sum g]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
  exact prod_eq_zero (mem_univ i) (by norm_num [g,fair])

def oddLaw (hi : 0 < Fintype.card ι) : Law (ι → Bool) where
  mass x := (law fair).mass x * (1 - parity x)
  nonneg x := mul_nonneg ((law fair).nonneg x)
    (sub_nonneg.mpr ((le_abs_self _).trans_eq (parity_abs _)))
  total := by
    simp only [mul_sub,mul_one,sum_sub_distrib,← Law.mean_real,Law.total,parity_mean hi,sub_zero]

theorem odd_uniform (hi : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι) :
    Uniform k (oddLaw hi) := by
  intro S hs z
  have hex : ∃ i, i ∉ S := by
    by_contra! h
    have h' : S = univ := eq_univ_of_forall h
    rw [h',card_univ] at hs
    omega
  obtain ⟨i,hiS⟩ := hex
  let g := fun j : ι => fun b : Bool => (fair j).mass b * (if b then (-1:ℝ) else 1) *
      (if j ∈ S then (if b = z j then (1:ℝ) else 0) else 1)
  have hz : (∑ x, (law fair).mass x * parity x * pattern S z x) = 0 := by
    have he (x : ι → Bool) : (law fair).mass x * parity x * pattern S z x =
        ∏ j, g j (x j) := by
      simp only [law,parity,pattern,g,prod_mul_distrib]
      simp
    simp_rw [he]
    rw [← Fintype.prod_sum g]
    exact prod_eq_zero (mem_univ i) (by norm_num [g,hiS,fair])
  rw [← fair_pattern S z,Law.mean_real,Law.mean_real]
  simp only [oddLaw,mul_sub,mul_one,sub_mul,sum_sub_distrib,hz,sub_zero]

def evenEvent (x : ι → Bool) : ℝ := if parity x = 1 then 1 else 0

theorem even_mean (hi : 0 < Fintype.card ι) :
    (law (fair (ι := ι))).mean evenEvent = 1/2 := by
  have he : (evenEvent (ι := ι)) = fun x => (1/2:ℝ)*(1+parity x) := by
    funext x
    rcases parity_cases x with h | h <;> norm_num [evenEvent,h]
  rw [he,Law.mul,Law.add,Law.const,parity_mean hi]
  norm_num

end HypercubeSieve.Product
