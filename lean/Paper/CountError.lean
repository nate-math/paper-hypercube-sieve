module

public import Paper.CountTransfer

/-! Error in transporting a polynomial through the exact or approximate marginals. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real
open Represents

theorem factor_le {x y : ℝ} {d : ℕ} (hy : 0 ≤ y) (hx : y ≤ x) (hd : 2*y ≤ d) :
    Real.exp (4*d) * (∑ j ∈ range (d+1), (fac (2*y) j - atZero j)) ≤
    2 * Real.exp (5*d) * (1-Real.exp (-x)) := by
  have hs := (exp_hasSum (2*y)).summable.sum_le_tsum (range (d+1))
    (fun j _ => fac_nn (by positivity) j)
  rw [(exp_hasSum _).tsum_eq] at hs
  have h0 : ∑ j ∈ range (d+1), atZero j = 1 := by simp [atZero]
  have hp := Real.exp_le_exp.mpr (neg_le_neg hx)
  have h' := Real.exp_pos (-y)
  have h'' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hu : 1-Real.exp (-(2*y)) ≤ 2*(1-Real.exp (-x)) := by
    rw [← mul_neg,show Real.exp (2 * -y) = Real.exp (-y)^2 by
      rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [sq_nonneg (1-Real.exp (-y))]
  rw [sum_sub_distrib,h0]
  calc
    _ ≤ Real.exp (4*d) * (Real.exp (2*y) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hs le_rfl) (Real.exp_pos _).le
    _ = Real.exp (4*d+2*y) * (1-Real.exp (-(2*y))) := by
      rw [mul_sub,Real.exp_add,mul_sub,mul_one,mul_one,mul_assoc,← Real.exp_add (2*y),
        add_neg_cancel,Real.exp_zero,mul_one]
    _ ≤ Real.exp (5*d) * (2*(1-Real.exp (-x))) := by
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hu
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (Real.exp_pos _).le
    _ = _ := by ring

variable {ι Ω : Type*} [Fintype Ω]
    {μ : Law Ω} {S : Finset ι} {u : ι → Ω → ℝ} {t : ι → ℝ} {d : ℕ} {ε : ℝ}
    {w a : Ω → ℕ → ℝ} {x y : ℝ}

def transferCost (d : ℕ) (ε x : ℝ) := ε * (2 * Real.exp (5*d) * (1-Real.exp (-x)))

theorem Lift.transfer (L : Lift μ S u t d ε S w a) (he : 0 ≤ ε)
    (hyt : ∑ i ∈ S, t i = y) (hy : 0 ≤ y) (hx : y ≤ x) (hd : 2*y ≤ d)
    {f : ℝ → ℝ} (hf : Small d f) :
    |μ.mean (fun ω => eval d f (a ω)) - average y f| ≤ transferCost d ε x := by
  rw [eval_mean,average_eq hf.1,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (factor_le hy hx hd) he))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ d := mem_range_succ_iff.mp hj
  rcases j with _|j
  · have h0 (ω : Ω) := (L.valid ω).unit
    simp [h0]
  have h := L.near ∅ (empty_subset _) (disjoint_empty_left S) (j+1) (by simpa using hj')
  simp only [joint, prod_empty, one_mul,hyt,Near] at h
  rw [Law.mul,← mul_sub,abs_mul,atZero_succ,sub_zero]
  refine (mul_le_mul (hf.coeff_le hj') h (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [fac,fac,mul_pow]
  ring
where
  eval_mean : μ.mean (fun ω => eval d f (a ω)) =
      ∑ j ∈ range (d+1), μ.mean (fun ω => coeff f j * a ω j) := by
    unfold eval
    rw [Law.sums]

theorem Lift.compare (L : Lift μ S u t d ε S w a) (he : 0 ≤ ε)
    (hyt : ∑ i ∈ S, t i = y) (hy : 0 ≤ y) (hx : y ≤ x) (hd : 2*y ≤ d)
    {lo hi : ℝ → ℝ} {e : ℝ} (bounds : ZeroBounds d x y e lo hi)
    {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) (hw : ∀ ω, g ω ≤ w ω 0)
    (hexact : x = y → ∀ ω, w ω 0 = g ω) :
    |μ.mean g - Real.exp (-x)| ≤ e + transferCost d ε x := by
  have point (ω : Ω) := (L.valid ω).bounds bounds.smallLo.1 bounds.smallHi.1
    bounds.lower bounds.upper
  have lower : μ.mean (fun ω => eval d lo (a ω)) ≤ μ.mean g := by
    refine μ.mono fun ω => ?_
    rcases bounds.thin with h|h
    · rw [← hexact h]
      exact (point ω).1
    · rw [h]
      simpa [eval,coeff,fwdDiff_iter_eq_sum_shift] using hg ω
  have upper := μ.mono fun ω => (hw ω).trans (point ω).2
  have hp := abs_le.mp (L.transfer he hyt hy hx hd bounds.smallHi)
  have hm := abs_le.mp (L.transfer he hyt hy hx hd bounds.smallLo)
  have hl : average y lo ≤ Real.exp (-x) := by
    rcases bounds.thin with h|h
    · subst x
      exact mean0_le hy bounds.smallLo.1 bounds.lower
    · rw [h,(Mean.const y 0).value]
      exact (Real.exp_pos _).le
  have hh : Real.exp (-x) ≤ average y hi := by
    have h := (Represents.poisson hy).bounds bounds.smallLo.1 bounds.smallHi.1
      bounds.lower bounds.upper
    rw [average_eq bounds.smallHi.1]
    exact (Real.exp_le_exp.mpr (neg_le_neg hx)).trans (by rw [← poisson_zero]; exact h.2)
  rw [abs_le]
  constructor <;> linarith [bounds.estimate]


end HypercubeSieve.Counts
