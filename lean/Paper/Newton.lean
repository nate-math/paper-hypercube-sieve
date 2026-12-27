module

public import Paper.Law
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Real polynomials, their order and the binomial basis on the integers. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


def Poly (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ f = p.eval

def coeff (f : ℝ → ℝ) (j : ℕ) : ℝ := (fwdDiff (1 : ℝ))^[j] f 0

@[simp] theorem coeff_zero (f : ℝ → ℝ) : coeff f 0 = f 0 := rfl

namespace Poly
open Polynomial
variable {k l : ℕ} {f g : ℝ → ℝ}

theorem const (c : ℝ) : Poly k (fun _ => c) := ⟨C c, by simp, by ext; simp⟩

theorem var : Poly 1 (fun x => x) := ⟨X, by simp, by ext; simp⟩

theorem mono (h : Poly k f) (hkl : k ≤ l) : Poly l f := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, hp.trans hkl, rfl⟩

theorem add (hf : Poly k f) (hg : Poly k g) : Poly k (fun x => f x + g x) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p + q, natDegree_add_le _ _ |>.trans (max_le hp hq), by ext; simp⟩

theorem sub (hf : Poly k f) (hg : Poly k g) : Poly k (fun x => f x - g x) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p - q, natDegree_sub_le _ _ |>.trans (max_le hp hq), by ext; simp⟩

theorem mul (hf : Poly k f) (hg : Poly l g) : Poly (k+l) (fun x => f x * g x) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), by ext; simp⟩

theorem scale (hf : Poly k f) (a : ℝ) : Poly k (fun x => a * f x) :=
  ((const (k := 0) a).mul hf).mono (by omega)

theorem div (hf : Poly k f) (a : ℝ) : Poly k (fun x => f x / a) := by
  simp only [div_eq_inv_mul]
  exact hf.scale _

theorem sq (hf : Poly k f) : Poly (k+k) (fun x => f x ^ 2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem shift (hf : Poly k f) (a : ℝ) : Poly k (fun x => f (x + a)) := by
  obtain ⟨p,hp,rfl⟩ := hf
  refine ⟨p.comp (X + C a), ?_, by ext; simp⟩
  have h : (X + C a).natDegree ≤ 1 := by simp
  rw [natDegree_comp]
  exact (Nat.mul_le_mul hp h).trans (by simp)

theorem sums {ι : Type*} (S : Finset ι) {p : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, Poly k (p i)) : Poly k (fun x => ∑ i ∈ S, p i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (k := k) 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem vanishes (hf : Poly k f) {j : ℕ} (h : k < j) : coeff f j = 0 := by
  obtain ⟨p,hp,rfl⟩ := hf
  rw [coeff, fwdDiff_iter_eq_zero_of_degree_lt (hp.trans_lt h)]
  rfl

theorem newton (hf : Poly k f) (n : ℕ) :
    f n = ∑ j ∈ range (k+1), coeff f j * n.choose j := by
  have h := shift_eq_sum_fwdDiff_iter (1:ℝ) f n 0
  simp only [nsmul_eq_mul, mul_one, zero_add] at h
  rw [h]
  simp_rw [coeff, mul_comm ((fwdDiff (1:ℝ))^[_] f 0)]
  rcases le_total n k with h|h
  · exact sum_subset (range_mono (Nat.succ_le_succ h)) fun i _ hi => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega), Nat.cast_zero, zero_mul]
  · exact (sum_subset (range_mono (Nat.succ_le_succ h)) fun i _ hi => by
      rw [show (fwdDiff (1:ℝ))^[i] f 0 = 0 from hf.vanishes (by simp at hi; omega), mul_zero]).symm

end Poly

theorem coeff_bound (f : ℝ → ℝ) {j : ℕ} {M : ℝ} (h : ∀ n : ℕ, n ≤ j → |f n| ≤ M) :
    |coeff f j| ≤ 2^j * M := by
  rw [coeff,fwdDiff_iter_eq_sum_shift]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hs : (∑ i ∈ range (j+1), (j.choose i:ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [← hs, sum_mul]
  refine sum_le_sum fun i hi => ?_
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (h i (by simpa using hi)) (by positivity)


end HypercubeSieve.Counts
