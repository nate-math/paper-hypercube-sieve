module

public import Paper.ZeroBounds
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Conditional count laws and convolution of all their binomial moments. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Finset.Nat

structure Represents (w a : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ w n
  moment : ∀ j, HasSum (fun n => w n * n.choose j) (a j)
  unit : a 0 = 1

def conv (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ ij ∈ antidiagonal n, a ij.1 * b ij.2

@[simp] theorem atZero_zero : atZero 0 = 1 := rfl
@[simp] theorem atZero_succ (n : ℕ) : atZero (n+1) = 0 := by simp [atZero]
@[simp] theorem conv_zero (a b : ℕ → ℝ) : conv a b 0 = a 0 * b 0 := by simp [conv]

theorem Represents.zero : Represents atZero atZero where
  nonneg := by rintro (_|n) <;> simp
  moment j := by
    refine (hasSum_ite_eq 0 (atZero j)).congr_fun fun n => ?_
    cases n with
    | zero => cases j <;> simp
    | succ n => simp
  unit := rfl

theorem Represents.poisson {x : ℝ} (hx : 0 ≤ x) : Represents (poisson x) (fac x) :=
  ⟨poisson_nn hx,binomial_mean x,fac_zero x⟩

def mix (x : ℝ) (w : ℕ → ℝ) (n : ℕ) := atZero n + x * (w n - atZero n)

theorem Represents.mix_count {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (he : t * (1-Real.exp (-x)) ≤ 1) :
    Represents (mix t (Counts.poisson x)) (mix t (fac x)) where
  nonneg n := by
    cases n with
    | zero => rw [mix,poisson_zero,atZero_zero]; nlinarith
    | succ n =>
      simp only [mix,atZero_succ,sub_zero,zero_add]
      exact mul_nonneg ht (poisson_nn hx _)
  moment j := by
    have a := Represents.zero.moment j
    exact (a.add (((binomial_mean x j).sub a).mul_left t)).congr_fun fun n => by
      unfold mix
      ring
  unit := by simp [mix]

private theorem has_conv {f g : ℕ → ℝ} {x y : ℝ} (hf : HasSum f x)
    (hg : HasSum g y) : HasSum (conv f g) (x*y) := by
  have h := summable_sum_mul_antidiagonal_of_summable_norm'
    hf.summable.norm hf.summable hg.summable.norm hg.summable
  rw [← hf.tsum_eq, ← hg.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.summable.norm hg.summable.norm]
  exact h.hasSum

namespace Represents
variable {u v a b : ℕ → ℝ}

theorem add_counts (ha : Represents u a) (hb : Represents v b) :
    Represents (conv u v) (conv a b) where
  nonneg _ := sum_nonneg fun _ _ => mul_nonneg (ha.nonneg _) (hb.nonneg _)
  moment j := by
    have h := hasSum_sum (s := antidiagonal j) fun kl _ =>
      has_conv (ha.moment kl.1) (hb.moment kl.2)
    refine h.congr_fun fun n => ?_
    simp only [conv, sum_mul]
    rw [sum_comm (s := antidiagonal j)]
    refine sum_congr rfl fun ⟨x,y⟩ hxy => ?_
    have he : x+y=n := mem_antidiagonal.mp hxy
    conv_lhs => rw [← he, Nat.add_choose_eq]
    rw [Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun ij _ => by rw [Nat.cast_mul]; ring
  unit := by simp [ha.unit,hb.unit]

theorem mean {d : ℕ} {f : ℝ → ℝ} (ha : Represents u a) (hf : Poly d f) :
    HasSum (fun n : ℕ => u n * f n) (∑ j ∈ range (d+1), coeff f j * a j) := by
  refine (hasSum_sum (s := range (d+1)) fun j _ =>
    (ha.moment j).mul_left (coeff f j)).congr_fun fun n => ?_
  rw [hf.newton n,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

def eval (d : ℕ) (f : ℝ → ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (d+1), coeff f j * a j

theorem bounds {d : ℕ} {f g : ℝ → ℝ} (ha : Represents u a)
    (hf : Poly d f) (hg : Poly d g)
    (lf : ∀ n : ℕ, f n ≤ atZero n) (ug : ∀ n : ℕ, atZero n ≤ g n) :
    eval d f a ≤ u 0 ∧ u 0 ≤ eval d g a := by
  have h := hasSum_ite_eq 0 (u 0)
  have e : ∀ n, u n * atZero n = if n=0 then u 0 else 0 := by
    rintro (_|n) <;> simp
  rw [eval,eval,← (ha.mean hf).tsum_eq,← (ha.mean hg).tsum_eq]
  have he := h.congr_fun e
  constructor
  · exact le_trans (Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (lf n) (ha.nonneg n)) (ha.mean hf).summable
      he.summable) he.tsum_eq.le
  · exact le_trans he.tsum_eq.symm.le (Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (ug n) (ha.nonneg n)) he.summable
      (ha.mean hg).summable)

end Represents


end HypercubeSieve.Counts
