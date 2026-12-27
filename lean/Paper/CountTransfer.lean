module

public import Paper.CountLaw

/-! Lift approximate intersection counts to approximate Poisson factorial moments. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open Real Finset.Nat

theorem fac_sum (x y : ℝ) (d : ℕ) :
    fac (x+y) d = conv (fac x) (fac y) d := by
  rw [fac,add_pow,sum_div,conv,sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := mem_range_succ_iff.mp hi
  have h : (d.choose i:ℝ) * i.factorial * (d-i).factorial = d.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  unfold fac
  field_simp
  linear_combination x^i*y^(d-i)*h

def Near (ε x y : ℝ) : Prop := |x-y| ≤ ε*y

theorem Near.mul {ε x y : ℝ} (h : Near ε x y) {z : ℝ} (hz : 0 ≤ z) :
    Near ε (z*x) (z*y) := by
  rw [Near,← mul_sub,abs_mul,abs_of_nonneg hz,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h hz

theorem Near.sums {ι : Type*} {ε : ℝ} (S : Finset ι) {f g : ι → ℝ}
    (h : ∀ i ∈ S, Near ε (f i) (g i)) :
    Near ε (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  rw [Near,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum h)

variable {ι Ω : Type*} [Fintype Ω]

def joint (u : ι → Ω → ℝ) (R : Finset ι) (ω : Ω) := ∏ i ∈ R, u i ω

/-- The first condition compares intersections after dividing by their
predicted product probabilities. The empty intersection contributes one. -/
structure Input (μ : Law Ω) (S : Finset ι) (u : ι → Ω → ℝ)
    (t : ι → ℝ) (k : ℕ) (ε : ℝ) : Prop where
  close : ∀ R ⊆ S, R.card ≤ k → Near ε (μ.mean (joint u R)) 1
  sizes : ∀ i ∈ S, 0 ≤ t i
  nonneg : ∀ i ∈ S, ∀ ω, 0 ≤ u i ω
  cap : ∀ i ∈ S, ∀ ω, u i ω * (1-Real.exp (-t i)) ≤ 1

def absent (u : ι → Ω → ℝ) (t : ι → ℝ) (A : Finset ι) (ω : Ω) :=
  ∏ i ∈ A, (1-u i ω * (1-Real.exp (-t i)))

structure Lift (μ : Law Ω) (S : Finset ι) (u : ι → Ω → ℝ)
    (t : ι → ℝ) (k : ℕ) (ε : ℝ) (A : Finset ι) (w a : Ω → ℕ → ℝ) : Prop where
  valid : ∀ ω, Represents (w ω) (a ω)
  zero : ∀ ω, w ω 0 = absent u t A ω
  near : ∀ R ⊆ S, Disjoint R A → ∀ j, R.card + j ≤ k →
    Near ε (μ.mean (fun ω => joint u R ω * a ω j)) (fac (∑ i ∈ A, t i) j)

namespace Input
variable {μ : Law Ω} {S A : Finset ι} {u : ι → Ω → ℝ} {t : ι → ℝ} {k : ℕ} {ε : ℝ}

theorem empty (h : Input μ S u t k ε) :
    Lift μ S u t k ε ∅ (fun _ => atZero) (fun _ => atZero) where
  valid _ := Represents.zero
  zero _ := by simp [absent]
  near R hR _ j hj := by
    cases j with
    | zero => simpa using h.close R hR (by omega)
    | succ j => simp [Near,fac]

theorem step [DecidableEq ι] (h : Input μ S u t k ε) {i : ι} (hi : i ∈ S)
    (hA : i ∉ A) {w a : Ω → ℕ → ℝ} (L : Lift μ S u t k ε A w a) :
    Lift μ S u t k ε (insert i A)
      (fun ω => conv (mix (u i ω) (poisson (t i))) (w ω))
      (fun ω => conv (mix (u i ω) (fac (t i))) (a ω)) where
  valid ω := (Represents.mix_count (h.nonneg i hi ω) (h.sizes i hi)
    (h.cap i hi ω)).add_counts (L.valid ω)
  zero ω := by
    rw [conv_zero,L.zero,absent,absent,prod_insert hA,mix,atZero_zero,poisson_zero]
    ring
  near R hR hdi j hj := by
    obtain ⟨hir,hdis⟩ := disjoint_insert_right.mp hdi
    rw [sum_insert hA,fac_sum]
    unfold conv
    simp only [mul_sum,Law.sums]
    refine Near.sums _ fun ⟨b,c⟩ hbc => ?_
    have he : b+c=j := mem_antidiagonal.mp hbc
    cases b with
    | zero =>
      simp only [mix,atZero_zero,fac_zero,sub_self,mul_zero,add_zero,one_mul]
      exact L.near R hR hdis c (by omega)
    | succ b =>
      have hdis' : Disjoint (insert i R) A := disjoint_insert_left.mpr ⟨hA,hdis⟩
      have hc := L.near (insert i R) (insert_subset hi hR) hdis' c
        (by rw [card_insert_of_notMem hir]; omega)
      have hm := hc.mul (fac_nn (h.sizes i hi) (b+1))
      simp only [mix,atZero_succ,sub_zero,zero_add]
      simp only [joint,prod_insert hir] at hm ⊢
      rw [← Law.mul] at hm
      convert hm using 2
      funext ω
      ring

theorem lift (h : Input μ S u t k ε) (hA : A ⊆ S) :
    ∃ w a, Lift μ S u t k ε A w a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨_,_,h.empty⟩
  | @insert i A hi ih =>
    obtain ⟨iS,AS⟩ := insert_subset_iff.mp hA
    obtain ⟨w,a,L⟩ := ih AS
    exact ⟨_,_,h.step iS hi L⟩

end Input


end HypercubeSieve.Counts
