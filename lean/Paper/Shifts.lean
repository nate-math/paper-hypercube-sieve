module

public import Paper.Cyclic
public import Paper.Decision

/-!
# Random shifts and mixed differences

A generator h i is fixed in Z/M. A uniform multiple of h i samples
its subgroup. All expectations below are finite.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators symmDiff ComplexConjugate

namespace HypercubeSieve.Cyclic

variable {ι : Type*} [DecidableEq ι] {M : ℕ} [NeZero M]

theorem re_mean {α : Type*} [Fintype α] (f : α → ℂ) :
    (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

theorem mean_wave_dist (k : ZMod M) :
    𝔼 x, ‖1 - wave k x‖^2 = if k ≠ 0 then (2:ℝ) else 0 := by
  have e (x : ZMod M) : ‖1 - wave k x‖^2 = 2 - 2 * (wave k x).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, one_mul,
      Complex.conj_re, ← Complex.sq_norm, wave_norm]
    ring
  simp_rw [e]
  rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect, ← re_mean, wave_mean]
  by_cases hk : k = 0 <;> simp [hk]

section Independent

variable [Fintype ι] {α : Type*} [Fintype α]

theorem mean_prod_univ (f : ι → α → ℝ) :
    𝔼 t : ι → α, ∏ i, f i (t i) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    prod_div_distrib, prod_const, card_univ, Fintype.prod_sum (κ := fun _ : ι => α)]

theorem mean_prod [Nonempty α] (J : Finset ι) (f : ι → α → ℝ) :
    𝔼 t : ι → α, ∏ i ∈ J, f i (t i) = ∏ i ∈ J, 𝔼 a, f i a := by
  have eq (i : ι) :
      (𝔼 a, if i ∈ J then f i a else (1:ℝ)) =
        if i ∈ J then (𝔼 a, f i a) else 1 := by
    by_cases hi : i ∈ J <;> simp [hi]
  have h := mean_prod_univ (fun i a => if i ∈ J then f i a else (1:ℝ))
  simpa only [eq, ← prod_filter, filter_mem_eq_inter, univ_inter] using h

end Independent

/-- Offset of a corner relative to the origin. -/
def offset (h t : ι → ZMod M) (x : Finset ι) := ∑ i ∈ x, h i * t i

theorem signed_wave (h t : ι → ZMod M) (k : ZMod M) (x : Finset ι) :
    (Cube.sign x : ℂ) * wave k (offset h t x) =
      ∏ i ∈ x, -wave (k*h i) (t i) := by
  induction x using Finset.induction_on with
  | empty => simp [offset, Cube.sign]
  | @insert i s hi ih =>
    rw [prod_insert hi, ← ih, show offset h t (insert i s) = h i*t i + offset h t s
        from sum_insert hi, wave_add, wave_mul, Cube.sign, Cube.sign, card_insert_of_notMem hi,
        pow_succ]
    push_cast
    ring

theorem alternating (h t : ι → ZMod M) (k : ZMod M) (J x : Finset ι)
    (hx : Disjoint x J) :
    (∑ A ∈ J.powerset, (Cube.sign (x ∆ A) : ℂ) * wave k (offset h t (x ∆ A))) =
      (∏ i ∈ x, -wave (k*h i) (t i)) * ∏ i ∈ J, (1 - wave (k*h i) (t i)) := by
  simp only [sub_eq_add_neg, prod_one_add, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  have hd := hx.mono_right (mem_powerset.mp hA)
  rw [signed_wave, symmDiff_eq_union hd, prod_union hd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def sample (V : ZMod M → E) (h t : ι → ZMod M) (n : ZMod M) (x : Finset ι) :=
  Cube.sign x • V (n + offset h t x)

theorem face_coef (V : ZMod M → E) (h t : ι → ZMod M) (k : ZMod M)
    (J x : Finset ι) (hx : Disjoint x J) :
    coef (fun n => Cube.face (sample V h t n) J x) k =
      ((∏ i ∈ x, -wave (k*h i) (t i)) * ∏ i ∈ J, (1 - wave (k*h i) (t i))) • coef V k := by
  rw [← alternating h t k J x hx, sum_smul]
  simp only [Cube.face, sample, ← Complex.coe_smul]
  rw [coef_sum J.powerset (fun A n =>
    (Cube.sign (x ∆ A) : ℂ) • V (n + offset h t (x ∆ A)))]
  exact sum_congr rfl fun A _ => by rw [coef_scale, coef_shift, mul_smul]

theorem face_energy (V : ZMod M → E) (h t : ι → ZMod M) (J x : Finset ι) :
    𝔼 n, ‖Cube.face (sample V h t n) J x‖^2 =
      ∑ k, (∏ i ∈ J, ‖1 - wave (k*h i) (t i)‖^2) * ‖coef V k‖^2 := by
  let y := x ∆ (x ∩ J)
  have hd : Disjoint y J := by
    refine disjoint_left.mpr fun i hi hj => ?_
    simp [y, mem_symmDiff, hj] at hi
  have hxy (n : ZMod M) : Cube.face (sample V h t n) J x =
      Cube.face (sample V h t n) J y :=
    (Cube.face_flip _ (inter_subset_right (s₁ := x) (s₂ := J)) x).symm
  simp_rw [hxy]
  rw [parseval (fun n => Cube.face (sample V h t n) J y)]
  refine sum_congr rfl fun k _ => ?_
  rw [face_coef _ _ _ _ _ y hd, norm_smul, norm_mul, norm_prod, norm_prod, prod_pow]
  simp [mul_pow]

variable [Fintype ι]

def active (h : ι → ZMod M) (k : ZMod M) : Finset ι :=
  univ.filter fun i => k*h i ≠ 0

omit [DecidableEq ι] [NeZero M] in
@[simp] theorem mem_active {h : ι → ZMod M} {k : ZMod M} {i : ι} :
    i ∈ active h k ↔ k*h i ≠ 0 := by simp [active]

/-- Only frequencies nontrivial on every tested subgroup survive. -/
theorem averaged_faces (V : ZMod M → E) (h : ι → ZMod M) (J x : Finset ι) :
    𝔼 t, 𝔼 n, ‖Cube.face (sample V h t n) J x‖^2 =
      ∑ k, (if J ⊆ active h k then (2:ℝ)^J.card else 0) * ‖coef V k‖^2 := by
  simp_rw [face_energy, expect_sum_comm, ← expect_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mean_prod J (fun i a => ‖1 - wave (k*h i) a‖^2)]
  simp_rw [mean_wave_dist]
  rw [prod_ite_zero, prod_const]
  simp [Finset.subset_iff]

end HypercubeSieve.Cyclic
