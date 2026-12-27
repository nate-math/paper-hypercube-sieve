module

public import Paper.Transfer
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The prime-power levels of a common period

The bit indexed by p and j (numbered from zero) acts by multiples of
the p-free part of M times p^j. A test of period d dividing M only
reads that bit when j is below the p-adic valuation of d.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve

variable {M d : ℕ} [NeZero M]

theorem period_pos (hd : d ∣ M) : 0 < d :=
  Nat.pos_of_dvd_of_pos hd (NeZero.pos _)

theorem order_dvd (k : ZMod M) : addOrderOf k ∣ M := by
  simpa only [ZMod.card] using (addOrderOf_dvd_card (x := k))

theorem order_pos (k : ZMod M) : 0 < addOrderOf k := period_pos (order_dvd k)

theorem valuation_le (hd : d ∣ M) (p : ℕ) :
    d.factorization p ≤ M.factorization p :=
  (Nat.factorization_le_iff_dvd (period_pos hd).ne' (NeZero.ne M)).mpr hd p

theorem log_divisor (hd : d ∣ M) :
    ∑ p ∈ M.primeFactors, (d.factorization p : ℝ) * Real.log p = Real.log d := by
  have he : (d:ℝ) = ∏ p ∈ M.primeFactors, (p:ℝ)^d.factorization p := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization (period_pos hd).ne').trans
      (prod_subset (Nat.primeFactors_mono hd (NeZero.ne M)) fun p hp hpd => by
        have h : ¬ p ∣ d := fun h => hpd (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp, h, (period_pos hd).ne'⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero])
  rw [he, Real.log_prod (fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp only [Real.log_pow]

abbrev Level (M : ℕ) := Σ p : ↥M.primeFactors, Fin (M.factorization p)

namespace Level

def gen (i : Level M) : ℕ :=
  (M / i.1.val ^ M.factorization i.1.val) * i.1.val ^ i.2.val

def generator (i : Level M) : ZMod M := (gen i : ZMod M)

def bits (M d : ℕ) : Finset (Level M) :=
  univ.filter fun i => i.2.val < d.factorization i.1.val

omit [NeZero M] in
@[simp] theorem mem_bits (i : Level M) : i ∈ bits M d ↔ i.2.val < d.factorization i.1.val := by
  simp [bits]

theorem inessential (hd : d ∣ M) (i : Level M) :
    d ∣ gen i ↔ i ∉ bits M d := by
  have hp := Nat.prime_of_mem_primeFactors i.1.property
  have h1 := (Nat.ordCompl_pos i.1.val (NeZero.ne M)).ne'
  have h2 := pow_ne_zero i.2.val hp.ne_zero
  rw [gen, ← Nat.factorization_le_iff_dvd (period_pos hd).ne' (mul_ne_zero h1 h2),
    Nat.factorization_mul h1 h2, Nat.factorization_ordCompl, hp.factorization_pow,
    Finsupp.le_def, mem_bits, not_lt]
  constructor
  · intro h
    simpa using h i.1.val
  · intro h p
    by_cases he : p = i.1.val
    · simpa [he] using h
    · simpa [Finsupp.erase_ne he, Finsupp.single_eq_of_ne he] using valuation_le hd p

theorem active_order (k : ZMod M) :
    Cyclic.active generator k = bits M (addOrderOf k) := by
  ext i
  rw [Cyclic.mem_active, ← not_iff_not, not_not, ← inessential (order_dvd k),
    addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_comm]
  rfl

omit [NeZero M] in
theorem initial_segment {e a : ℕ} (ha : a ≤ e) (w : ℝ) :
    (∑ i : Fin e, if i.val < a then w else 0) = (a:ℝ)*w := by
  have he : (range e).filter (· < a) = range a := by
    ext i
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => lt_of_lt_of_le h ha
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < a then w else 0), ← sum_filter, he,
    sum_const, card_range, nsmul_eq_mul]

theorem cost (hd : d ∣ M) :
    ∑ i ∈ bits M d, Real.log (i.1.val) = Real.log d := by
  rw [bits, sum_filter, Fintype.sum_sigma, ← log_divisor hd,
    @sum_subtype ℕ ℝ _ (fun p => p ∈ M.primeFactors) inferInstance M.primeFactors (fun _ => Iff.rfl)]
  refine sum_congr rfl fun p _ => ?_
  exact initial_segment (valuation_le hd p.val) (Real.log p.val)

def weight (a : ℝ) (i : Level M) : ℝ := Real.exp (a * Real.log i.1.val) - 1

omit [NeZero M] in
theorem weight_nonneg {a : ℝ} (ha : 0 ≤ a) (i : Level M) : 0 ≤ weight a i :=
  sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha (Real.log_nonneg
    (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors i.1.property).one_lt.le))))

theorem budget (hd : d ∣ M) (a : ℝ) :
    ∏ i ∈ bits M d, (1 + weight a i) = Real.exp (a * Real.log d) := by
  rw [← cost hd, mul_sum, Real.exp_sum]
  exact prod_congr rfl fun i _ => by unfold weight; ring

end Level
end HypercubeSieve
