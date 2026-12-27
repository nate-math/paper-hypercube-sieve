module

public import Paper.Factorization
public import Paper.Moment

/-!
# The progression cutoff

A frequency k on a progression of step q becomes q • k. Its order
is the old order divided by its gcd with q. This quotient is exactly
what remains after removing the shared prime-power levels.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve

variable {M d q r : ℕ} [NeZero M] {Q Y δ : ℝ}

namespace Level

open Cutoff

def chains (M : ℕ) : Chains (Level M) ℕ where
  key i := i.1.val
  index i := i.2.val
  unique := by
    rintro ⟨p,i⟩ ⟨p',j⟩ h e
    have he : p = p' := Subtype.ext h
    subst p'
    exact congrArg (Sigma.mk p) (Fin.ext e)

omit [NeZero M] in
theorem closed (d : ℕ) : (chains M).Closed (bits M d) := by
  intro i hi j he hj
  change j.1.val = i.1.val at he
  rw [mem_bits, congrArg (fun p => d.factorization p) he]
  exact lt_of_le_of_lt hj ((mem_bits _).mp hi)

theorem rank_le (hd : d ∣ M) :
    ((bits M d).image (chains M).key).card ≤ d.primeFactors.card := by
  refine card_le_card ?_
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have h := (mem_bits _).mp hi
  have hp := Nat.prime_of_mem_primeFactors i.1.property
  exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization (period_pos hd).ne').mpr
    (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h)), (period_pos hd).ne'⟩

theorem bits_gcd (hq : q ∣ M) (hd : d ∣ M) :
    bits M q ∩ bits M d = bits M (d.gcd q) := by
  ext i
  rw [mem_inter, mem_bits, mem_bits, mem_bits, Nat.factorization_gcd (period_pos hd).ne'
    (period_pos hq).ne', Finsupp.inf_apply, lt_inf_iff, and_comm]

def price (Q : ℝ) (i : Level M) := Real.log (i.1.val) / Real.log Q

omit [NeZero M] in
theorem price_pos (hQ : 1 < Q) (i : Level M) : 0 < price Q i := by
  have h := (Nat.prime_of_mem_primeFactors i.1.property).one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast h : (1:ℝ) < i.1.val)) (Real.log_pos hQ)

theorem sum_price (Q : ℝ) (hd : d ∣ M) :
    ∑ i ∈ bits M d, price Q i = Real.log d / Real.log Q := by
  simp only [price, ← sum_div, cost hd]

theorem price_le (hQ : 1 < Q) (hd : d ∣ M) (hY : (d:ℝ) ≤ Y) :
    ∑ i ∈ bits M d, price Q i ≤ Real.log Y / Real.log Q := by
  rw [sum_price _ hd]
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (period_pos hd)) hY)
    (Real.log_pos hQ).le

theorem restricted (Q : ℝ) (hq : q ∣ M) (k : ZMod M) :
    (∑ i ∈ bits M (addOrderOf k), price Q i) -
        (∑ i ∈ bits M q ∩ bits M (addOrderOf k), price Q i) =
      Real.log (addOrderOf (q • k)) / Real.log Q := by
  have hd := order_dvd k
  have he := Nat.dvd_trans (Nat.gcd_dvd_left (addOrderOf k) q) hd
  rw [bits_gcd hq hd, sum_price _ hd, sum_price _ he, addOrderOf_nsmul,
    Nat.cast_div (Nat.gcd_dvd_left _ _) (Nat.cast_ne_zero.mpr (period_pos he).ne'),
    Real.log_div (Nat.cast_ne_zero.mpr (order_pos k).ne')
      (Nat.cast_ne_zero.mpr (period_pos he).ne'), sub_div]

def v (M : ℕ) (Y Q : ℝ) (q : ℕ) :=
  (chains M).row (price Q) (Real.log Y / Real.log Q) (bits M q)

def w (r : ℕ) (δ Y Q : ℝ) (k : ZMod M) :=
  (chains M).column (price Q) r δ (Real.log Y / Real.log Q) (bits M (addOrderOf k))

theorem row_norm (hY : 1 < Y) (hQ : 1 < Q) (hq : q ∣ M) (h : (q:ℝ) ≤ Y) :
    ∑ J, (v M Y Q q J)^2 ≤ 2 :=
  (chains M).row_bound _ (price_pos hQ) (div_pos (Real.log_pos hY) (Real.log_pos hQ))
    _ (price_le hQ hq h)

omit [NeZero M] in
theorem column_norm (hQ : 1 < Q) (hn : Narrow r δ (Real.log Y / Real.log Q))
    (k : ZMod M) : ∑ J, (w r δ Y Q k J)^2 ≤ 2 :=
  (chains M).column_bound _ hn (price_pos hQ) _

theorem column_vanish (hY : 1 < Y) (hQ : 1 < Q)
    (k : ZMod M) (h : Y*Q < (addOrderOf k:ℝ)) : w r δ Y Q k = 0 := by
  have hy := zero_lt_one.trans hY
  have hq := zero_lt_one.trans hQ
  funext J
  apply (chains M).column_zero
  rw [sum_price Q (order_dvd k), ← div_self (Real.log_pos hQ).ne', ← add_div,
    div_lt_div_iff_of_pos_right (Real.log_pos hQ), add_comm, ← Real.log_mul hy.ne' hq.ne']
  exact Real.log_lt_log (mul_pos hy hq) h

/-- An exact factorization at every frequency, including prime powers. -/
theorem progression_factor (hQ : 1 < Q) (hn : Narrow r δ (Real.log Y / Real.log Q))
    (hq : q ∣ M) (hy : (q:ℝ) ≤ Y) (hr : q.primeFactors.card ≤ r) (k : ZMod M) :
    ∑ J, v M Y Q q J * w r δ Y Q k J =
      kernel r δ (Real.log (addOrderOf (q • k)) / Real.log Q) := by
  rw [← restricted Q hq k]
  exact (chains M).factor _ hn (price_pos hQ) _ _ (closed _) (closed _) (price_le hQ hq hy)
    ((rank_le hq).trans hr)

theorem kernel_low (hQ : 1 < Q) (hr : 1 ≤ r) (hδ : 0 < δ) (q : ℕ)
    (k : ZMod M) (h : (addOrderOf k:ℝ) ≤ Q ^ (1-δ)) :
    kernel r δ (Real.log (addOrderOf (q • k)) / Real.log Q) = 1 := by
  have hk : (addOrderOf (q • k) : ℝ) ≤ (addOrderOf k:ℝ) := by
    rw [addOrderOf_nsmul]
    exact_mod_cast Nat.div_le_self _ _
  apply kernel_left hr hδ
  rw [div_le_iff₀ (Real.log_pos hQ), ← Real.log_rpow (zero_lt_one.trans hQ)]
  exact Real.log_le_log (Nat.cast_pos.mpr (order_pos _)) (hk.trans h)

end Level

namespace System

/-- Maximum number of distinct prime divisors in the list. -/
def rankBound (s : System M) (r : ℕ) := ∀ j < s.m, (s.q j).primeFactors.card ≤ r

end System
end HypercubeSieve
