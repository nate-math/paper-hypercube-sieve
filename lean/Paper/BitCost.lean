module

public import Paper.Bits
public import Paper.Rate

/-! A direct weight for uniform bits, retaining twice the product exponent. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators symmDiff

namespace HypercubeSieve.Cube

variable {ι : Type*} {x β : ℝ}

theorem move_power {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (h : b-a ≤ d-c) (n : ℕ) :
    b^n - a^n ≤ d^n - c^n := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd : b ≤ d := by linarith
  rw [← geom_sum₂_mul, ← geom_sum₂_mul]
  refine mul_le_mul ?_ h (by linarith) (sum_nonneg fun _ _ => by have := hb.trans hd; positivity)
  exact sum_le_sum fun i _ => mul_le_mul (pow_le_pow_left₀ hb hd i)
    (pow_le_pow_left₀ ha (hab.trans hbc) _) (by positivity) (by have := hb.trans hd; positivity)

theorem four_two_one (hx : 1 ≤ x) (n : ℕ) :
    (2*x^2-1)^n + ((1+x^2)/2)^n ≤ (x^n)^4 + x^n := by
  have ha : 0 ≤ x := by linarith
  have h₁ : x ≤ (1+x^2)/2 := by nlinarith [sq_nonneg (x-1)]
  have h₂ : (1+x^2)/2 ≤ 2*x^2-1 := by nlinarith
  have h₃ : (1+x^2)/2 - x ≤ x^4 - (2*x^2-1) := by
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x^2+2*x+1/2 by positivity)]
  rw [← pow_mul,mul_comm n 4,pow_mul]
  linarith [move_power ha h₁ h₂ h₃ n]

theorem bit_group (S : Finset ι) (hx : 1 ≤ x) (hb : Good β)
    (hs : x^S.card ≤ Real.exp β) :
    let t : ι → ℝ := fun _ => (x^2-1)/2
    gen t S 4 - 1 + failure t S * overhead (Real.exp β) ≤ overhead (Real.exp β) := by
  let t : ι → ℝ := fun _ => (x^2-1)/2
  have h₁ : gen t S 1 = ((1+x^2)/2)^S.card := by
    simp only [t,gen,prod_const]
    ring_nf
  have h₂ : gen t S 2 = (x^S.card)^2 := by
    simp only [t,gen,prod_const,show 1+2*((x^2-1)/2) = x^2 by ring]
    rw [← pow_mul, mul_comm 2 S.card, pow_mul]
  have h₄ : gen t S 4 = (2*x^2-1)^S.card := by
    simp only [t,gen,prod_const,show 1+4*((x^2-1)/2) = 2*x^2-1 by ring]
  have hx' := one_le_pow₀ hx (n := S.card)
  have h₅ : gen t S 4 ≤ Real.exp β ^ 4 := by
    rw [h₄]
    refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hx') hs 4)
    rw [← pow_mul, mul_comm S.card 4, pow_mul]
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [sq_nonneg (x^2-1)]) _
  have h₆ : failure t S ≤ threshold (Real.exp β) := by
    rw [failure,h₁,h₂,h₄]
    refine le_trans ?_ (threshold_strict.monotoneOn hx' (hx'.trans hs) hs)
    unfold threshold
    linarith [four_two_one hx S.card]
  exact (add_le_add (sub_le_sub_right h₅ 1)
    (mul_le_mul_of_nonneg_right h₆ (overhead_nonneg (Real.one_le_exp hb.1.le) hb.2))).trans_eq
      (overhead_bound hb.2)

end HypercubeSieve.Cube
