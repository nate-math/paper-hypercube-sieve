module

public import Paper.WitnessSystem
public import Paper.Oscillation

/-! Mean square of sliding-window proportions, without a rank threshold. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

open Cyclic
variable {M X : ℕ} [NeZero M] {k : ZMod M} {Y : ℝ}

/-- A nonconstant wave contributes at most its order. -/
theorem geom_order (hk : k ≠ 0) (X : ℕ) : ‖geom k X‖ ≤ (addOrderOf k:ℝ) := by
  have half {u : ZMod M} (hu : u ≠ 0) (hs : posn u ≤ 1/2) :
      ‖geom u X‖ ≤ (addOrderOf u:ℝ) := by
    have hl := posn_pos hu
    refine (geom_half hu hs X).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    nlinarith [posn_lower hu (order_pos u) (addOrderOf_nsmul_eq_zero u)]
  by_cases h : posn k ≤ 1/2
  · exact half hk h
  have h' : posn (-k) ≤ 1/2 := by rw [posn_neg hk]; linarith
  simpa only [geom_neg, Complex.norm_conj, addOrderOf_neg] using half (neg_ne_zero.mpr hk) h'

theorem geom_power (hk : k ≠ 0) (hx : 0 < X) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    (‖geom k X‖ / X)^2 ≤ (addOrderOf k:ℝ)^a / (X:ℝ)^a := by
  have hup : ‖geom k X‖ ≤ (X:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp
  have ht : (0:ℝ) < X := Nat.cast_pos.mpr hx
  have hd : (0:ℝ) < addOrderOf k := Nat.cast_pos.mpr (order_pos k)
  rw [← Real.div_rpow hd.le ht.le]
  by_cases hs : (addOrderOf k:ℝ) ≤ X
  · refine (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (geom_order hk X) ht.le) 2).trans ?_
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (div_le_one_of_le₀ hs ht.le) ha'
  · exact (pow_le_one₀ (by positivity) (div_le_one_of_le₀ hup ht.le)).trans
      (Real.one_le_rpow (one_le_div ht |>.mpr (by linarith)) ha)

theorem good_quarter : Good (1/4) := good_iff.mpr ⟨by norm_num, by linarith [betaStar_bounds.1]⟩

theorem log_min (hy : 2 ≤ Y) : 1/4 ≤ Real.log Y :=
  le_trans (by linarith [betaStar_lt_log_two,betaStar_bounds.1] : (1:ℝ)/4 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) hy)

theorem window_variance (s : System M) (hy : 2 ≤ Y) (hs : s.bounded Y) (hx : 0 < X) :
    𝔼 a, (window X a s.hit - s.p)^2 ≤
      (K (1/4)*s.p) / (X:ℝ)^((1/4:ℝ)/Real.log Y) := by
  let α := (1/4:ℝ) / Real.log Y
  let u := fun j : ℕ => if j < s.m then (1:ℂ) else 0
  have hm := s.moment (by linarith : 1 < Y) hs good_quarter u
    (by intro j _; dsimp [u]; split <;> simp) (by simp [u])
  have he : u ∘ s.rank = embed s.hit := by
    ext x; simp [embed,System.hit,u,apply_ite]
  rw [he] at hm
  let f := fun a => embed (rolling X s.hit) a - (s.p:ℂ)
  have hsq (x : ZMod M) : (window X x s.hit - s.p)^2 = ‖f x‖^2 := by
    simp only [f, embed, rolling, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  simp_rw [hsq, parseval]
  refine le_trans ?_ (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (X:ℝ)^α))
  rw [sum_div]
  refine sum_le_sum fun k _ => ?_
  unfold f
  rw [coef_sub,coef_const]
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl,coef_mean, System.p,
      show (𝔼 x, embed (rolling X s.hit) x) = (𝔼 x, (rolling X s.hit x:ℂ)) from rfl,
      ← ofReal_mean (rolling X s.hit), rolling_mean hx, sub_self,
      norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [ite_eq_right (Ne.symm hk),sub_zero,rolling_magnitude,mul_pow]
  have hl := log_min hy
  have hb := geom_power hk hx (a := α) (by exact div_nonneg (by norm_num) (by linarith))
    (by dsimp [α]; rw [div_le_iff₀ (by linarith : 0 < Real.log Y)]; linarith)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end HypercubeSieve.Amplify
