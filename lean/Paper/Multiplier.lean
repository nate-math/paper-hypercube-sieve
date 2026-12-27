module

public import Paper.Cyclic

/-!
# Even multipliers and restriction to a progression

We keep the underlying cyclic group fixed when restricting. The
parameter of a progression may run around the group more than once.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators

namespace HypercubeSieve.Cyclic

variable {M : ℕ} [NeZero M]

def embed (f : ZMod M → ℝ) (x : ZMod M) : ℂ := f x

theorem coef_embed_zero (f : ZMod M → ℝ) : coef (embed f) 0 = ((𝔼 x, f x : ℝ) : ℂ) := by
  rw [coef_mean, ofReal_mean]
  rfl

theorem coef_embed_neg (f : ZMod M → ℝ) (k : ZMod M) :
    coef (embed f) (-k) = conj (coef (embed f) k) := by
  simp only [coef, smul_eq_mul, map_mul, map_sum, map_inv₀, Complex.conj_natCast, embed,
    Complex.conj_ofReal, neg_wave]

theorem coef_wave (k h : ZMod M) (c : ℂ) :
    coef (fun x => wave k x * c) h = if k = h then c else 0 := by
  let a (i : ZMod M) := if k = i then c else 0
  have he : (fun x => wave k x * c) = synth a := by
    funext x
    simp [synth, a, smul_eq_mul, mul_ite]
  rw [he, coef_synth]

theorem coef_const (c : ℂ) (h : ZMod M) :
    coef (fun _ => c) h = if 0 = h then c else 0 := by
  simpa using coef_wave 0 h c

/-- All frequencies collapsing to h are summed, with their translation phases. -/
theorem coef_restrict (f : ZMod M → ℂ) (q : ℕ) (x h : ZMod M) :
    coef (fun t => f (x + (q:ZMod M)*t)) h =
      ∑ k, if q • k = h then wave k x * coef f k else 0 := by
  have he : (fun t => f (x + (q:ZMod M)*t)) =
      fun t => ∑ k, wave (q • k) t * (wave k x * coef f k) := by
    funext t
    conv_lhs => rw [← inversion f]
    unfold synth
    exact sum_congr rfl fun k _ => by
      rw [smul_eq_mul, wave_add, wave_mul, nsmul_eq_mul, mul_comm k]
      ring
  rw [he, coef_sum univ (fun k t => wave (q • k) t * (wave k x * coef f k))]
  exact sum_congr rfl fun k _ => coef_wave _ _ _

/-- Apply a real symbol to the Fourier coefficients of a real function. -/
def op (a : ZMod M → ℝ) (f : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  (synth (fun k => (a k : ℂ) * coef (embed f) k) x).re

theorem op_real {a : ZMod M → ℝ} (ha : ∀ k, a (-k) = a k) (f : ZMod M → ℝ) :
    embed (op a f) = synth (fun k => (a k : ℂ) * coef (embed f) k) := by
  funext x
  apply Complex.conj_eq_iff_re.mp
  rw [synth, map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => ?_)
  simp only [Equiv.neg_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
    ha, neg_wave, coef_embed_neg]

theorem coef_op {a : ZMod M → ℝ} (ha : ∀ k, a (-k) = a k)
    (f : ZMod M → ℝ) (k : ZMod M) :
    coef (embed (op a f)) k = (a k : ℂ) * coef (embed f) k := by
  rw [op_real ha, coef_synth]

theorem on_progression (a : ℕ → ℝ) (q : ℕ) (f : ZMod M → ℝ) (x : ZMod M) :
    op (fun k => a (addOrderOf (q • k))) f x =
      op (fun k => a (addOrderOf k)) (fun t => f (x + (q:ZMod M)*t)) 0 := by
  unfold op synth
  congr 1
  change ∑ k, _ = ∑ h, wave h 0 • ((a (addOrderOf h) : ℂ) *
    coef (fun t => embed f (x + (q:ZMod M)*t)) h)
  simp_rw [wave_zero, one_smul, coef_restrict, mul_sum]
  rw [sum_comm (f := fun h k => (a (addOrderOf h) : ℂ) *
    (if q • k = h then wave k x * coef (embed f) k else 0))]
  refine sum_congr rfl fun k _ => ?_
  simp [smul_eq_mul, mul_ite, mul_left_comm]

/-- The exact support property, including when the constant is zero. -/
theorem op_constant (a : ℕ → ℝ) (ha : a 1 = 1) (q : ℕ) (f : ZMod M → ℝ)
    (x : ZMod M) {c : ℝ} (hf : ∀ t, f (x + (q:ZMod M)*t) = c) :
    op (fun k => a (addOrderOf (q • k))) f x = c := by
  rw [on_progression, show (fun t => f (x + (q:ZMod M)*t)) = fun _ => c from funext hf]
  have hc (k : ZMod M) : coef (embed (fun _ => c)) k = if 0 = k then (c:ℂ) else 0 := coef_const _ _
  simp only [op, synth, hc, wave_zero, one_smul, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    ite_true, addOrderOf_zero, ha, Complex.ofReal_one, one_mul, Complex.ofReal_re]

end HypercubeSieve.Cyclic
