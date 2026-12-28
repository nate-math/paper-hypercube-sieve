module

public import Paper.Witnesses

/-! Randomized unions via closed inequalities on the space of functions. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

open Filter Topology
variable {M : ℕ} {Y Z : ℝ} {f g : ZMod M → ℝ}

/-- A mixture is specified by the inequalities satisfied by its averages.
This lets us use an unbounded (almost surely finite) number of trials. -/
def Mix (Y : ℝ) (f : ZMod M → ℝ) : Prop :=
  ∀ (L : (ZMod M → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), (∀ u, Admits Y u → L u ≤ b) → L f ≤ b

theorem Admits.mix (hf : Admits Y f) : Mix Y f := fun _ _ h => h _ hf

theorem Mix.scale (hf : Mix Y f) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Mix Y (fun x => a * f x) := by
  intro L b h
  have hb : 0 ≤ b := by simpa using h _ admits_zero
  change L (a • f) ≤ b
  rw [map_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hf L b h) ha).trans (mul_le_of_le_one_left hb ha')

theorem Mix.and (hf : Mix Y f) (hg : Mix Z g) : Mix (Y*Z) (fun x => f x * g x) := by
  intro L b h
  change L (f*g) ≤ b
  rw [mul_comm]
  refine hf (L.comp (LinearMap.mul ℝ _ g)) b ?_
  intro u hu
  change L (g*u) ≤ b
  rw [mul_comm]
  exact hg (L.comp (LinearMap.mul ℝ _ u)) b fun v hv => h _ (hu.conj hv)

theorem Mix.or (hf : Mix Y f) (hg : Mix Y g) :
    Mix Y (fun x => f x + (1-f x)*g x) := by
  intro L b h
  change L (f + (1-f)*g) ≤ b
  rw [map_add, ← le_sub_iff_add_le']
  refine hg (L.comp (LinearMap.mul ℝ _ (1-f))) (b-L f) fun v hv => ?_
  change L ((1-f)*v) ≤ b - L f
  rw [le_sub_iff_add_le', ← map_add, show f+(1-f)*v = v+(1-v)*f by ring,
    map_add, ← le_sub_iff_add_le']
  refine hf (L.comp (LinearMap.mul ℝ _ (1-v))) (b-L v) fun u hu => ?_
  change L ((1-v)*u) ≤ b-L v
  rw [le_sub_iff_add_le', ← map_add]
  exact h _ (hv.disj hu)

theorem Mix.power (hf : Mix Y f) (m : ℕ) (hm : 0 < m) :
    Mix (Y^m) (fun x => f x ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using hf
  | succ m _ ih =>
    simp_rw [pow_succ]
    exact ih.and hf

theorem Mix.limit [NeZero M] {u : ℕ → ZMod M → ℝ} (hu : ∀ n, Mix Y (u n))
    (hf : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Mix Y f := by
  intro L b h
  have hc := L.continuous_of_finiteDimensional
  exact le_of_tendsto ((hc.tendsto f).comp (tendsto_pi_nhds.mpr hf))
    (.of_forall fun n => hu n L b h)

theorem Admits.slide (hf : Admits Y f) {X : ℕ} (hx : 0 < X) :
    Mix Y (fun a => window X a f) := by
  intro L b h
  let u (j : ℕ) := fun a => f (a + j)
  have he : (fun a => window X a f) = (X:ℝ)⁻¹ • ∑ j ∈ range X, u j := by
    funext a
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul,window_div,total,div_eq_inv_mul]
  rw [he,map_smul,smul_eq_mul,map_sum,inv_mul_le_iff₀ (Nat.cast_pos.mpr hx)]
  simpa [u, nsmul_eq_mul] using sum_le_sum (s := range X) (fun j _ => h _ (hf.translate (j:ZMod M)))

def gate (m : ℕ) (t x : ℝ) := x^m / (t^m + x^m)

/-- The geometric sum is the limit of a finite, explicitly stopped procedure. -/
theorem Mix.geometric [NeZero M] (hf : Mix Y f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {t : ℝ} (ht : 0 < t) : Mix Y (fun x => f x / (t+f x)) := by
  let a := (1+t)⁻¹
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have ha' : a < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let u (n : ℕ) (x : ZMod M) := f x / (t+f x) * (1 - (a*(1-f x))^n)
  have hu (n : ℕ) : Mix Y (u n) := by
    induction n with
    | zero =>
      rw [show u 0 = 0 by ext; simp [u]]
      exact admits_zero.mix
    | succ n ih =>
      have e : u (n+1) = fun x => a * (f x + (1-f x)*u n x) := by
        funext x
        have hp := (hb x).1
        dsimp only [u]
        rw [pow_succ]
        unfold a
        field_simp
        ring
      rw [e]
      exact (hf.or ih).scale ha.le ha'.le
  refine Mix.limit hu fun x => ?_
  have hi : a * (1-f x) < 1 :=
    (mul_le_of_le_one_right ha.le (sub_le_self _ (hb x).1)).trans_lt ha'
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg ha.le (sub_nonneg.mpr (hb x).2)) hi
  simpa using ((tendsto_const_nhds (x := f x / (t + f x))).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub hz))

theorem Admits.range (hf : Admits Y f) (x : ZMod M) :
    0 ≤ f x ∧ f x ≤ 1 := by
  rcases hf.bit x with h | h <;> norm_num [h]

theorem Admits.prob (hf : Admits Y f) {X : ℕ} (hx : 0 < X) (x : ZMod M) :
    0 ≤ window X x f ∧ window X x f ≤ 1 :=
  ⟨expect_nonneg fun _ _ => (hf.range _).1,
    expect_le (show (Finset.range X).Nonempty from ⟨0,mem_range.mpr hx⟩)
      fun _ _ => (hf.range _).2⟩

theorem Admits.randomize [NeZero M] (hf : Admits Y f) {X m : ℕ} {t : ℝ}
    (hx : 0 < X) (hm : 0 < m) (ht : 0 < t) :
    Mix (Y^m) (fun x => gate m t (window X x f)) := by
  apply ((hf.slide hx).power m hm).geometric _ (pow_pos ht m)
  intro x
  obtain ⟨h1,h2⟩ := hf.prob hx x
  exact ⟨pow_nonneg h1 m, pow_le_one₀ h1 h2⟩

end HypercubeSieve.Amplify
