module

public import Paper.FaceWeight
public import Paper.PrimeCutoff

/-!
# Moment estimate with a separate threshold at every rank

Use only faces with at most one level at each prime. The weights then
telescope in every prime-power chain. The maximum cost at rank r
occurs at r equal shares of the allowed logarithm.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve

namespace Cutoff.Chains

variable {ι κ : Type*} (z : Chains ι κ) [DecidableEq ι] [DecidableEq κ] [Fintype ι]

omit [Fintype ι] [DecidableEq κ] in
theorem exp_diff (c : ι → ℝ) (J : Finset ι) (x : ℝ) :
    diff (fun y => Real.exp (-y)) c J x =
      Real.exp (-x) * ∏ i ∈ J, (1 - Real.exp (-c i)) := by
  induction J using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i J hi ih =>
    rw [diff_insert _ _ hi, ih, ih, prod_insert hi, neg_add, Real.exp_add]
    ring

def increment (c : ι → ℝ) (i : ι) := Real.exp (z.depth c i) * (1 - Real.exp (-c i))

omit [DecidableEq ι] in
theorem increment_pos (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (i : ι) : 0 ≤ z.increment c i :=
  mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hc i))))

theorem exp_budget (S : Finset ι) (hs : z.Closed S) (c : ι → ℝ) :
    Cube.gen (z.group S (z.increment c)) (S.image z.key) 1 = Real.exp (∑ i ∈ S, c i) := by
  have h := z.telescope (fun y => Real.exp (-y)) c S hs 0
  simp only [exp_diff, zero_sub, neg_neg, Real.exp_sum] at h
  rw [z.gen_eq _ _ _ (fun i hi => mem_image_of_mem z.key hi), Real.exp_sum, ← h]
  simp [increment, prod_mul_distrib]

end Cutoff.Chains

def share (r : ℕ) (β : ℝ) := Real.exp (β / r)

def GoodRank (r : ℕ) (β : ℝ) := 0 < β ∧ Cube.rankCost r (share r β) < 1

def rankK (r : ℕ) (β : ℝ) :=
  1 + ((4 * share r β - 3)^r - 1) / (1 - Cube.rankCost r (share r β))

variable {r M : ℕ} [NeZero M] {β Y : ℝ}

theorem GoodRank.one_le (h : GoodRank r β) : 1 ≤ rankK r β := by
  have hs : 1 ≤ share r β := Real.one_le_exp (div_nonneg h.1.le (by positivity))
  exact le_add_of_nonneg_right (div_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (sub_nonneg.mpr h.2.le))

namespace System

open Cyclic
variable (s : System M)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem rank_moment (hy : 1 < Y) (hs : s.bounded Y)
    (hr : 1 ≤ r) (hrank : s.rankBound r) (hb : GoodRank r β)
    (v : ℕ → E) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ 1) (hz : v s.m = 0) :
    ∑ k, (addOrderOf k : ℝ) ^ (β / Real.log Y) * ‖coef (v ∘ s.rank) k‖^2 ≤
      rankK r β * s.p := by
  let z := Level.chains M
  let c : Level M → ℝ := fun i => β * Level.price Y i
  let t := z.increment c
  let R := rankK r β - 1
  have hr' : 0 < r := hr
  have hc (i : Level M) : 0 ≤ c i := (mul_pos hb.1 (Level.price_pos hy _)).le
  have ht := z.increment_pos _ hc
  have hR : 0 ≤ R := sub_nonneg.mpr hb.one_le
  have hread : ∀ j < s.m, ∀ i ∉ Level.bits M (s.q j), (s.q j : ZMod M) ∣ Level.generator i :=
    fun j hj i hi => Nat.cast_dvd_cast ((Level.inessential (s.dvd j hj) i).mpr hi)
  have hn : 1 ≤ share r β := Real.one_le_exp (div_nonneg hb.1.le (by positivity))
  have he : share r β ^ r = Real.exp β := by
    rw [share, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]
  have hcost (j : ℕ) (hj : j < s.m) :
      let S := Level.bits M (s.q j)
      let P := S.image z.key
      let u := z.group S t
      Cube.gen u P 4 - 1 + Cube.failure u P * R ≤ R := by
    let S := Level.bits M (s.q j)
    have hu (p : ℕ) : 0 ≤ z.group S t p := sum_nonneg fun i _ => ht i
    have hw : Cube.gen (z.group S t) (S.image z.key) 1 ≤ share r β ^ r := by
      rw [z.exp_budget _ (Level.closed _) _, he, Real.exp_le_exp]
      change ∑ i ∈ Level.bits M (s.q j), β * Level.price Y i ≤ β
      rw [← mul_sum]
      refine mul_le_of_le_one_right hb.1.le ?_
      simpa only [div_self (Real.log_pos hy).ne'] using
        Level.price_le hy (s.dvd j hj) (hs j hj)
    obtain ⟨h₁,h₂⟩ := Cube.rank_group _ _ hu ((Level.rank_le (s.dvd j hj)).trans (hrank j hj))
      hr hn hw
    have h₃ : (1 - Cube.rankCost r (share r β)) * R = (4 * share r β - 3)^r - 1 := by
      simp only [R, rankK, add_sub_cancel_left]
      exact mul_div_cancel₀ _ (sub_pos.mpr hb.2).ne'
    refine (add_le_add (sub_le_sub_right h₁ 1) (mul_le_mul_of_nonneg_right h₂ hR)).trans ?_
    linarith
  have h := z.transfer s v hv hz Level.generator (fun j => Level.bits M (s.q j))
    hread t ht hR hcost
  rw [show 1 + R = rankK r β by unfold R; ring] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun k _ => ?_
  rw [Level.active_order, z.exp_budget _ (Level.closed _) _,
      Real.rpow_def_of_pos (Nat.cast_pos.mpr (order_pos k))]
  have he' : ∑ i ∈ Level.bits M (addOrderOf k), c i =
      Real.log ↑(addOrderOf k) * (β / Real.log Y) := by
    unfold c
    rw [← mul_sum, Level.sum_price Y (order_dvd k)]
    ring
  rw [he']

/-- Either the absolute numerical test on the exponent or its refinement
at a bound on the number of prime factors. -/
def allows (β C : ℝ) :=
  (Good β ∧ C = K β) ∨ ∃ r, 1 ≤ r ∧ s.rankBound r ∧ GoodRank r β ∧ C = rankK r β

omit [NeZero M] in
theorem allows.bounds {C : ℝ} (h : s.allows β C) : 0 < β ∧ 1 ≤ C := by
  rcases h with ⟨h,rfl⟩ | ⟨r,_,_,h,rfl⟩ <;> exact ⟨h.1,h.one_le⟩

theorem tail_at {C D : ℝ} (hy : 1 < Y) (hs : s.bounded Y) (hb : s.allows β C)
    (v : ℕ → E) (hv : ∀ j ≤ s.m, ‖v j‖ ≤ 1) (hz : v s.m = 0)
    (A : Finset (ZMod M)) (hD : 0 < D) (hA : ∀ k ∈ A, D ≤ (addOrderOf k : ℝ)) :
    ∑ k ∈ A, ‖coef (v ∘ s.rank) k‖^2 ≤ (C * s.p) / D ^ (β / Real.log Y) := by
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
  have ha := (div_pos (allows.bounds s hb).1 (Real.log_pos hy)).le
  refine le_trans ((sum_le_sum (s := A) fun k hk =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD.le (hA k hk) ha) (sq_nonneg _)).trans
      (sum_le_univ_sum_of_nonneg fun _ => by positivity)) ?_
  rcases hb with ⟨h,rfl⟩ | ⟨r,hr,hrank,h,rfl⟩
  · exact s.moment hy hs h v hv hz
  · exact s.rank_moment hy hs hr hrank h v hv hz

end System
end HypercubeSieve
