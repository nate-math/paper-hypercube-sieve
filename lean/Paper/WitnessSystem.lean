module

public import Paper.Witnesses

/-! Grouped residue sets and arbitrary common periods for witnessed indicators. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing

open ProgressionSieve
variable {M J X : ℕ} [NeZero M] {Y : ℝ} {f : ZMod M → ℝ}

/-- Group the witnessing residue classes for each q. -/
def groupedTests (f : ZMod M → ℝ) : Tests := by
  classical
  exact fun j => ⟨j+1, Nat.succ_pos j, univ.filter (fun r => cert f (j+1) (r.val:ZMod M))⟩

omit [NeZero M] in
theorem groupedTests_grouped (f : ZMod M → ℝ) : grouped (groupedTests f) J :=
  fun _ _ => rfl

omit [NeZero M] in
theorem grouped_hit (f : ZMod M → ℝ) (j : ℕ) (n : ℤ) :
    (groupedTests f j).hit n = 1 ↔ cert f (j+1) n := by
  classical
  let r := n % ((j+1:ℕ):ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by positivity)
  have he : (n:ZMod M) = (r.toNat:ZMod M) +
      ((j+1:ℕ):ZMod M)*((n / ((j+1:ℕ):ℤ) : ℤ):ZMod M) := by
    have he := congrArg (fun z : ℤ => (z : ZMod M)) (Int.emod_add_mul_ediv n (j+1:ℕ))
    have hcast : ((r:ℤ):ZMod M) = (r.toNat:ZMod M) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hr]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at he
    rw [← hcast]
    exact he.symm
  rw [he, cert_shift]
  unfold groupedTests
  simp [Test.hit, r]

omit [NeZero M] in
theorem Admits.realize (h : Admits Y f) (n : ℤ) :
    miss (groupedTests f) ⌊Y⌋₊ n = 1 - f n := by
  have he : miss (groupedTests f) ⌊Y⌋₊ n = 0 ↔ f n = 1 := by
    simp only [miss, prod_eq_zero_iff, mem_range, sub_eq_zero, eq_comm (a := (1:ℝ)),
      grouped_hit]
    constructor
    · rintro ⟨j,_,hc⟩
      exact hc.self
    intro hx
    obtain ⟨q,hq,hy,hc⟩ := h.cover n hx
    have hh : q ≤ ⌊Y⌋₊ := Nat.le_floor hy
    exact ⟨q-1, by omega, by rwa [Nat.sub_add_cancel hq]⟩
  rcases h.bit n with hf | hf
  · rw [hf, sub_zero]
    rcases dichotomy (groupedTests f) ⌊Y⌋₊ n with ⟨hx,_⟩ | ⟨hx,_⟩
    · exact hx
    · linarith [he.mp hx]
  · rw [he.mpr hf,hf,sub_self]

def witnessSystem (Y : ℝ) (f : ZMod M → ℝ) : System M where
  m := ⌊Y⌋₊
  q j := if j+1 ∣ M then j+1 else 1
  dvd j hj := by split; assumption; exact one_dvd _
  test j x := cert f (j+1) x
  periodic j hj x t := by
    split
    · exact cert_shift _ _ _ _
    · next h => simp [cert,h]

omit [NeZero M] in
theorem witness_bounded (hy : 1 ≤ Y) (f : ZMod M → ℝ) : (witnessSystem Y f).bounded Y := by
  intro j hj
  change ((if j+1 ∣ M then j+1 else 1:ℕ):ℝ) ≤ Y
  split
  · exact (Nat.cast_le.mpr (show j+1 ≤ ⌊Y⌋₊ from hj)).trans (Nat.floor_le (by linarith))
  · simpa using hy

omit [NeZero M] in
theorem Admits.eq_hit (h : Admits Y f) : (witnessSystem Y f).hit = f := by
  funext x
  have he : (witnessSystem Y f).hit x = 1 ↔ f x = 1 := by
    rw [System.hit_iff]
    constructor
    · rintro ⟨j,_,hc⟩
      exact cert.self hc
    intro hx
    obtain ⟨q,hq,hy,hc⟩ := h.cover x hx
    have hh : q ≤ ⌊Y⌋₊ := Nat.le_floor hy
    exact ⟨q-1,show q-1 < ⌊Y⌋₊ by omega, show cert f (q-1+1) x by rwa [Nat.sub_add_cancel hq]⟩
  rcases (witnessSystem Y f).hit_values x with hx | hx <;>
    rcases h.bit x with hf | hf <;> simp_all

omit [NeZero M] in
theorem Admits.mean (h : Admits Y f) (X : ℕ) (hx : 0 < X) (z : ℤ) :
    avg (ProgressionSieve.window X z) (miss (groupedTests f) ⌊Y⌋₊) =
      1 - Spacing.window X z f := by
  rw [avg_window, Spacing.window]
  simp_rw [h.realize, Int.cast_add, Int.cast_natCast]
  rw [expect_sub_distrib, expect_const (show (range X).Nonempty from ⟨0,mem_range.mpr hx⟩)]

theorem Admits.bound (h : Admits Y f) (hy : 1 ≤ Y) (hx : 0 < X) (a : ZMod M) :
    |Spacing.window X a f - 𝔼 x, f x| ≤ delta allTests X Y := by
  have hn := Nat.factorial_pos ⌊Y⌋₊
  have per : Spacing.window ⌊Y⌋₊.factorial 0 f = 𝔼 x, f x := by
    let s := witnessSystem Y f
    have hd (j : ℕ) (hj : j < s.m) : s.q j ∣ ⌊Y⌋₊.factorial :=
      Nat.dvd_factorial (s.pos hj) ((Nat.le_floor (witness_bounded hy f j hj)))
    rw [← h.eq_hit, window_div, s.full_period hd, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    rfl
  have hb := le_delta (A := allTests) (Y := Y) (groupedTests_grouped f) trivial X (a.val:ℤ)
  rw [gap, periodSet, h.mean _ hx, h.mean _ hn, Int.cast_zero, Int.cast_natCast,
    ZMod.natCast_zmod_val, per, sub_sub_sub_cancel_left, abs_sub_comm] at hb
  exact hb


end HypercubeSieve.Amplify
