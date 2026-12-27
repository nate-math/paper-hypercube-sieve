module

public import Paper.Powers
public import Paper.Range

/-!
# From lists of residue sets to the cyclic theorem

An integer test carries a positive modulus and a finite set of bad
residues. An empty set reads no coordinates, so that it imposes
no restriction on the prime rank. The averaging period is arbitrary.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace ProgressionSieve

open HypercubeSieve

variable {M m X : ℕ} [NeZero M] {a : Tests}

theorem Test.hit_congr (b : Test) {u v : ℤ}
    (h : (u:ZMod b.q) = (v:ZMod b.q)) : b.hit u = b.hit v := by
  have he : u % b.q = v % b.q := (ZMod.intCast_eq_intCast_iff _ _ _).mp h
  simp only [Test.hit, he]

theorem Test.hit_cast (b : Test) (hd : b.q ∣ M) (n : ℤ) :
    b.hit ((n:ZMod M).val) = b.hit n := by
  apply b.hit_congr
  simpa only [map_natCast, map_intCast, Int.cast_natCast] using
    congrArg (ZMod.castHom hd (ZMod b.q)) (ZMod.natCast_zmod_val (n:ZMod M))

def Divides (a : Tests) (m M : ℕ) : Prop := ∀ j < m, (a j).q ∣ M

def asSystem (h : Divides a m M) : System M where
  m := m
  q j := if (a j).bad = ∅ then 1 else (a j).q
  dvd j hj := by split; exact one_dvd _; exact h j hj
  test j x := (a j).hit x.val = 1
  periodic j hj x t := by
    by_cases hb : (a j).bad = ∅
    · simp [Test.hit, hb]
    rw [ite_eq_right hb]
    suffices he : (a j).hit (x + ((a j).q:ZMod M)*t).val = (a j).hit x.val by rw [he]
    apply Test.hit_congr
    let f := ZMod.castHom (h j hj) (ZMod (a j).q)
    have hv (y : ZMod M) : ((y.val:ℤ):ZMod (a j).q) = f y := by
      simpa only [map_natCast, Int.cast_natCast] using congrArg f (ZMod.natCast_zmod_val y)
    rw [hv, hv, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]

theorem miss_eq (h : Divides a m M) (n : ℤ) :
    miss a m n = 1 - (asSystem h).hit n := by
  have he : (asSystem h).hit n = 1 ↔ miss a m n = 0 := by
    rw [System.hit_iff, miss, prod_eq_zero_iff]
    refine exists_congr fun j => ?_
    simp only [mem_range, sub_eq_zero, eq_comm (a := (1:ℝ))]
    exact and_congr_right fun hj => by
      change (a j).hit ((n:ZMod M).val) = 1 ↔ _
      rw [Test.hit_cast (a j) (h j hj)]
  rcases (asSystem h).hit_values n with h0 | h1
  · rcases dichotomy a m n with ⟨hf, _⟩ | ⟨hf, _⟩
    · rw [hf,h0,sub_zero]
    · linarith [he.mpr hf]
  · rw [h1,he.mp h1,sub_self]

theorem avg_window (X : ℕ) (z : ℤ) (f : ℤ → ℝ) :
    avg (window X z) f = 𝔼 t ∈ range X, f (z+t) := by
  rw [avg, length_window, expect_eq_sum_div_card, card_range, window,
    sum_image (by intro i _ j _ hij; simpa using hij)]

theorem avg_miss (h : Divides a m M) (hx : 0 < X) (z : ℤ) :
    avg (window X z) (miss a m) = 1 - Spacing.window X z (asSystem h).hit := by
  rw [avg_window, Spacing.window]
  simp_rw [miss_eq h, Int.cast_add, Int.cast_natCast]
  rw [expect_sub_distrib, expect_const (show (range X).Nonempty from ⟨0,mem_range.mpr hx⟩)]

theorem avg_full (h : Divides a m M) :
    avg (window M 0) (miss a m) = 1 - (asSystem h).p := by
  rw [avg_miss h (NeZero.pos _), Spacing.window_div,
    (asSystem h).full_period (N := M) (asSystem h).dvd,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

theorem miss_gap (h : Divides a m M) (hx : 0 < X) (z : ℤ) :
    |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| =
      |Spacing.window X z (asSystem h).hit - (asSystem h).p| := by
  rw [avg_miss h hx, avg_full h, sub_sub_sub_cancel_left, abs_sub_comm]

theorem asSystem_size {Y : ℝ} (h : Divides a m M) (hy : 1 ≤ Y)
    (hs : ∀ j < m, ((a j).q:ℝ) ≤ Y) : (asSystem h).bounded Y := by
  intro j hj
  change ((if (a j).bad = ∅ then 1 else (a j).q : ℕ):ℝ) ≤ Y
  split
  · simpa using hy
  · exact hs _ hj

theorem asSystem_rank (h : Divides a m M) {r : ℕ}
    (hs : ∀ j < m, (a j).bad ≠ ∅ → (a j).q.primeFactors.card ≤ r) :
    (asSystem h).rankBound r := by
  intro j hj
  change (if (a j).bad = ∅ then 1 else (a j).q).primeFactors.card ≤ r
  split
  · simp
  · exact hs _ hj ‹_›

end ProgressionSieve
