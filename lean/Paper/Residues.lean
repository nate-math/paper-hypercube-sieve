module

public import Paper.ProductWave
public import Paper.Integers

/-! Half-blocks as literal forbidden sets in the grouped integer model. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators Real

namespace HypercubeSieve.Box

open ProgressionSieve Classical

def indices (m : ℕ) := (range m).image (fun i => i+1)

theorem indices_prod (m : ℕ) : ∏ q ∈ indices m, q = m.factorial := by
  rw [indices,prod_image (by intro i _ j _ hij; exact Nat.add_right_cancel hij), Nat.factorial_eq_prod_range_add_one]

variable (d : Box) {m X : ℕ}

theorem cover (hm : ∀ q ∈ d.mods, q ≤ m) : d.mods ⊆ indices m := by
  intro q hq
  have h1 := d.two _ hq
  have h2 := hm _ hq
  exact mem_image.mpr ⟨q-1,mem_range.mpr (by omega),by omega⟩

theorem period_dvd (hm : ∀ q ∈ d.mods, q ≤ m) : d.M ∣ m.factorial := by
  rw [← indices_prod]
  exact prod_dvd_prod_of_subset _ _ (fun i => i) (d.cover hm)

def tests : Tests := fun j =>
  ⟨j+1, Nat.succ_pos _, univ.filter (fun t : Fin (j+1) =>
    j+1 ∈ d.mods ∧ ¬ d.allowed (j+1) t.val)⟩

theorem grouped_tests (m : ℕ) : grouped d.tests m := fun _ _ => rfl

theorem used (j : ℕ) (hj : (d.tests j).bad ≠ ∅) : j+1 ∈ d.mods := by
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr hj
  exact (mem_filter.mp ht).2.1

theorem primes (m : ℕ) (hp : ∀ q ∈ d.mods, Nat.Prime q) : primesOnly d.tests m :=
  fun j _ hj => hp _ (d.used j hj)

theorem residue_cast (q : ℕ) (hq : 0 < q) (z : ℤ) :
    ((z % q).toNat:ZMod q) = (z:ZMod q) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z
    (Int.natCast_ne_zero.mpr hq.ne')), ZMod.intCast_eq_intCast_iff]
  exact Int.emod_emod _ _

theorem tests_allow (j : ℕ) (z : ℤ) :
    1 - (d.tests j).hit z =
      if j+1 ∈ d.mods then d.localValue (j+1) z else 1 := by
  let q := j+1
  have hq : 0 < (q:ℤ) := by dsimp [q]; positivity
  let t : Fin q := ⟨(z % (q:ℤ)).toNat, by
    have he := Int.emod_lt_of_pos z hq
    omega⟩
  have hmem : t ∈ (d.tests j).bad ↔ q ∈ d.mods ∧ ¬d.allowed q z := by
    change t ∈ univ.filter (fun u : Fin q => q ∈ d.mods ∧ ¬d.allowed q u.val) ↔ _
    rw [mem_filter, and_iff_right (mem_univ _)]
    have he : (t.val:ZMod q) = z := residue_cast q (Nat.succ_pos j) z
    rw [he]
  unfold Test.hit
  split
  · rename_i h
    have hv := hmem.mp h
    rw [sub_self,ite_eq_left hv.1,localValue,ite_eq_right hv.2]
  · rename_i h
    rw [sub_zero]
    split
    · rename_i hq'
      have ha : d.allowed q z := Classical.byContradiction fun hn => h (hmem.mpr ⟨hq',hn⟩)
      rw [localValue,ite_eq_left ha]
    · rfl

theorem miss_survive (hm : ∀ q ∈ d.mods, q ≤ m) (z : ℤ) :
    miss d.tests m z = d.survive z := by
  let v (q : ℕ) := if q ∈ d.mods then d.localValue q z else 1
  calc
    _ = ∏ j ∈ range m, v (j+1) := prod_congr rfl fun j _ => d.tests_allow j z
    _ = ∏ q ∈ indices m, v q := (prod_image (by intro i _ j _ hij; exact Nat.add_right_cancel hij)).symm
    _ = ∏ q ∈ d.mods, v q := (prod_subset (d.cover hm) (by
      intro q _ hq
      exact ite_eq_right hq)).symm
    _ = _ := by
      rw [← prod_coe_sort d.mods v]
      exact prod_congr rfl fun q _ => by rw [map_intCast]; exact ite_eq_left q.property

theorem average (hm : ∀ q ∈ d.mods, q ≤ m) (X : ℕ) (z : ℤ) :
    avg (window X z) (miss d.tests m) = Spacing.window X z d.survive := by
  rw [avg_window,Spacing.window]
  simp_rw [d.miss_survive hm,Int.cast_add,Int.cast_natCast]

theorem gap_eq (hm : ∀ q ∈ d.mods, q ≤ m) (X : ℕ) (z : ℤ) :
    gap d.tests m X z = Spacing.window X z d.survive - 𝔼 a, d.survive a := by
  rw [gap,periodSet, d.average hm, d.average hm,
    System.multiple_window _ (d.period_dvd hm) (Nat.factorial_pos _)]

/-- The very same list gives a positive error and a negative error. -/
theorem gaps (hm : ∀ q ∈ d.mods, q ≤ m) (hx : 0 < X) (h : 2 * X ≤ d.M) :
    ∃ a b : ℤ, 2 / π^(d.mods.card+1) ≤ gap d.tests m X a ∧
      gap d.tests m X b ≤ -(2 / π^(d.mods.card+1)) := by
  obtain ⟨a,b,ha,hb⟩ := obstruction hx h d.survive (by positivity) d.first_lower
  have he : (2:ℝ) / π * (1 / π)^d.mods.card = 2 / π^(d.mods.card+1) := by
    rw [pow_succ,div_pow,one_pow]
    ring
  rw [he] at ha hb
  refine ⟨(a.val:ℤ),(b.val:ℤ),?_⟩
  rw [d.gap_eq hm, d.gap_eq hm, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  exact ⟨ha,by linarith⟩

end HypercubeSieve.Box
