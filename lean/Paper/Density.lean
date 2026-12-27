module

public import Paper.Slices

/-! The periodic hit probability and its lower bound for a nonempty union. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve.System

variable {M : ℕ} [NeZero M] (s : System M)

omit [NeZero M] in
theorem hit_nonneg (x : ZMod M) : 0 ≤ s.hit x := by
  rcases s.hit_values x with h | h <;> simp [h]

omit [NeZero M] in
theorem hit_le (x : ZMod M) : s.hit x ≤ 1 := by
  rcases s.hit_values x with h | h <;> simp [h]

theorem p_nonneg : 0 ≤ s.p := expect_nonneg fun x _ => s.hit_nonneg x

theorem p_le : s.p ≤ 1 :=
  expect_le univ_nonempty fun x _ => s.hit_le x

theorem any_window {x : ZMod M} {j : ℕ} (hj : j < s.m) (hx : s.test j x) (n : ZMod M) :
    1 ≤ ∑ a ∈ range (s.q j), s.hit (n+a) := by
  let d := (x-n).val
  let q := s.q j
  have he : n + ((d % q:ℕ):ZMod M) = x + (s.q j : ZMod M) * (-((d/q:ℕ):ZMod M)) := by
    have h : ((d%q:ℕ):ZMod M) + (q:ZMod M) * ((d/q:ℕ):ZMod M) = x-n := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
      exact ZMod.natCast_zmod_val _
    rw [mul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_assoc]
    unfold q at h
    unfold q
    rw [h, add_sub_cancel]
  calc
    1 = s.hit (n + ((d % q:ℕ):ZMod M)) := by rw [he]; exact (s.hit_along hj hx _).symm
    _ ≤ _ := single_le_sum (f := fun a : ℕ => s.hit (n+a))
      (fun _ _ => s.hit_nonneg _) (mem_range.mpr (Nat.mod_lt d (s.pos hj)))

theorem p_lower {Y : ℝ} (hy : 0 < Y) (hs : s.bounded Y) (x : ZMod M) (hx : s.hit x = 1) :
    1/Y ≤ s.p := by
  obtain ⟨j,hj,hx'⟩ := (s.hit_iff x).mp hx
  have hm (a : ℕ) : 𝔼 n, s.hit (n+a) = s.p :=
    Fintype.expect_equiv (Equiv.addRight (a:ZMod M)) _ _ fun _ => rfl
  have h := expect_le_expect (s := univ) (fun n _ => s.any_window hj hx' n)
  rw [Fintype.expect_const, expect_sum_comm] at h
  simp_rw [hm] at h
  rw [sum_const, card_range, nsmul_eq_mul] at h
  rw [div_le_iff₀ hy, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (hs j hj) s.p_nonneg)

end HypercubeSieve.System
