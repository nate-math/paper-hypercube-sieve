module

public import Paper.First

/-! The coordinates n = ∑ (M/q) j_q on a product of coprime moduli. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace HypercubeSieve

structure Box where
  mods : Finset ℕ
  two : ∀ q ∈ mods, 2 ≤ q
  coprime : (mods : Set ℕ).Pairwise Nat.Coprime

namespace Box

variable (d : Box)

def M := ∏ q ∈ d.mods, q

def weight (q : ℕ) := ∏ p ∈ d.mods.erase q, p

theorem M_pos : 0 < d.M := prod_pos fun q h => lt_of_lt_of_le (by decide) (d.two q h)

instance : NeZero d.M := ⟨d.M_pos.ne'⟩

theorem weight_mul {q : ℕ} (hq : q ∈ d.mods) : d.weight q * q = d.M :=
  prod_erase_mul _ (fun p => p) hq

theorem weight_pos {q : ℕ} (hq : q ∈ d.mods) : 0 < d.weight q := by
  have he := d.M_pos
  rw [← d.weight_mul hq] at he
  exact Nat.pos_of_mul_pos_right he

theorem dvd {q : ℕ} (hq : q ∈ d.mods) : q ∣ d.M :=
  ⟨_,(d.weight_mul hq).symm.trans (mul_comm _ _)⟩

theorem unit {q : ℕ} (hq : q ∈ d.mods) : IsUnit (d.weight q : ZMod q) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.prod_left fun _ hp =>
    d.coprime (mem_erase.mp hp).2 hq (mem_erase.mp hp).1)

abbrev Digits := (i : ↥d.mods) → Fin i.val

def code (u : d.Digits) : ZMod d.M :=
  ∑ i : ↥d.mods, (d.weight i.val:ZMod d.M) * (u i).val

theorem extract (u : d.Digits) (i : ↥d.mods) :
    ZMod.castHom (d.dvd i.property) (ZMod i.val) (d.code u) =
      (d.weight i.val : ZMod i.val) * (u i).val := by
  rw [code, map_sum, sum_eq_single i]
  · rw [map_mul,map_natCast,map_natCast]
  · intro j _ hne
    have h : i.val ∣ d.weight j.val := dvd_prod_of_mem (fun r => r)
      (mem_erase.mpr ⟨fun he => hne (Subtype.ext he.symm),i.property⟩)
    rw [map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul]
  · simp

theorem digit_inj (i : ↥d.mods) {a b : ℕ} (ha : a < i.val) (hb : b < i.val)
    (h : (d.weight i.val:ZMod i.val) * a = (d.weight i.val:ZMod i.val) * b) :
    a = b := by
  have he := (d.unit i.property).mul_right_inj.mp h
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val he

theorem code_injective : Function.Injective d.code := by
  intro u v h
  funext i
  apply Fin.ext
  apply d.digit_inj i (u i).isLt (v i).isLt
  rw [← d.extract, ← d.extract, h]

theorem code_bijective : Function.Bijective d.code := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨d.code_injective,?_⟩
  unfold Digits
  rw [Fintype.card_pi, ZMod.card]
  simp only [Fintype.card_fin]
  exact prod_coe_sort _ (fun i => i)

end Box
end HypercubeSieve
