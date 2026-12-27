module

public import Paper.Box

/-! The Fourier transform splits in the CRT coordinates at every frequency. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Real

namespace HypercubeSieve

open Cyclic Spacing

theorem wave_sum_terms {M : ℕ} [NeZero M] {ι : Type*} (k : ZMod M) (s : Finset ι)
    (f : ι → ZMod M) : wave k (∑ i ∈ s, f i) = ∏ i ∈ s, wave k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h, prod_insert h, wave_add, ih]

namespace Box

variable (d : Box)

instance (i : ↥d.mods) : NeZero i.val :=
  ⟨(lt_of_lt_of_le (by decide : 0 < 2) (d.two _ i.property)).ne'⟩

theorem unit_wave (i : ↥d.mods) (t : Fin i.val) :
    wave (1:ZMod d.M) ((d.weight i.val:ZMod d.M) * t.val) = wave (1:ZMod i.val) t.val := by
  have hp := d.weight_pos i.property
  have hl : d.weight i.val * t.val < d.M := by
    rw [← d.weight_mul i.property]
    exact Nat.mul_lt_mul_of_pos_left t.isLt hp
  rw [wave,wave,one_mul,one_mul,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,
    ZMod.toCircle_apply,ZMod.toCircle_apply,ZMod.val_natCast_of_lt hl,
    ZMod.val_natCast_of_lt t.isLt, Nat.cast_mul]
  congr 1
  have he : (d.M:ℂ) = d.weight i.val * (i.val:ℂ) := by exact_mod_cast (d.weight_mul i.property).symm
  rw [he]
  field_simp
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hp.ne')

theorem digit_wave (i : ↥d.mods) (t : Fin i.val) (r : ℕ) :
    wave (r:ZMod d.M) ((d.weight i.val:ZMod d.M) * t.val) = wave (r:ZMod i.val) t.val := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.cast_succ, Nat.cast_succ, add_wave, add_wave, ih, d.unit_wave]

theorem code_wave (u : d.Digits) (r : ℕ) :
    wave (r:ZMod d.M) (d.code u) = ∏ i : ↥d.mods, wave (r:ZMod i.val) (u i).val := by
  rw [code,wave_sum_terms]
  exact prod_congr rfl fun i _ => d.digit_wave i (u i) r

def allowed (q : ℕ) (x : ZMod q) : Prop :=
  ∃ t : ℕ, t < q/2 ∧ x = (d.weight q:ZMod q) * t

def localValue (q : ℕ) (x : ZMod q) : ℝ := by
  classical
  exact if d.allowed q x then 1 else 0

def survive (x : ZMod d.M) : ℝ :=
  ∏ i : ↥d.mods, d.localValue i.val (ZMod.castHom (d.dvd i.property) (ZMod i.val) x)

theorem digit_value (u : d.Digits) (i : ↥d.mods) :
    d.localValue i.val (ZMod.castHom (d.dvd i.property) (ZMod i.val) (d.code u)) =
      if (u i).val < i.val/2 then 1 else 0 := by
  rw [d.extract]
  unfold localValue
  have he : d.allowed i.val ((d.weight i.val:ZMod i.val) * (u i).val) ↔
      (u i).val < i.val/2 := by
    refine ⟨?_, fun h => ⟨_,h,rfl⟩⟩
    rintro ⟨t,ht,h⟩
    rwa [d.digit_inj i (u i).isLt (by omega : t < i.val) h]
  simp only [he]

theorem digit_sum (i : ↥d.mods) (r : ℕ) :
    ∑ t : Fin i.val, wave (r:ZMod i.val) t.val *
        ((if t.val < i.val/2 then 1 else 0 : ℝ):ℂ) = geom (r:ZMod i.val) (i.val/2) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => wave (r:ZMod i.val) t *
    ((if t < i.val/2 then 1 else 0 : ℝ):ℂ))]
  have he : (range i.val).filter (· < i.val/2) = range (i.val/2) := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite,
    mul_one,mul_zero,← sum_filter,he,geom]

/-- Exact complex coefficient with positive phase at r/M. -/
theorem product_coef (r : ℕ) :
    coef (embed d.survive) (-(r:ZMod d.M)) =
      ∏ i : ↥d.mods, geom (r:ZMod i.val) (i.val/2) / i.val := by
  have he : (d.M:ℂ) = ∏ i : ↥d.mods, (i.val:ℂ) := by
    rw [← Nat.cast_prod, prod_coe_sort d.mods (fun i => i)]
    rfl
  rw [coef, smul_eq_mul, prod_div_distrib, ← he, div_eq_inv_mul]
  congr 1
  rw [← Equiv.sum_comp (Equiv.ofBijective _ d.code_bijective)]
  simp_rw [← d.digit_sum]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  change wave (-(r:ZMod d.M)) (-(d.code u)) • embed d.survive (d.code u) = _
  rw [neg_wave,wave_neg,starRingEnd_self_apply,code_wave,smul_eq_mul,
    embed,survive,Complex.ofReal_prod,prod_mul_distrib]
  simp_rw [d.digit_value]

theorem product_norm (r : ℕ) :
    ‖coef (embed d.survive) (-(r:ZMod d.M))‖ =
      ∏ i : ↥d.mods, ‖geom (r:ZMod i.val) (i.val/2)‖ / i.val := by
  simp only [product_coef, norm_prod, norm_div, Complex.norm_natCast]

theorem first_lower :
    (1 / π)^d.mods.card ≤ ‖coef (embed d.survive) (-1)‖ := by
  simpa using (show (∏ _i : ↥d.mods, (1 / π:ℝ)) ≤
      ‖coef (embed d.survive) (-((1:ℕ):ZMod d.M))‖ by
    rw [product_norm]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => by simpa using local_lower (d.two i.val i.property)))

end Box
end HypercubeSieve
