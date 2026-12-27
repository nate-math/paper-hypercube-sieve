module

public import Paper.Integers
public import Paper.NoSuccess

/-! Exact sums of products over complete intervals by the Chinese remainder theorem. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open ProgressionSieve
variable {ι : Type*} {S T : Finset ι} {q : ι → ℕ} {M N X : ℕ}

def uniform (hx : 0 < X) : Law (Fin X) where
  mass _ := (X:ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hx.ne')

def tally (N : ℕ) (z : ℤ) (f : ℤ → ℝ) := ∑ n ∈ range N, f (z+n)

theorem avg_tally (N : ℕ) (z : ℤ) (f : ℤ → ℝ) :
    avg (window N z) f = tally N z f / N := by
  rw [avg_window,expect_eq_sum_div_card,card_range]; rfl

theorem uniform_avg (hx : 0 < X) (z : ℤ) (f : ℤ → ℝ) :
    (uniform hx).mean (fun n => f (z+n.val)) = avg (window X z) f := by
  rw [Law.mean_real,avg_tally,div_eq_inv_mul]
  simp only [uniform, ← mul_sum, Fin.sum_univ_eq_sum_range (fun n => f (z+n)), tally]

structure Blocks (S : Finset ι) (q : ι → ℕ) : Prop where
  pos : ∀ i ∈ S, 0 < q i
  coprime : (S : Set ι).Pairwise (fun i j => Nat.Coprime (q i) (q j))

def Local (S : Finset ι) (q : ι → ℕ) (b : ι → ℤ → ℝ) : Prop :=
  ∀ i ∈ S, ∀ u v : ℤ, (u:ZMod (q i)) = (v:ZMod (q i)) → b i u = b i v

def frac (q : ι → ℕ) (b : ι → ℤ → ℝ) (i : ι) := avg (window (q i) 0) (b i)

namespace Blocks
variable (h : Blocks S q)
include h

theorem restrict (ht : T ⊆ S) : Blocks T q :=
  ⟨fun i hi => h.pos i (ht hi), h.coprime.mono ht⟩

theorem pos_prod : 0 < ∏ i ∈ S, q i := prod_pos h.pos

theorem divides (hd : ∀ i ∈ S, q i ∣ M) : (∏ i ∈ S, q i) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hc : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right fun j hj =>
        h.coprime (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    rw [prod_insert hi]
    exact hc.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self ..))
      (ih (h.restrict (subset_insert i S)) fun j hj => hd j (mem_insert_of_mem hj))

theorem congr_nat (u v : Fin (∏ i ∈ S, q i)) (hu : u.val ≤ v.val)
    (he : ∀ i ∈ S, (u.val : ZMod (q i)) = v.val) : u = v := by
  have hd : (∏ i ∈ S, q i) ∣ v.val-u.val :=
    h.divides fun i hi => (Nat.modEq_iff_dvd' hu).mp
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (he i hi))
  by_contra hn
  have hl : u.val < v.val := lt_of_le_of_ne hu (fun e => hn (Fin.ext e))
  have ha := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
  exact (not_le_of_gt v.isLt) (ha.trans (Nat.sub_le _ _))

def digits (z : ℤ) (n : Fin (∏ i ∈ S, q i)) (i : ↥S) : Fin (q i.val) :=
  let _ : NeZero (q i.val) := ⟨(h.pos _ i.property).ne'⟩
  ⟨((z:ZMod (q i.val))+n.val).val, ZMod.val_lt _⟩

theorem digits_cast (z : ℤ) (n : Fin (∏ i ∈ S, q i)) (i : ↥S) :
    ((h.digits z n i).val:ZMod (q i.val)) = (z:ZMod (q i.val))+n.val := by
  let _ : NeZero (q i.val) := ⟨(h.pos _ i.property).ne'⟩
  exact ZMod.natCast_zmod_val _

theorem crt (z : ℤ) : Function.Bijective (h.digits z) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · intro u v he
    have hc (i : ι) (hi : i ∈ S) : (u.val : ZMod (q i)) = v.val := by
      apply add_left_cancel (a := (z:ZMod (q i)))
      rw [← h.digits_cast z u ⟨i,hi⟩, ← h.digits_cast z v ⟨i,hi⟩, he]
    rcases le_total u.val v.val with hu|hu
    · exact h.congr_nat u v hu hc
    · exact (h.congr_nat v u hu fun i hi => (hc i hi).symm).symm
  · rw [Fintype.card_pi]
    simp only [Fintype.card_fin, prod_coe_sort]

theorem product {b : ι → ℤ → ℝ} (hb : Local S q b) (z : ℤ) :
    tally (∏ i ∈ S, q i) z (joint b S) = ((∏ i ∈ S, q i : ℕ):ℝ) * (∏ i ∈ S, frac q b i) := by
  classical
  have he (i) (hi : i ∈ S) :
      (q i:ℝ) * frac q b i = ∑ n : Fin (q i), b i n.val := by
    rw [frac,avg_tally, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (h.pos _ hi).ne'),
      Fin.sum_univ_eq_sum_range (fun n => b i n)]
    simp [tally]
  rw [Nat.cast_prod,← prod_mul_distrib,prod_congr rfl he,
    ← prod_coe_sort S (fun i => ∑ n : Fin (q i), b i n.val),Fintype.prod_sum,
    tally,← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (Equiv.ofBijective _ (h.crt z)) _ _ fun n => ?_
  rw [joint,← prod_coe_sort S (fun i => b i (z+n.val))]
  refine prod_congr rfl fun i _ => hb i.val i.property _ _ ?_
  simp only [Equiv.ofBijective_apply,Int.cast_add,Int.cast_natCast,h.digits_cast]

end Blocks

end HypercubeSieve.Counts
