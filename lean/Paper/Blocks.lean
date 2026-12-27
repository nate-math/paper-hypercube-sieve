module

public import Paper.Parity

/-! A width-w union that detects conditioning on total parity. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Product

variable {m w : ℕ}

abbrev Board (m w : ℕ) := Fin m × Fin w

def line (x : Board m w → Bool) (i : Fin m) : Fin w → Bool := fun j => x (i,j)

def blocks (m w : ℕ) : Family (fun _ : Board m w => Bool) where
  m := m
  vars j := if hj : j < m then ({⟨j,hj⟩} : Finset (Fin m)) ×ˢ univ else ∅
  test j x := ∃ hj : j < m, parity (line x ⟨j,hj⟩) ≠ 1
  local_test := by
    intro j hj x y h
    have he : ∀ (hj : j < m), line x ⟨j,hj⟩ = line y ⟨j,hj⟩ := by
      intro h'
      funext k
      exact h _ (by simp [hj])
    simp_rw [he]

theorem blocks_width : (blocks m w).width w := by
  intro j hj
  change j < m at hj
  simp [blocks,hj]

theorem blocks_hit (x : Board m w → Bool) :
    (blocks m w).hit x = 1 ↔ ∃ i, parity (line x i) ≠ 1 := by
  rw [Family.hit_iff]
  constructor
  · rintro ⟨j,_,hj,h⟩
    exact ⟨⟨j,hj⟩,h⟩
  · rintro ⟨⟨j,hj⟩,h⟩
    exact ⟨j,hj,hj,h⟩

theorem blocks_miss (x : Board m w → Bool) :
    1 - (blocks m w).hit x = ∏ i, evenEvent (line x i) := by
  by_cases h : ∃ i, parity (line x i) ≠ 1
  · rw [(blocks_hit x).mpr h,sub_self]
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [evenEvent,hi])).symm
  · have h₀ : (blocks m w).hit x = 0 := by
      have hn := mt (blocks_hit x).mp h
      unfold Family.hit at *
      split at hn <;> simp_all
    push Not at h
    simp [evenEvent,h,h₀]

theorem blocks_fair (m : ℕ) (hw : 0 < w) :
    1 - (blocks m w).prob fair = (1/2:ℝ)^m := by
  let g := fun (_i : Fin m) (u : Fin w → Bool) => (law fair).mass u * evenEvent u
  have he (x : Board m w → Bool) : (law fair).mass x * (1 - (blocks m w).hit x) =
      ∏ i, g i (line x i) := by
    rw [blocks_miss]
    simp only [g,prod_mul_distrib,law,Fintype.prod_prod_type,fair]
  let e := Equiv.curry (Fin m) (Fin w) Bool
  have he' := Fintype.sum_equiv e (fun x => ∏ i, g i (line x i))
    (fun u => ∏ i, g i (u i)) fun _ => rfl
  have ha (i : Fin m) : ∑ x, g i x = 1/2 := by
    rw [← even_mean (ι := Fin w) (by simpa using hw), Law.mean_real]
  have h := (law (fair (ι := Board m w))).sub (fun _ => 1) (blocks m w).hit
  rw [Law.const] at h
  rw [Family.prob,← h,Law.mean_real]
  simp_rw [he]
  rw [he',← Fintype.prod_sum g]
  simp [ha]

theorem blocks_odd (hi : 0 < Fintype.card (Board m w)) :
    (oddLaw hi).mean (blocks m w).hit = 1 := by
  refine Eq.trans ?_ (oddLaw hi).total
  rw [Law.mean_real]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∃ i, parity (line x i) ≠ 1
  · rw [(blocks_hit x).mpr h,mul_one]
  · push Not at h
    have he : parity x = 1 := by
      unfold parity
      rw [Fintype.prod_prod_type]
      exact prod_eq_one fun i _ => h i
    simp [oddLaw,he]

theorem parity_example (hm : 0 < m) (hw : 0 < w) :
    ∃ (s : Family (fun _ : Board m w => Bool)) (μ : Law (Board m w → Bool)),
      s.width w ∧ Uniform (m*w-1) μ ∧ μ.mean s.hit - s.prob fair = (1/2:ℝ)^m := by
  have he : Fintype.card (Board m w) = m*w := by simp [Board]
  have hi : 0 < Fintype.card (Board m w) := he.symm ▸ mul_pos hm hw
  refine ⟨blocks m w,oddLaw hi,blocks_width,odd_uniform hi (by omega),?_⟩
  rw [blocks_odd hi,blocks_fair m hw]

end HypercubeSieve.Product
