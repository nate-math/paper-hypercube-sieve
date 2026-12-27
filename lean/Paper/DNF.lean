module

public import Paper.Multilinear
public import Paper.General

/-! Bounded independence for DNFs, with the size reduction by deleting long terms. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Product
universe u

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {w k : ℕ} {γ : ℝ}

/-- Explicit comparison for k-wise uniform bits and upper and lower
multilinear polynomials. Each term may test any set of input patterns. -/
theorem dnf (hg : 0 < γ) (hg' : γ < betaStar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type u} [DecidableEq ι] [Fintype ι]
      (s : Family (fun _ : ι => Bool)) {w k : ℕ},
      1 ≤ w → s.width w → C * w * (harmonic w)^2 ≤ k →
      (∃ a b, Multilinear k a ∧ Multilinear k b ∧
        (∀ x, a x ≤ s.hit x ∧ s.hit x ≤ b x) ∧
        (law fair).mean (fun x => b x - a x) ≤
          C * s.prob fair * Real.exp (-(γ * (k:ℝ)/w))) ∧
      ∀ μ, Uniform k μ →
        |μ.mean s.hit - s.prob fair| ≤ C * s.prob fair * Real.exp (-(γ * (k:ℝ)/w)) := by
  obtain ⟨C,hC,h⟩ := fair_independent.{u} hg hg'
  refine ⟨C,hC,?_⟩
  intro ι _ _ s w k hw hs hk
  obtain ⟨⟨a,b,hb⟩,hm⟩ := h s hw hs hk
  exact ⟨⟨a,b,hb.lower.multilinear,hb.upper.multilinear,
    fun x => ⟨hb.minor x,hb.major x⟩,hb.gap⟩,fun μ hu => hm μ hu.matches⟩

/-- A DNF with repetitions and contradictions removed within terms.
A term asks for one prescribed assignment on its set of bits. -/
structure Formula (ι : Type*) where
  m : ℕ
  vars : ℕ → Finset ι
  word : ℕ → ι → Bool

namespace Formula
variable (s : Formula ι)

def family : Family (fun _ : ι => Bool) where
  m := s.m
  vars := s.vars
  test j x := ∀ i ∈ s.vars j, x i = s.word j i
  local_test := by
    intro j _ x y h
    exact propext (forall_congr' fun i => forall_congr' fun hi => by rw [h i hi])

def short (w : ℕ) : Family (fun _ : ι => Bool) where
  m := s.m
  vars j := if (s.vars j).card ≤ w then s.vars j else ∅
  test j x := (s.vars j).card ≤ w ∧ ∀ i ∈ s.vars j, x i = s.word j i
  local_test := by
    intro j _ x y h
    by_cases hw : (s.vars j).card ≤ w
    · simp only [ite_eq_left hw] at h
      exact propext (and_congr_right fun _ => forall_congr' fun i =>
        forall_congr' fun hi => by rw [h i hi])
    · simp [hw]

omit [DecidableEq ι] [Fintype ι] in
theorem short_width (w : ℕ) : (s.short w).width w := by
  intro j _
  simp only [short]
  split <;> simp_all

omit [DecidableEq ι] [Fintype ι] in
theorem short_le (w : ℕ) (x : ι → Bool) :
    (s.short w).hit x ≤ s.family.hit x := by
  by_cases h : (s.short w).rank x < s.m
  · have hx : (s.short w).hit x = 1 := ite_eq_left h
    obtain ⟨j,hj,hx'⟩ := ((s.short w).hit_iff _).mp hx
    rw [hx,(s.family.hit_iff x).mpr ⟨j,hj,hx'.2⟩]
  · have hx : (s.short w).hit x = 0 := ite_eq_right h
    rw [hx,Family.hit]
    split <;> simp

omit [DecidableEq ι] [Fintype ι] in
theorem short_error (w : ℕ) :
    ∃ A : ℕ → Finset ι,
      (∀ x : ι → Bool, s.family.hit x - (s.short w).hit x ≤
        ∑ j ∈ range s.m, if (s.vars j).card ≤ w then 0 else pattern (A j) (s.word j) x) ∧
      ∀ j, w < (s.vars j).card → (A j).card = w := by
  have h (j) : ∃ A ⊆ s.vars j, A.card = min w (s.vars j).card :=
    exists_subset_card_eq (min_le_right _ _)
  choose A ha hb using h
  let B := fun j => if (s.vars j).card ≤ w then ∅ else A j
  have he (j) (hj : w < (s.vars j).card) : (B j).card = w := by
    simp [B,hj.not_ge,hb,min_eq_left hj.le]
  refine ⟨B,?_,he⟩
  intro x
  let t (j) := if (s.vars j).card ≤ w then 0 else pattern (B j) (s.word j) x
  have ht (j) (_ : j ∈ range s.m) : 0 ≤ t j := by
    unfold t pattern
    split
    · simp
    · exact prod_nonneg fun _ _ => by split <;> simp
  have hn := sum_nonneg ht
  change _ ≤ ∑ j ∈ range s.m, t j
  by_cases h1 : s.family.rank x < s.m
  · have hu : s.family.hit x = 1 := ite_eq_left h1
    obtain ⟨j,hj,hx⟩ := (s.family.hit_iff _).mp hu
    change ∀ i ∈ s.vars j, x i = s.word j i at hx
    by_cases hj' : (s.vars j).card ≤ w
    · rw [hu,((s.short w).hit_iff _).mpr ⟨j,hj,hj',hx⟩,sub_self]
      exact hn
    · have hb : t j = 1 := by
        unfold t
        rw [ite_eq_right hj',pattern]
        apply prod_eq_one
        intro i hi
        rw [show B j = A j by simp [B,hj']] at hi
        rw [ite_eq_left (hx i (ha _ hi))]
      refine le_trans ?_ (single_le_sum ht (mem_range.mpr hj))
      rw [hb,hu,Family.hit]
      split <;> norm_num
  · rw [show s.family.hit x = 0 from ite_eq_right h1,Family.hit]
    split <;> linarith

theorem deleted {μ : Law (ι → Bool)} (hu : Uniform k μ) (hw : w ≤ k) :
    μ.mean s.family.hit - μ.mean (s.short w).hit ≤ s.m * (1/2:ℝ)^w := by
  obtain ⟨A,h,hA⟩ := s.short_error w
  refine le_trans (le_of_eq (μ.sub s.family.hit (s.short w).hit).symm) ((μ.mono h).trans ?_)
  rw [Law.sums]
  have h' : ∑ _j ∈ range s.m, (1/2:ℝ)^w = s.m * (1/2:ℝ)^w := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [← h']
  refine sum_le_sum fun j _ => ?_
  by_cases hj : (s.vars j).card ≤ w
  · simp only [ite_eq_left hj,Law.const]
    positivity
  · have ha := hA j (lt_of_not_ge hj)
    simp only [ite_eq_right hj,hu _ (ha.trans_le hw),ha,le_refl]

end Formula

theorem Family.prob_le {α : ι → Type*} [∀ i, Fintype (α i)]
    (s : Family α) (π : ∀ i, Law (α i)) : s.prob π ≤ 1 :=
  ((law π).mono (g := fun _ => 1) (f := s.hit) fun x => by unfold hit; split <;> simp).trans_eq
    ((law π).const 1)

/-- The size bound with a free truncation width. -/
theorem size (hg : 0 < γ) (hg' : γ < betaStar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type u} [DecidableEq ι] [Fintype ι] (s : Formula ι) {w k : ℕ},
      1 ≤ w → C * w * (harmonic w)^2 ≤ k →
      ∀ μ, Uniform k μ → |μ.mean s.family.hit - s.family.prob fair| ≤
        s.m * (1/2:ℝ)^w + C * Real.exp (-(γ * (k:ℝ)/w)) := by
  obtain ⟨C,hC,h⟩ := fair_independent.{u} hg hg'
  refine ⟨C,hC,?_⟩
  intro ι _ _ s w k hw hk μ hu
  have h1 : w ≤ k := (Nat.cast_le (α := ℝ)).mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg w) hC).trans
      ((le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hC) (Nat.cast_nonneg w)) (one_le_pow₀ (harmonic_one_le hw))).trans hk))
  have h2 := (h (s.short w) hw (s.short_width w) hk).2 μ hu.matches
  have h3 := h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by linarith) ((s.short w).prob_le fair)) (Real.exp_pos _).le)
  have h4 := s.deleted hu h1
  have h5 := s.deleted (μ := law fair) (uniform_iff.mpr (fun _ _ _ _ => rfl)) h1
  have h6 := μ.mono (s.short_le w)
  have h7 := (law fair).mono (s.short_le w)
  unfold Family.prob at *
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

end HypercubeSieve.Product
