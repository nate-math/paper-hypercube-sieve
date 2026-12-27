module

public import Paper.Independence

/-! On the Boolean cube, finite sums of local terms are ordinary multilinear polynomials. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Product

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {k : ℕ}

/-- Interpret a bit as zero or one and take the squarefree monomial on S. -/
def monomial (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (1:ℝ) else 0

def Multilinear (k : ℕ) (f : (ι → Bool) → ℝ) :=
  ∃ c : Finset ι → ℝ, ∀ x,
    f x = ∑ S : Finset ι with S.card ≤ k, c S * monomial S x

theorem monomial_bits (S U : Finset ι) :
    monomial S (bits U) = if S ⊆ U then 1 else 0 := by
  unfold monomial
  by_cases h : S ⊆ U
  · exact (prod_eq_one fun i hi => ite_eq_left ((bits_true _ _).mpr (h hi))).trans (ite_eq_left h).symm
  obtain ⟨i,hi,hu⟩ := not_subset.mp h
  exact (prod_eq_zero hi (ite_eq_right (fun h' => hu ((bits_true _ _).mp h')))).trans
    (ite_eq_right h).symm

theorem high_zero {f : (ι → Bool) → ℝ} (h : Degree k f) (S : Finset ι) (hk : k < S.card) :
    mob (f ∘ bits) S = 0 := by
  induction h with
  | @term A f ha h =>
    have hh : ¬ S ⊆ A := fun h => hk.not_ge ((card_le_card h).trans ha)
    obtain ⟨i,hi,hn⟩ := not_subset.mp hh
    refine mob_ignore _ hi fun T => h _ _ fun j hj => ?_
    have hj' : j ≠ i := fun he => hn (he ▸ hj)
    simp [bits,hj']
  | @add f g _ _ hf hg =>
    have he : mob ((fun x => f x + g x) ∘ bits) S =
        mob (f ∘ bits) S + mob (g ∘ bits) S := by
      simp [mob,mul_add,sum_add_distrib]
    rw [he,hf,hg,add_zero]

theorem Degree.multilinear {f : (ι → Bool) → ℝ} (h : Degree k f) : Multilinear k f := by
  refine ⟨mob (f ∘ bits),?_⟩
  intro x
  obtain ⟨U,rfl⟩ := bits.surjective x
  have he : univ.filter (fun S => S ⊆ U) = U.powerset := by ext; simp
  have hz (S : Finset ι) :
      (if S.card ≤ k then mob (f ∘ bits) S * monomial S (bits U) else 0) =
        if S ⊆ U then mob (f ∘ bits) S else 0 := by
    by_cases hk : S.card ≤ k
    · simp [hk,monomial_bits]
    · simp [hk,high_zero h _ (not_le.mp hk)]
  rw [sum_filter]
  simp_rw [hz]
  rw [← sum_filter,he,mob_sum]
  rfl

/-- One assignment on S, represented by the restriction of z to S. -/
def pattern (S : Finset ι) (z x : ι → Bool) : ℝ :=
  ∏ i ∈ S, if x i = z i then (1:ℝ) else 0

omit [DecidableEq ι] [Fintype ι] in
theorem pattern_reads (S : Finset ι) (z : ι → Bool) : Reads S (pattern S z) :=
  fun _ _ h => prod_congr rfl fun i hi => by rw [h i hi]

theorem fair_pattern (S : Finset ι) (z : ι → Bool) :
    (law fair).mean (pattern S z) = (1/2:ℝ)^S.card := by
  let p := fun i (a : Bool) => if i ∈ S then (if a = z i then (1:ℝ) else 0) else 1
  have h (x : ι → Bool) : pattern S z x = ∏ i, p i (x i) := by
    simp [p,pattern]
  have he (i : ι) : (∑ a : Bool, (fair i).mass a * p i a) =
      if i ∈ S then (1/2:ℝ) else 1 := by
    by_cases hi : i ∈ S <;> cases hz : z i <;> norm_num [fair,p,hi,hz]
  rw [Law.mean_real]
  simp_rw [h]
  simp only [law,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => (fair i).mass a * p i a)]
  simp_rw [he]
  simp

/-- Every prescribed pattern on at most k bits has probability 2 to
the power minus the number of those bits. -/
def Uniform (k : ℕ) (μ : Law (ι → Bool)) :=
  ∀ S : Finset ι, S.card ≤ k → ∀ z, μ.mean (pattern S z) = (1/2:ℝ)^S.card

theorem Uniform.matches {μ : Law (ι → Bool)} (hu : Uniform k μ) :
    Matches k μ (law fair) := by
  intro S hs f hf
  obtain ⟨c,hc⟩ := (Degree.term hs hf).multilinear
  rw [funext hc, Law.sums,Law.sums]
  refine sum_congr rfl fun A hA => ?_
  rw [Law.mul,Law.mul]
  have hm : monomial A = pattern A (fun _ => true) := rfl
  rw [hm,hu A (mem_filter.mp hA).2,fair_pattern]

theorem uniform_iff {μ : Law (ι → Bool)} : Uniform k μ ↔ Matches k μ (law fair) := by
  refine ⟨Uniform.matches,?_⟩
  intro h S hs z
  exact (h S hs _ (pattern_reads S z)).trans (fair_pattern S z)

end HypercubeSieve.Product
