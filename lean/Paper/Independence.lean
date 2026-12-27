module

public import Paper.ProductGap
public import Paper.Scale

/-! Uniform bounds independent of the alphabet sizes and the number of terms. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Product
universe u v

variable {ι : Type u} {α : ι → Type v} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable {k w : ℕ} {δ u' γ β b C p : ℝ}

def limit (β δ u : ℝ) := max (16*K β) (max (2/δ) (32/(u*δ^2)))

theorem limit_one (h : Good β) (δ u : ℝ) : 1 ≤ limit β δ u :=
  le_max_of_le_left (by linarith [h.one_le])

theorem scales (hb : Good β) (hd : 0 < δ) (hu : 0 < u') (he : 2*u' = 1-δ)
    (hw : 1 ≤ w) (hk : limit β δ u' * w * (harmonic w)^2 ≤ k) :
    0 < u'*k ∧ 2*(u'*k+w) ≤ k ∧ 32*(harmonic w)^2*(w/(u'*k)) ≤ δ^2 := by
  have h₀ := limit_one hb δ u'
  have h₁ : 2/δ ≤ limit β δ u' := le_max_of_le_right (le_max_left _ _)
  have h₂ : 32/(u'*δ^2) ≤ limit β δ u' := le_max_of_le_right (le_max_right _ _)
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  have hhm := one_le_pow₀ (harmonic_one_le hw) (n := 2)
  have h₃ := (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans h₀) hw'.le) hhm).trans hk
  have hpos : 0 < (k:ℝ) :=
    (mul_pos (zero_lt_one.trans_le h₀) hw').trans_le h₃
  refine ⟨mul_pos hu hpos,?_,?_⟩
  · have ha := (mul_le_mul_of_nonneg_right h₁ hw'.le).trans h₃
    rw [div_mul_eq_mul_div,div_le_iff₀ hd] at ha
    linarith [congrArg (· * (k:ℝ)) he]
  · have ha := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ hw'.le) (sq_nonneg _)).trans hk
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ha
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

theorem saving (_hw : 1 ≤ w) (hp : 0 ≤ p) (hb : Good β)
    (hr : γ ≤ b*u'*(1-δ)) :
    16 * Real.exp (-(b/w*((1-δ)*(u'*k)))) * (K β * p) ≤
      limit β δ u' * p * Real.exp (-(γ * (k:ℝ)/w)) := by
  have h₁ : 16 * K β ≤ limit β δ u' := le_max_left _ _
  have h₂ : γ * (k:ℝ)/w ≤ b/w*((1-δ)*(u'*k)) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg k))
      (Nat.cast_nonneg w)).trans_eq (by ring)
  rw [show 16 * Real.exp (-(b/w*((1-δ)*(u'*k)))) * (K β * p) =
    16*K β*p*Real.exp (-(b/w*((1-δ)*(u'*k)))) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hp)
    (Real.exp_le_exp.mpr (neg_le_neg h₂)) (Real.exp_pos _).le
    (mul_nonneg (zero_le_one.trans (limit_one hb _ _)) hp)

theorem Sandwich.grow {μ : Law (World α)} {f a b : World α → ℝ} {ε η : ℝ}
    (h : Sandwich k μ f ε a b) (he : ε ≤ η) : Sandwich k μ f η a b :=
  ⟨h.lower,h.upper,h.minor,h.major,h.gap.trans he⟩

/-- Every finite product. Matching the marginals of order at most k is sufficient. -/
theorem independent (hg : 0 < γ) (hg' : γ < betaStar/2) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ι : Type u} [DecidableEq ι] [Fintype ι] {α : ι → Type v} [∀ i, Fintype (α i)]
      (π : ∀ i, Law (α i)) (s : Family α) {w k : ℕ},
      1 ≤ w → s.width w → C * w * (harmonic w)^2 ≤ k →
      (∃ a b, Sandwich k (law π) s.hit
        (C * s.prob π * Real.exp (-(γ * (k:ℝ)/w))) a b) ∧
      ∀ μ, Matches k μ (law π) →
        |μ.mean s.hit - s.prob π| ≤ C * s.prob π * Real.exp (-(γ * (k:ℝ)/w)) := by
  obtain ⟨b,d,t,hb,hd,hd',hu,he,hr⟩ := Scale.choose hg hg'
  refine ⟨limit b d t,limit_one hb _ _,?_⟩
  intro ι _ _ α _ π s w k hw hs hk
  obtain ⟨hq,ht,hn⟩ := scales hb hd hu he hw hk
  obtain ⟨a,b,h⟩ := s.sandwich π hw hs hb hq hd hd'.le ht hn
  have h' := h.grow (saving hw (s.prob_nonneg π) hb hr)
  exact ⟨⟨a,b,h'⟩,fun μ hm => h'.compare hm⟩

/-- Fair bits. The Family type allows arbitrary predicates of width w,
and hence every DNF with at most w literals per term. -/
theorem fair_independent (hg : 0 < γ) (hg' : γ < betaStar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type u} [DecidableEq ι] [Fintype ι]
      (s : Family (fun _ : ι => Bool)) {w k : ℕ},
      1 ≤ w → s.width w → C * w * (harmonic w)^2 ≤ k →
      (∃ a b, Sandwich k (law fair) s.hit
        (C * s.prob fair * Real.exp (-(γ * (k:ℝ)/w))) a b) ∧
      ∀ μ, Matches k μ (law fair) →
        |μ.mean s.hit - s.prob fair| ≤ C * s.prob fair * Real.exp (-(γ * (k:ℝ)/w)) := by
  obtain ⟨b,d,t,hb,hd,hd',hu,he,hr⟩ := Scale.choose
    (by linarith : 0 < γ/2) (by linarith)
  refine ⟨limit b d t,limit_one hb _ _,?_⟩
  intro ι _ _ s w k hw hs hk
  obtain ⟨hq,ht,hn⟩ := scales hb hd hu he hw hk
  obtain ⟨a,c,h⟩ := s.bit_sandwich hw hs hb hq hd hd'.le ht hn
  have h' := h.grow (saving hw (s.prob_nonneg fair) hb (show γ ≤ 2*b*t*(1-d) by linarith))
  exact ⟨⟨a,c,h'⟩,fun μ hm => h'.compare hm⟩

end HypercubeSieve.Product
