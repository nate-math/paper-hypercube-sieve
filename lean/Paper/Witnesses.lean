module

public import Paper.Delta

/-! Witnesses on a fixed cyclic group, stable under translation, disjunction and conjunction. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Amplify

open Spacing


variable {M : ℕ} {Y Z : ℝ} {f g : ZMod M → ℝ}

/-- All classes in a single witness are required to lie in the hit set. -/
def cert (f : ZMod M → ℝ) (q : ℕ) (x : ZMod M) : Prop :=
  q ∣ M ∧ ∀ t, f (x + (q:ZMod M)*t) = 1

structure Admits (Y : ℝ) (f : ZMod M → ℝ) : Prop where
  bit : ∀ x, f x = 0 ∨ f x = 1
  cover : ∀ x, f x = 1 → ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ Y ∧ cert f q x

theorem cert_shift (f : ZMod M → ℝ) (q : ℕ) (x t : ZMod M) :
    cert f q (x+q*t) ↔ cert f q x := by
  refine and_congr_right fun _ => ⟨fun h u => ?_, fun h u => ?_⟩
  · simpa only [add_assoc, ← mul_add, show t+(u-t) = u by abel] using h (u-t)
  · simpa only [mul_add, add_assoc] using h (t+u)

theorem cert.self {x : ZMod M} {q : ℕ} (h : cert f q x) : f x = 1 := by
  simpa using h.2 0

theorem admits_hit [NeZero M] {s : System M} (h : s.bounded Y) : Admits Y s.hit := by
  refine ⟨s.hit_values, fun x hx => ?_⟩
  obtain ⟨j,hj,hx⟩ := (s.hit_iff _).mp hx
  exact ⟨_,s.pos hj,h _ hj,s.dvd _ hj,
    fun t => (s.hit_iff _).mpr ⟨j,hj,(s.periodic _ hj _ _).mpr hx⟩⟩

theorem admits_zero : Admits Y (0 : ZMod M → ℝ) :=
  ⟨fun _ => Or.inl rfl, by simp⟩

theorem Admits.translate (hf : Admits Y f) (a : ZMod M) :
    Admits Y (fun x => f (x+a)) := by
  refine ⟨fun _ => hf.bit _, fun x hx => ?_⟩
  obtain ⟨q,hq,hs,hd,h⟩ := hf.cover (x+a) hx
  exact ⟨q,hq,hs,hd,fun u => by dsimp only; rw [add_right_comm]; exact h u⟩

theorem Admits.disj (hf : Admits Y f) (hg : Admits Y g) :
    Admits Y (fun x => f x + (1-f x)*g x) := by
  constructor
  · intro x
    rcases hf.bit x with h | h <;> simp [h,hg.bit x]
  intro x hx
  rcases hf.bit x with h | h
  · obtain ⟨q,hq,hs,hd,hu⟩ := hg.cover x (by simpa [h] using hx)
    exact ⟨q,hq,hs,hd,fun u => by dsimp only; rw [hu]; ring⟩
  · obtain ⟨q,hq,hs,hd,hu⟩ := hf.cover x h
    exact ⟨q,hq,hs,hd,fun u => by simp [hu]⟩

theorem Admits.conj (hf : Admits Y f) (hg : Admits Z g) :
    Admits (Y*Z) (fun x => f x * g x) := by
  constructor
  · intro x
    rcases hf.bit x with h | h <;> simp [h,hg.bit x]
  intro x hx
  have h : f x = 1 ∧ g x = 1 := by
    rcases hf.bit x with h | h <;> simp_all
  obtain ⟨q,hq,hs,hd,hu⟩ := hf.cover x h.1
  obtain ⟨r,hr,ht,he,hv⟩ := hg.cover x h.2
  refine ⟨q.lcm r,Nat.lcm_pos hq hr,?_,Nat.lcm_dvd hd he,fun t => ?_⟩
  · refine le_trans (Nat.cast_le.mpr (Nat.lcm_le_mul hq hr)) ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hs ht (by positivity) ((Nat.cast_nonneg q).trans hs)
  · have lift (z : ZMod M → ℝ) (a : ℕ) (ha : a ∣ q.lcm r)
        (hz : ∀ u, z (x+a*u) = 1) : z (x+(q.lcm r:ℕ)*t) = 1 := by
      obtain ⟨b,hb⟩ := ha
      rw [hb, Nat.cast_mul, mul_assoc]
      exact hz _
    dsimp only
    rw [lift f q (Nat.dvd_lcm_left q r) hu, lift g r (Nat.dvd_lcm_right q r) hv, one_mul]

end HypercubeSieve.Amplify
