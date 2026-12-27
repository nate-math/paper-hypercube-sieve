module

public import Paper.BlockScale

/-! Combine all tests reading a single coprime factor, including repeated powers of the same prime. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace HypercubeSieve.Counts


open ProgressionSieve
variable {a : Tests} {m M : ℕ} {Y : ℝ}

structure GroupedTests (a : Tests) (m M : ℕ) (Y : ℝ) where
  S : Finset ℕ
  blocks : Blocks S id
  size : ∀ q ∈ S, (q:ℝ) ≤ Y
  dvd : ∀ q ∈ S, q ∣ M
  cover : ∀ i < m, (a i).bad ≠ ∅ → ∃ q ∈ S, (a i).q ∣ q

namespace GroupedTests

def combine (a : Tests) (m q : ℕ) (n : ℤ) : ℝ := by
  classical
  exact if ∃ i < m, (a i).q ∣ q ∧ (a i).hit n = 1 then 1 else 0

theorem values (q : ℕ) (n : ℤ) : combine a m q n = 0 ∨ combine a m q n = 1 := by
  unfold combine; split <;> simp

theorem test (q : ℕ) (n : ℤ) :
    combine a m q n = 1 ↔ ∃ i < m, (a i).q ∣ q ∧ (a i).hit n = 1 := by
  simp [combine]

theorem read {S : Finset ℕ} : Local S id (combine a m) := by
  intro q _ u v he
  have heq (i : ℕ) (hd : (a i).q ∣ q) : (a i).hit u = (a i).hit v :=
    (a i).hit_congr (by
      simpa using congrArg (ZMod.castHom hd (ZMod (a i).q)) he)
  have hv : combine a m q u = 1 ↔ combine a m q v = 1 := by
    rw [test,test]
    exact exists_congr fun i => and_congr_right fun _ =>
      and_congr_right fun hd => by rw [heq i hd]
  rcases values (a := a) (m := m) q u with hu|hu <;>
    rcases values (a := a) (m := m) q v with ht|ht <;> simp_all

variable (g : GroupedTests a m M Y)

theorem same : missed g.S (combine a m) = miss a m := by
  ext n
  rcases dichotomy a m n with ⟨hf,_,hz⟩|⟨hf,_⟩
  · rw [hf]
    refine prod_eq_one fun q _ => ?_
    have he : combine a m q n ≠ 1 := by
      rw [ne_eq,test]
      rintro ⟨i,hi,_,he⟩
      linarith [hz i hi]
    rw [((values q n).resolve_right he),sub_zero]
  · rw [hf]
    rw [miss,prod_eq_zero_iff] at hf
    obtain ⟨i,hi,he⟩ := hf
    have ht := (sub_eq_zero.mp he).symm
    have hb : (a i).bad ≠ ∅ := by intro e; simp [Test.hit,e] at ht
    obtain ⟨q,hq,hd⟩ := g.cover i (mem_range.mp hi) hb
    exact prod_eq_zero hq (sub_eq_zero.mpr ((test q n).mpr ⟨i,mem_range.mp hi,hd,ht⟩).symm)

theorem full (hM : 0 < M) :
    avg (window M 0) (miss a m) = refMass g.S (frac id (combine a m)) := by
  rw [← g.same]
  exact g.blocks.exact_miss read hM g.dvd 0

def of_coprime (hd : Divides a m M) (hs : ∀ i < m, ((a i).q:ℝ) ≤ Y)
    (hc : ∀ i < m, ∀ j < m, i ≠ j → Nat.Coprime (a i).q (a j).q) :
    GroupedTests a m M Y where
  S := (range m).image (fun i => (a i).q)
  blocks := by
    constructor
    · intro q hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact (a i).pos
    · intro q hq r hr hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
      exact hc i (mem_range.mp hi) j (mem_range.mp hj) (by rintro rfl; contradiction)
  size q hq := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact hs i (mem_range.mp hi)
  dvd q hq := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact hd i (mem_range.mp hi)
  cover i hi _ := ⟨_,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,dvd_refl _⟩

theorem divides_at {u v p : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : p.Prime)
    (hr : u.primeFactors.card ≤ 1) (hd : p ∣ u)
    (hle : u.factorization p ≤ v.factorization p) : u ∣ v := by
  apply (Nat.factorization_le_iff_dvd hu.ne' hv.ne').mp
  intro q
  by_cases he : u.factorization q = 0
  · rw [he]; exact Nat.zero_le _
  have hq : q ∈ u.primeFactors := by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr he
  rw [card_le_one.mp hr q hq p (Nat.mem_primeFactors.mpr ⟨hp,hd,hu.ne'⟩)]
  exact hle

def of_rank_one (hd : Divides a m M) (hs : ∀ i < m, ((a i).q:ℝ) ≤ Y)
    (hr : ∀ i < m, (a i).bad ≠ ∅ → (a i).q.primeFactors.card ≤ 1) :
    GroupedTests a m M Y := by
  classical
  let R := ((range m).filter fun i => (a i).bad ≠ ∅).image (fun i => (a i).q)
  have fact (q) (hq : q ∈ R) :
      0 < q ∧ (q:ℝ) ≤ Y ∧ q ∣ M ∧ q.primeFactors.card ≤ 1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact ⟨(a i).pos,hs i hi',hd i hi',hr i hi' (mem_filter.mp hi).2⟩
  let S := R.filter fun q => ∀ r ∈ R, q ∣ r → r ≤ q
  have sub : S ⊆ R := filter_subset _ _
  refine ⟨S,⟨fun q hq => (fact q (sub hq)).1,?_⟩,fun q hq => (fact q (sub hq)).2.1,
    fun q hq => (fact q (sub hq)).2.2.1,?_⟩
  · intro u hu v hv hn
    change Nat.Coprime u v
    by_contra he
    obtain ⟨p,hp,hpu,hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    obtain ⟨u0,_,_,ur⟩ := fact u (sub hu)
    obtain ⟨v0,_,_,vr⟩ := fact v (sub hv)
    rcases le_total (u.factorization p) (v.factorization p) with h|h
    · have hdiv := divides_at u0 v0 hp ur hpu h
      exact hn (le_antisymm (Nat.le_of_dvd v0 hdiv) ((mem_filter.mp hu).2 _ (sub hv) hdiv))
    · have hdiv := divides_at v0 u0 hp vr hpv h
      exact hn (le_antisymm ((mem_filter.mp hv).2 _ (sub hu) hdiv) (Nat.le_of_dvd u0 hdiv))
  · intro i hi hb
    have hq : (a i).q ∈ R := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hb⟩,rfl⟩
    obtain ⟨q,hq,hmax⟩ := (R.filter fun r => (a i).q ∣ r).exists_max_image id
      ⟨_,mem_filter.mpr ⟨hq,dvd_refl _⟩⟩
    have hv := mem_filter.mp hq
    exact ⟨q, mem_filter.mpr ⟨hv.1,fun r hr he => hmax r (mem_filter.mpr
      ⟨hr,dvd_trans hv.2 he⟩)⟩,hv.2⟩

end GroupedTests

end HypercubeSieve.Counts
