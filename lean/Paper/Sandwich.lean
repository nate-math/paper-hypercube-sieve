module

public import Paper.ProductMask

/-!
# Pointwise polynomials for the union

D is the high part of W. On a hit the part W minus D, together with
a scalar product, gives exactly one. On a miss W vanishes.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace symmDiff

namespace HypercubeSieve.Product

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)]
variable (π : ∀ i, Law (α i)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace Mask
variable {s : Family α} {L T : ℝ} (a : Mask s L T F)


def piece (S : Finset ι) (x : World α) :=
  ⟪a.col S, part π (a.row ∘ s.rank) S x⟫

def W (x : World α) := ∑ S, a.piece π S x

def highPiece (S : Finset ι) (x : World α) :=
  if L < (S.card:ℝ) then a.piece π S x else 0

def D (x : World α) := ∑ S, a.highPiece π S x

def vector (S : Finset ι) (x : World α) :=
  if L < (S.card:ℝ) then part π s.hit S x • a.col S else 0

def Z (x : World α) := ∑ S, a.vector π S x

def lower (x : World α) := 2*a.W π x - (a.W π x)^2

def upper (x : World α) := a.lower π x + 2*((a.D π x)^2 + ‖a.Z π x‖^2)

theorem expand (S : Finset ι) (x : World α) :
    a.piece π S x =
      ∑ j ∈ range s.m, a.weight (S \ s.vars j) * part π (s.slice j) S x := by
  rw [piece, s.label_part π a.row a.miss, inner_sum]
  exact sum_congr rfl fun j hj => by
    rw [inner_smul_right,real_inner_comm,a.factor j (mem_range.mp hj),mul_comm]

theorem low_piece (S : Finset ι) (hS : (S.card:ℝ) ≤ L) (x : World α) :
    a.piece π S x = part π s.hit S x := by
  have he : s.hit = fun x => ∑ j ∈ range s.m, s.slice j x :=
    funext fun x => (s.slices x).symm
  rw [a.expand,he,part_sum]
  exact sum_congr rfl fun j hj => by rw [a.low _ (mem_range.mp hj) _ hS,one_mul]

theorem off {x : World α} (hx : s.hit x = 0) : a.W π x = 0 := by
  simp only [W,expand]
  rw [sum_comm]
  exact sum_eq_zero fun j hj => preserve π (s.vars j) _ a.one (s.slice j) x 0
    (s.miss hx (mem_range.mp hj))

theorem on {x : World α} {j : ℕ} (hj : j < s.m) (hx : s.test j x) :
    (a.W π x - a.D π x) + ⟪a.row j,a.Z π x⟫ = 1 := by
  have h : ∀ y, (∀ i ∈ s.vars j, x i = y i) → s.hit y = 1 :=
    fun y he => (s.hit_iff _).mpr ⟨j,hj,(s.local_test j hj x y he).mp hx⟩
  rw [W,D,Z,inner_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine (sum_congr rfl ?_).trans (preserve π (s.vars j) _ a.one s.hit x 1 h)
  intro S _
  unfold highPiece vector
  split
  · rw [sub_self,zero_add,inner_smul_right,a.factor _ hj,mul_comm]
  · next hS => rw [sub_zero,inner_zero_right,add_zero,a.low_piece π S (not_lt.mp hS),
      a.low j hj _ (not_lt.mp hS),one_mul]

theorem witness : Witness s.hit (a.W π) (fun x => a.W π x-a.D π x) (a.Z π) := by
  intro x
  by_cases h : s.rank x < s.m
  · have ht : s.hit x = 1 := by simp [Family.hit,h]
    obtain ⟨j,hj,hx⟩ := (s.hit_iff _).mp ht
    exact Or.inr ⟨ht,a.row j,a.unit _ hj.le,a.on π hj hx⟩
  · have ht : s.hit x = 0 := by simp [Family.hit,h]
    exact Or.inl ⟨ht,a.off π ht⟩

theorem sandwich (x : World α) :
    a.lower π x ≤ s.hit x ∧ s.hit x ≤ a.upper π x := by
  have he : s.hit x - a.lower π x = (s.hit x - a.W π x)^2 := by
    rw [lower]
    rcases a.witness π x with ⟨h,h'⟩ | ⟨h,_⟩
    · rw [h,h']; ring
    · rw [h]; ring
  constructor
  · exact sub_nonneg.mp ((sq_nonneg _).trans he.ge)
  · have h := (a.witness π).charge x
    rw [show a.W π x - (a.W π x - a.D π x) = a.D π x by ring] at h
    unfold upper
    linarith

theorem pure_piece (S : Finset ι) : Pure π S (a.piece π S) :=
  (pure_part π _ _).inner _

theorem pure_high (S : Finset ι) : Pure π S (a.highPiece π S) := by
  by_cases h : L < (S.card:ℝ)
  · unfold highPiece
    simp only [ite_eq_left h]
    exact a.pure_piece π S
  · unfold highPiece
    simp only [ite_eq_right h]
    exact Pure.zero

theorem pure_vector (S : Finset ι) : Pure π S (a.vector π S) := by
  unfold vector
  by_cases h : L < (S.card:ℝ)
  · simp only [ite_eq_left h]
    exact (pure_part π s.hit S).scalar _
  · simp only [ite_eq_right h]
    exact Pure.zero

theorem degree {k : ℕ} (hk : 2*T ≤ k) :
    Degree k (a.lower π) ∧ Degree k (a.upper π) := by
  let l := k / 2
  have hl : l + l ≤ k := by unfold l; omega
  have big (S : Finset ι) (h : ¬ S.card ≤ l) : a.col S = 0 := by
    apply a.high
    have he : k < 2*S.card := by unfold l at h; omega
    have he' : (k:ℝ) < 2*S.card := by exact_mod_cast he
    linarith
  have hw : Degree l (a.W π) := by
    refine Degree.sums univ (a.piece π) fun S _ => ?_
    by_cases h : S.card ≤ l
    · exact Degree.term h (a.pure_piece π S).reads
    · unfold piece
      simp only [big S h,inner_zero_left]
      exact Degree.const _
  have hd : Degree l (a.D π) := by
    refine Degree.sums univ (a.highPiece π) fun S _ => ?_
    by_cases h : S.card ≤ l
    · exact Degree.term h (a.pure_high π S).reads
    · unfold highPiece piece
      simp only [big S h,inner_zero_left,ite_self]
      exact Degree.const _
  have hz : Degree l (a.Z π) := by
    refine Degree.sums univ (a.vector π) fun S _ => ?_
    by_cases h : S.card ≤ l
    · exact Degree.term h (a.pure_vector π S).reads
    · unfold vector
      simp only [big S h,smul_zero,ite_self]
      exact Degree.const _
  have ha : Degree k (a.lower π) :=
    ((hw.scale 2).mono (by omega)).sub (hw.sq.mono hl)
  exact ⟨ha,ha.add (((hd.sq.add hz.norm_sq).scale 2).mono hl)⟩

end Mask
end HypercubeSieve.Product
