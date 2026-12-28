module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Three results on the hypercube sieve

Choose any finite list of sets of forbidden residues. We compare the fraction
of integers avoiding all of them on a translated interval and on a full period.
Subtracting these two fractions gives the negative of the discrepancy for hits.

The first assertion gives an error relative to the fraction hit, including
when that fraction is zero. The other two describe the exact ranges for
absolute error. They group tests of equal modulus by taking their union.
Only these three statements are selected for comparison.
-/

@[expose] public section
noncomputable section

open Finset Filter Real
open scoped Topology

namespace ProgressionSieve

/-- Mean over a finite set of integers. All windows below have positive length. -/
def avg (s : Finset ℤ) (f : ℤ → ℝ) : ℝ := (∑ n ∈ s, f n) / s.card

/-- A positive modulus and any subset of its residues, possibly empty. -/
structure Test where
  q : ℕ
  pos : 0 < q
  bad : Finset (Fin q)

/-- Indicator that the Euclidean remainder of n is forbidden. -/
def Test.hit (a : Test) (n : ℤ) : ℝ :=
  if (⟨(n % (a.q : ℤ)).toNat, by
    have hq : (0 : ℤ) < a.q := Int.natCast_pos.mpr a.pos
    exact (Int.toNat_lt (Int.emod_nonneg n hq.ne')).mpr (Int.emod_lt_of_pos n hq)⟩ : Fin a.q) ∈ a.bad then 1 else 0

/-- Only the first m entries of this sequence are used. -/
abbrev Tests := ℕ → Test

/-- Indicator that none of the first m tests hits n. -/
def miss (a : Tests) (m : ℕ) (n : ℤ) := ∏ i ∈ range m, (1 - (a i).hit n)

/-- The X integers starting at z. -/
def window (X : ℕ) (z : ℤ) := (range X).image fun i : ℕ => z + (i : ℤ)

/-- M is a multiple of every modulus in the list. -/
def Divides (a : Tests) (m M : ℕ) : Prop := ∀ j < m, (a j).q ∣ M

/-- One test for each modulus from 1 to m. -/
def grouped (a : Tests) (m : ℕ) := ∀ i < m, (a i).q = i+1

/-- Only primes may carry nonempty forbidden sets. -/
def primesOnly (a : Tests) (m : ℕ) :=
  ∀ i < m, (a i).bad ≠ ∅ → Nat.Prime (a i).q

/-- A full period for grouped tests, since every modulus divides m factorial. -/
def periodSet (m : ℕ) := window m.factorial 0

/-- Interval survival density minus periodic survival density. -/
def gap (a : Tests) (m X : ℕ) (z : ℤ) :=
  avg (window X z) (miss a m) - avg (periodSet m) (miss a m)

/-- Sequences of lengths tending to infinity and real cutoffs between 2 and X. -/
structure Scales where
  X : ℕ → ℕ
  Y : ℕ → ℝ
  large : Tendsto X atTop atTop
  lower : ∀ n, 2 ≤ Y n
  upper : ∀ n, Y n ≤ X n

/-- Number of available moduli at this cutoff. -/
def Scales.size (p : Scales) (n : ℕ) := ⌊p.Y n⌋₊
/-- Natural logarithm of the cutoff. -/
def Scales.logY (p : Scales) (n : ℕ) := log (p.Y n)
/-- Natural logarithm of the interval length. -/
def Scales.logX (p : Scales) (n : ℕ) := Real.log (p.X n)

/-- Uniform savings of every fixed power of Y hold exactly when log Y
is little-o of the square root of log X. This applies both to unrestricted
systems and to systems supported on primes. -/
theorem intervalRange (p : Scales) (prime : Bool) :
    (∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      ∀ (a : Tests), grouped a (p.size n) → (prime = true → primesOnly a (p.size n)) →
      ∀ z : ℤ, |gap a (p.size n) (p.X n) z| ≤ K * exp (-A*log (p.Y n))) ↔
    (∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, log (p.Y n) ≤ c * √(log (p.X n))) := by
  sorry

end ProgressionSieve

namespace HypercubeSieve
open ProgressionSieve

/-- Logarithmic ratio of interval length to cutoff. -/
def rho (X : ℕ) (Y : ℝ) := Real.log X / Real.log Y

/-- The r-th harmonic number. -/
def harmonic (r : ℕ) : ℝ := ∑ j ∈ range r, 1 / ((j:ℝ) + 1)

/-- A single absolute constant works for all lists, ranks, periods and starts.
Only moduli carrying nonempty forbidden sets must satisfy the rank bound. -/
theorem sieve148 :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Tests) (m M X r : ℕ) (Y : ℝ),
      0 < M → Divides a m M → 2 ≤ Y → Y ≤ (X:ℝ) →
      (∀ i < m, ((a i).q:ℝ) ≤ Y) → 1 ≤ r →
      (∀ i < m, (a i).bad ≠ ∅ → (a i).q.primeFactors.card ≤ r) →
      C * (harmonic r)^2 ≤ rho X Y → ∀ z : ℤ,
      |avg (window X z) (miss a m) - avg (window M 0) (miss a m)| ≤
        C * (1 - avg (window M 0) (miss a m)) * Real.exp (-(0.148 * rho X Y)) := by
  sorry

/-- A restriction on lists of tests. -/
abbrev Family := Tests → ℕ → Prop

/-- Each active modulus has at most r distinct prime factors. -/
def ofRank (r : ℕ) : Family := fun a m =>
  ∀ j < m, (a j).bad ≠ ∅ → (a j).q.primeFactors.card ≤ r

/-- All absolute discrepancies in a family, with zero included. -/
def defects (A : Family) (X : ℕ) (Y : ℝ) : Set ℝ :=
  insert 0 {e | ∃ (a : Tests) (z : ℤ), grouped a ⌊Y⌋₊ ∧ A a ⌊Y⌋₊ ∧
    e = |gap a ⌊Y⌋₊ X z|}

/-- Worst absolute discrepancy over all admissible lists and starts. -/
def delta (A : Family) (X : ℕ) (Y : ℝ) := sSup (defects A X Y)
end HypercubeSieve

namespace ProgressionSieve.Scales
open HypercubeSieve Asymptotics

/-- Worst error along the chosen sequences. -/
def err (p : Scales) (A : HypercubeSieve.Family) (n : ℕ) := delta A (p.X n) (p.Y n)

/-- At each fixed positive rank the worst error tends to zero exactly when
log Y is little-o of log X. Sufficiency for unbounded ranks remains open. -/
theorem vanishing_rank (p : Scales) {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (p.err (ofRank r)) atTop (𝓝 0) ↔ p.logY =o[atTop] p.logX := by
  sorry

end ProgressionSieve.Scales
