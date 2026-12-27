module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Integer residue sets, translated windows, elementary identities and examples. -/

@[expose] public section

open Finset Filter Real
open scoped Topology
namespace ProgressionSieve
noncomputable section

def survivors (r : ℕ) :=
  ((range 30).filter fun n => n % 6 ≠ 0 ∧ n % 10 ≠ r).card

theorem overlap : survivors 0 = 23 ∧ survivors 1 = 22 := by
  decide +kernel

def avg (s : Finset ℤ) (f : ℤ → ℝ) : ℝ := (∑ n ∈ s, f n) / s.card

structure Test where
  q : ℕ
  pos : 0 < q
  bad : Finset (Fin q)

def Test.hit (a : Test) (n : ℤ) : ℝ :=
  if (⟨(n % (a.q : ℤ)).toNat, by
    have hq : (0 : ℤ) < a.q := by exact_mod_cast a.pos
    have h := Int.emod_lt_of_pos n hq
    omega⟩ : Fin a.q) ∈ a.bad then 1 else 0

abbrev Tests := ℕ → Test

def miss (a : Tests) (m : ℕ) (n : ℤ) := ∏ i ∈ range m, (1 - (a i).hit n)
def hits (a : Tests) (m : ℕ) (n : ℤ) := ∑ i ∈ range m, (a i).hit n
def first (a : Tests) (i : ℕ) (n : ℤ) := (a i).hit n * miss a i n

theorem hit_cases (t : Test) (n : ℤ) : t.hit n = 0 ∨ t.hit n = 1 := by
  unfold Test.hit
  split <;> simp

theorem dichotomy (a : Tests) (m : ℕ) (n : ℤ) :
    (miss a m n = 1 ∧ hits a m n = 0 ∧ ∀ i < m, (a i).hit n = 0) ∨
    (miss a m n = 0 ∧ 1 ≤ hits a m n ∧ hits a m n ≤ m) := by
  induction m with
  | zero => simp [miss, hits]
  | succ m ih =>
    rw [show miss a (m+1) n = miss a m n * (1 - (a m).hit n) from prod_range_succ _ _,
        show hits a (m+1) n = hits a m n + (a m).hit n from sum_range_succ _ _]
    push_cast
    rcases ih with ⟨hf, hn, hz⟩ | ⟨hf, hl, hu⟩
    · rcases hit_cases (a m) n with h | h
      · left
        refine ⟨by rw [hf, h]; norm_num, by rw [hn, h]; norm_num, ?_⟩
        intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
        · exact h
        · exact hz i hi'
      · right
        simp [h, hf, hn]
    · right
      rcases hit_cases (a m) n with h | h <;>
        refine ⟨by simp [hf], by linarith, by linarith⟩

theorem avg_mono {s : Finset ℤ} {f g : ℤ → ℝ} (h : ∀ n ∈ s, f n ≤ g n) :
    avg s f ≤ avg s g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_add (s : Finset ℤ) (f g : ℤ → ℝ) :
    avg s (fun n => f n + g n) = avg s f + avg s g := by
  unfold avg
  rw [sum_add_distrib, add_div]

theorem avg_scale (s : Finset ℤ) (c : ℝ) (f : ℤ → ℝ) :
    avg s (fun n => c * f n) = c * avg s f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

theorem avg_sum (s : Finset ℤ) (m : ℕ) (f : ℕ → ℤ → ℝ) :
    avg s (fun n => ∑ i ∈ range m, f i n) = ∑ i ∈ range m, avg s (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

theorem avg_one_le (s : Finset ℤ) : avg s (fun _ => 1) ≤ 1 := by
  simp only [avg, sum_const, nsmul_eq_mul, mul_one]
  by_cases h : (s.card : ℝ) = 0
  · simp [h]
  · exact (div_self h).le

theorem avgCS (s : Finset ℤ) (f g : ℤ → ℝ) :
    (avg s (fun n => f n * g n))^2 ≤ avg s (fun n => (f n)^2) * avg s (fun n => (g n)^2) := by
  unfold avg
  rw [div_pow, div_mul_div_comm, sq ((s.card : ℝ))]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq s f g) (by positivity)

theorem sumCS (m : ℕ) (v : ℕ → ℝ) :
    (∑ i ∈ range m, v i)^2 ≤ (m : ℝ) * ∑ i ∈ range m, v i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ)) v

theorem schur (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (x z : ℕ → ℝ) (R : ℝ)
    (hp : ∀ i j, 0 ≤ K i j)
    (row : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ R)
    (col : ∀ j ∈ s, ∑ i ∈ s, K i j ≤ R) :
    (∑ i ∈ s, ∑ j ∈ s, K i j * (x i * z j)) ^ 2 ≤
      (R * ∑ i ∈ s, x i ^ 2) * (R * ∑ j ∈ s, z j ^ 2) := by
  let X := fun ij : ℕ × ℕ => √(K ij.1 ij.2) * x ij.1
  let Z := fun ij : ℕ × ℕ => √(K ij.1 ij.2) * z ij.2
  have h := sum_mul_sq_le_sq_mul_sq (s ×ˢ s) X Z
  have h₁ : (∑ ij ∈ s ×ˢ s, X ij ^ 2) ≤ R * ∑ i ∈ s, x i ^ 2 := by
    rw [sum_product, mul_sum]
    refine sum_le_sum fun i hi => ?_
    simp only [X, mul_pow, Real.sq_sqrt (hp _ _), ← sum_mul]
    exact mul_le_mul_of_nonneg_right (row i hi) (sq_nonneg _)
  have h₂ : (∑ ij ∈ s ×ˢ s, Z ij ^ 2) ≤ R * ∑ j ∈ s, z j ^ 2 := by
    rw [sum_product, sum_comm, mul_sum]
    refine sum_le_sum fun j hj => ?_
    simp only [Z, mul_pow, Real.sq_sqrt (hp _ _), ← sum_mul]
    exact mul_le_mul_of_nonneg_right (col j hj) (sq_nonneg _)
  have h₃ := h.trans (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans h₁))
  rw [sum_product] at h₃
  have step (i j : ℕ) : X (i,j) * Z (i,j) = K i j * (x i * z j) := by
    simp only [X, Z]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp _ _)]
  simp_rw [step] at h₃
  exact h₃

theorem firstIdentity (a : Tests) (m : ℕ) (n : ℤ) :
    ∑ i ∈ range m, first a i n = 1 - miss a m n := by
  induction m with
  | zero => simp [miss]
  | succ m ih =>
    rw [sum_range_succ, ih, first,
      show miss a (m+1) n = miss a m n * (1 - (a m).hit n) from prod_range_succ _ _]
    ring

theorem mixture (s : Finset ℕ) (w δ : ℕ → ℝ) (ε : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hone : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, |δ i| ≤ ε) : |∑ i ∈ s, w i * δ i| ≤ ε := by
  calc
    _ ≤ ∑ i ∈ s, |w i * δ i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * ε := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = ε := by rw [← sum_mul, hone, one_mul]

theorem thinning (a : Tests) (m : ℕ) (n : ℤ) (t : ℝ) :
    ∏ i ∈ range m, (1 - (1-t)*(a i).hit n) =
      t ^ (∑ i ∈ range m, if (a i).hit n = 1 then 1 else 0 : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, sum_range_succ, pow_add, ih]
    rcases hit_cases (a m) n with hv | hv <;> simp [hv]

theorem rare {F FI ε d' r : ℝ} (hF : 0 ≤ F) (hd : 0 ≤ d') (hd' : d' ≤ 1)
    (hε : 0 ≤ ε) (hu : FI ≤ (1+d')*(F+r)) (hr : r ≤ ε*F) (hs : d' ≤ ε) :
    FI ≤ (1+3*ε)*F := by
  have h := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1+d')
  linarith [mul_le_mul_of_nonneg_right hs hF, mul_le_mul_of_nonneg_right hd' (mul_nonneg hε hF)]

theorem rareLower {F FI ε d' r : ℝ}
    (hl : F-3*d'-2*r ≤ FI) (hr : r ≤ ε*F) (hs : d' ≤ ε*F) :
    (1-5*ε)*F ≤ FI := by linarith

theorem cycle (k : ℕ) :
    let b := 17*k+8
    let u := (5*k+3)*b + (3*k+2)
    let v := (2*k+1)*b + (9*k+5)
    0 < 5*k+3 ∧ 5*k+3 < b ∧ 3*k+2 < b ∧
    0 < 2*k+1 ∧ 2*k+1 < b ∧ 9*k+5 < b ∧
    1 < v ∧ v < u ∧ (5*k+3)^2+(3*k+2)^2 = v ∧ (2*k+1)^2+(9*k+5)^2 = u := by
  dsimp
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by nlinarith, by nlinarith, by ring, by ring⟩

def counts (a X : ℕ) := ((range X).filter fun r =>
  (a+r)%7 ∈ ({0,1,4} : Finset ℕ) ∧ (a+r)%11 ∈ ({0,3,6,7,10} : Finset ℕ)).card

theorem twoWindows : counts 0 77 = 15 ∧ counts 7 30 = 11 ∧ counts 44 30 = 1 := by
  decide +kernel

def window (X : ℕ) (z : ℤ) := (range X).image fun i : ℕ => z + (i : ℤ)
def periodSet (m : ℕ) := window m.factorial 0
def grouped (a : Tests) (m : ℕ) := ∀ i < m, (a i).q = i+1
def primesOnly (a : Tests) (m : ℕ) :=
  ∀ i < m, (a i).bad ≠ ∅ → Nat.Prime (a i).q

def gap (a : Tests) (m X : ℕ) (z : ℤ) :=
  avg (window X z) (miss a m) - avg (periodSet m) (miss a m)

theorem length_window (X : ℕ) (z : ℤ) : (window X z).card = X := by
  unfold window
  rw [card_image_of_injective _ (by intro i j hij; simpa using hij), card_range]

variable {a : Tests} {m : ℕ}

theorem period_miss (hg : grouped a m) (n : ℤ) :
    miss a m (n + (m.factorial:ℤ)) = miss a m n := by
  unfold miss
  refine prod_congr rfl fun i hi => ?_
  have hq := hg i (mem_range.mp hi)
  have hd : (a i).q ∣ m.factorial := Nat.dvd_factorial (a i).pos (by
    rw [hq]; exact mem_range.mp hi)
  have hr : (n + (m.factorial : ℤ)) % (a i).q = n % (a i).q := by
    obtain ⟨k,hk⟩ := hd
    rw [hk, Nat.cast_mul, mul_comm, Int.add_mul_emod_self_right]
  have hf : (a i).hit (n + (m.factorial : ℤ)) = (a i).hit n := by
    unfold Test.hit
    simp only [hr]
  rw [hf]

theorem mean_hits_le (a : Tests) (m : ℕ) (S : Finset ℤ) : avg S (hits a m) ≤ m := by
  have hm : ∀ n ∈ S, hits a m n ≤ (m : ℝ) := by
    intro n _
    rcases dichotomy a m n with ⟨_, hn, _⟩ | ⟨_, _, hn⟩
    · rw [hn]; positivity
    · exact hn
  refine (avg_mono hm).trans ?_
  have h := mul_le_mul_of_nonneg_left (avg_one_le S) (Nat.cast_nonneg (α := ℝ) m)
  rw [← avg_scale] at h
  simpa only [mul_one] using h

structure Scales where
  X : ℕ → ℕ
  Y : ℕ → ℝ
  large : Tendsto X atTop atTop
  lower : ∀ n, 2 ≤ Y n
  upper : ∀ n, Y n ≤ X n

def Scales.size (p : Scales) (n : ℕ) := ⌊p.Y n⌋₊
def Scales.t (p : Scales) (n : ℕ) := √(log (p.X n))
def Scales.logY (p : Scales) (n : ℕ) := log (p.Y n)

end
end ProgressionSieve
