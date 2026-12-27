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

/-! Earlier conditional range argument. See ProjectionInput and WaveInput below. -/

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

def Switched (B t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (r : ℝ) (d : ℕ) (p : ℕ → ℝ),
    5*t ≤ r ∧ r < 1 ∧ r < 5*t + ε ∧
    (∀ j < d, p j ≤ r^j) ∧ B ≤ 1 + 5*t * ∑ j ∈ range d, p j

def Restriction (B t w : ℝ) (d : ℕ) : Prop :=
  0 < w ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ p : ℕ → ℝ,
    (∀ j < d, p j ≤ (5*δ*w)^(j+1)) ∧
    B ≤ 1 + (t/(δ*w)) * ∑ j ∈ range d, (1+t/(δ*w))^j * p j

theorem switched {B t w : ℝ} {d : ℕ} (ht : 0 < t) (hu : 5*t < 1)
    (hr : Restriction B t w d) : Switched B t := by
  obtain ⟨hw, h⟩ := hr
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (show 0 < min 1 (min (1-5*t) ε/(5*w)) from
      lt_min zero_lt_one (div_pos (lt_min (by linarith) hε) (by positivity)))
  obtain ⟨p,hp,hb⟩ := h δ hδ (lt_min_iff.mp hδ').1
  have hsmall := lt_min_iff.mp ((lt_div_iff₀ (by positivity : 0 < 5*w)).mp
    (lt_min_iff.mp hδ').2)
  let s := 1+t/(δ*w)
  let r := 5*δ*w+5*t
  have hs : 0 < s := by unfold s; positivity
  have hprod : s*(5*δ*w) = r := by unfold s r; field_simp
  refine ⟨r,d,fun j => r^j, by unfold r; linarith [show 0 < 5*δ*w by positivity],
    by unfold r; linarith [hsmall.1], by unfold r; linarith [hsmall.2], fun _ _ => le_rfl, ?_⟩
  refine hb.trans (add_le_add le_rfl ?_)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  calc
    _ ≤ t/(δ*w) * (s^j * (5*δ*w)^(j+1)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp j (mem_range.mp hj))
        (by positivity)) (by positivity)
    _ = 5*t*r^j := by
      rw [← hprod, mul_pow, pow_succ]
      field_simp
      ring_nf

theorem booleanMoment {B t : ℝ} (ht : 0 < t) (h : 5*t < 1)
    (hs : Switched B t) : B ≤ 1 / (1 - 5*t) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - 5*t)]
  by_contra! hB
  have hp : 0 < B := pos_of_mul_pos_left (by linarith : 0 < B*(1-5*t)) (by linarith)
  obtain ⟨r,d,p,hr,hr1,he,hp',hb⟩ := hs ((B*(1-5*t)-1)/B) (by positivity)
  have he' := (lt_div_iff₀ hp).mp (show r - 5*t < (B*(1-5*t)-1)/B by linarith)
  have hsum : ∑ j ∈ range d, p j ≤ ∑ j ∈ range d, r^j :=
    sum_le_sum fun j hj => hp' j (mem_range.mp hj)
  have hu := hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity)) 1)
  have hmul := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hr1.le)
  have hg := congrArg (fun x : ℝ => 5*t*x) (geom_sum_mul r d)
  have hr0 : 0 < r := by linarith
  have hn : 0 ≤ 5*t*r^d := by positivity
  linarith

structure Spectrum where
  freq : Finset ℕ
  mass : ℕ → ℝ
  nonneg : ∀ i ∈ freq, 0 ≤ mass i
  orderLog : ℕ → ℝ

def moment (s : Spectrum) (w : ℕ → ℝ) := ∑ i ∈ s.freq, s.mass i * w i

structure Blocks (s : Spectrum) where
  bits : Finset ℕ
  used : ℕ → Finset ℕ
  inside : ∀ i ∈ s.freq, used i ⊆ bits
  width : ℝ
  pair : ℕ → ℝ
  walshPair : Finset ℕ → ℕ → ℝ
  extract : Finset ℕ → ((ℕ → ℝ) →ₗ[ℝ] ℝ)
  orthogonal : ∀ u ∈ bits.powerset, ∀ v ∈ bits.powerset,
    extract u (walshPair v) = if v = u then 1 else 0
  covariance : pair = ∑ i ∈ s.freq,
    (s.mass i / 2^(used i).card) • ∑ v ∈ (used i).powerset, walshPair v

def Blocks.walsh {s : Spectrum} (b : Blocks s) (u : Finset ℕ) := b.extract u b.pair

theorem Blocks.coeff {s : Spectrum} (b : Blocks s) (u : Finset ℕ) (hu : u ∈ b.bits.powerset) :
    b.walsh u = ∑ i ∈ s.freq, if u ⊆ b.used i then s.mass i / 2^(b.used i).card else 0 := by
  rw [Blocks.walsh, b.covariance, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, map_sum]
  have h : ∑ v ∈ (b.used i).powerset, b.extract u (b.walshPair v) =
      ∑ v ∈ (b.used i).powerset, if v = u then (1:ℝ) else 0 :=
    sum_congr rfl fun v hv => b.orthogonal u hu v
      (mem_powerset.mpr ((mem_powerset.mp hv).trans (b.inside i hi)))
  rw [h]
  by_cases hsub : u ⊆ b.used i <;> simp [hsub]

def series {s : Spectrum} (b : Blocks s) (z : ℝ) :=
  ∑ u ∈ b.bits.powerset, b.walsh u * z^u.card

theorem spectrumTransfer {s : Spectrum} (b : Blocks s) (z : ℝ) :
    series b z = moment s (fun i => ((1+z)/2)^(b.used i).card) := by
  unfold series moment
  calc
    _ = ∑ u ∈ b.bits.powerset, ∑ i ∈ s.freq,
        (if u ⊆ b.used i then s.mass i / 2^(b.used i).card else 0) * z^u.card := by
          exact sum_congr rfl fun u hu => by rw [b.coeff u hu, sum_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hf : {u ∈ b.bits.powerset | u ⊆ b.used i} = (b.used i).powerset := by
        ext u
        simp only [mem_filter, mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (b.inside i hi), h⟩⟩
      simp_rw [ite_mul, zero_mul]
      rw [← sum_filter, hf, ← mul_sum]
      have binom := prod_one_add (f := fun _ : ℕ => z) (b.used i)
      simp only [prod_const] at binom
      rw [← binom, div_pow]
      ring

def Encoded (s : Spectrum) (y β : ℝ) : Prop :=
  ∃ b : ℕ → Blocks s,
    (∀ n, Restriction (series (b n) (1+2*β/(b n).width)) (2*β) (b n).width (b n).bits.card) ∧
    ∀ i ∈ s.freq, Tendsto (fun n => (1+β/(b n).width)^((b n).used i).card)
      atTop (𝓝 (exp (β*s.orderLog i/y)))

def cost (β : ℝ) := 1 / (1 - 10*β)
def loss (y q β : ℝ) := exp (-(β*q/y))

theorem arithmeticMoment {s : Spectrum} {y β : ℝ} (hb : 0 < β) (hu : 10*β < 1)
    (h : Encoded s y β) :
    moment s (fun i => exp (β*s.orderLog i/y)) ≤ cost β := by
  obtain ⟨b, hs, ht⟩ := h
  unfold moment
  refine le_of_tendsto (tendsto_finsetSum s.freq fun i hi =>
    (tendsto_const_nhds (x := s.mass i)).mul (ht i hi)) (Eventually.of_forall fun n => ?_)
  have hB := booleanMoment (by positivity) (by linarith) (switched (by positivity) (by linarith) (hs n))
  rw [spectrumTransfer, show (1 + (1 + 2*β/(b n).width))/2 = 1 + β/(b n).width by ring,
      show 5*(2*β) = 10*β by ring] at hB
  exact hB

def tail (s : Spectrum) (q : ℝ) := ∑ i ∈ s.freq with q < s.orderLog i, s.mass i

theorem tailBound {s : Spectrum} {y β : ℝ} (hy : 0 < y) (hb : 0 < β)
    (hu : 10*β < 1) (h : Encoded s y β) (q : ℝ) :
    tail s q ≤ cost β * loss y q β := by
  unfold loss
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (arithmeticMoment hb hu h)
  unfold tail moment
  rw [sum_filter, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hm := s.nonneg i hi
  split
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by assumption : q < s.orderLog i).le
        hb.le) hy.le)) hm
  · rw [zero_mul]
    positivity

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

def total (u : ℕ → ℤ → ℝ) (m : ℕ) (n : ℤ) := ∑ i ∈ range m, u i n
def major (u : ℕ → ℤ → ℝ) (m : ℕ) (n : ℤ) := (1 - total u m n)^2
def err (a : Tests) (u : ℕ → ℤ → ℝ) (i : ℕ) (n : ℤ) := (u i n - first a i n)^2

theorem sandwich (a : Tests) (m : ℕ) (u : ℕ → ℤ → ℝ)
    (hz : ∀ i < m, ∀ n, (a i).hit n = 0 → u i n = 0) (n : ℤ) :
    miss a m n ≤ major u m n ∧
    major u m n ≤ miss a m n + m * ∑ i ∈ range m, err a u i n := by
  have he := sumCS m fun i => u i n - first a i n
  rw [sum_sub_distrib, firstIdentity] at he
  unfold major total err
  rcases dichotomy a m n with ⟨hf, _, hn⟩ | ⟨hf, _⟩
  · have hu : ∑ i ∈ range m, u i n = 0 :=
      sum_eq_zero fun i hi => hz i (mem_range.mp hi) n (hn i (mem_range.mp hi))
    rw [hf, hu] at he ⊢
    constructor <;> linarith
  · rw [hf] at he ⊢
    exact ⟨sq_nonneg _, by linarith⟩

structure UpperData (a : Tests) (m : ℕ) (S I : Finset ℤ) (y q β d : ℝ) where
  u : ℕ → ℤ → ℝ
  support : ∀ i < m, ∀ n, (a i).hit n = 0 → u i n = 0
  slices : ∀ i < m, ∃ s : Spectrum, Encoded s y β ∧
    avg S (err a u i) ≤ avg S (a i).hit * tail s q
  spacing : avg I (major u m) ≤ (1+d) * avg S (major u m)

variable {a : Tests} {m : ℕ} {S I : Finset ℤ} {y q β d : ℝ}

theorem upperBound (hy : 0 < y) (hb : 0 < β) (hu : 10*β < 1)
    (hd : 0 ≤ d) (w : UpperData a m S I y q β d) :
    avg I (miss a m) ≤ (1+d) *
      (avg S (miss a m) + m * (avg S (hits a m) * (cost β * loss y q β))) := by
  have h := sandwich a m w.u w.support
  have hi : avg I (miss a m) ≤ avg I (major w.u m) := avg_mono fun n _ => (h n).1
  refine hi.trans (w.spacing.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
  refine le_trans (avg_mono (s := S) fun n _ => (h n).2) ?_
  rw [avg_add, avg_scale, avg_sum]
  unfold hits
  rw [avg_sum S m (fun i => (a i).hit), sum_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity))
  obtain ⟨s, hs, he⟩ := w.slices i (mem_range.mp hi)
  refine he.trans (mul_le_mul_of_nonneg_left (tailBound hy hb hu hs q) ?_)
  refine div_nonneg (sum_nonneg fun n _ => ?_) (by positivity)
  rcases hit_cases (a i) n with hv | hv <;> simp [hv]

def cover (a : Tests) (m : ℕ) (n : ℤ) := 1 - miss a m n

theorem minor (a : Tests) (m : ℕ) (P : ℤ → ℝ) (n : ℤ) :
    2*P n - P n ^ 2 ≤ miss a m n + 2*(cover a m n * (cover a m n * |P n|)) := by
  unfold cover
  rcases dichotomy a m n with ⟨hf, _⟩ | ⟨hf, _⟩
  · rw [hf]
    linarith [sq_nonneg (P n - 1)]
  · rw [hf]
    linarith [le_abs_self (P n), sq_nonneg (P n)]

theorem energy (a : Tests) (m : ℕ) (P : ℤ → ℝ) (n : ℤ) :
    hits a m n * P n ^ 2 ≤ m * (P n - miss a m n)^2 := by
  rcases dichotomy a m n with ⟨hf, hn, _⟩ | ⟨hf, _, hn⟩
  · rw [hn, zero_mul]
    positivity
  · rw [hf, sub_zero]
    exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)

structure LowerData (a : Tests) (m : ℕ) (S I : Finset ℤ) (y q β d : ℝ) where
  P : ℤ → ℝ
  spectral : ∃ s : Spectrum, Encoded s y β ∧
    avg S (fun n => (P n - miss a m n)^2) ≤ tail s q
  mass : avg I (hits a m) ≤ (1+d) * avg S (hits a m)
  restricted : avg I (fun n => hits a m n * P n ^ 2) ≤
    (1+d) * avg S (fun n => hits a m n * P n ^ 2)
  linear : avg S (miss a m) - d ≤ avg I P
  square : avg I (fun n => P n ^ 2) ≤ avg S (miss a m) + d

theorem lowerBound (hy : 0 < y) (hb : 0 < β) (hu : 10*β < 1)
    (hd : 0 ≤ d) (w : LowerData a m S I y q β d) :
    avg S (miss a m) - 3*d - 2*√(min 1 ((1+d)*avg S (hits a m)) *
      ((1+d)*(m*(cost β * loss y q β)))) ≤ avg I (miss a m) := by
  let B := cover a m
  let G := fun n => B n * |w.P n|
  have hB : avg I (fun n => B n ^ 2) ≤ min 1 ((1+d)*avg S (hits a m)) := by
    apply le_min
    · refine le_trans (avg_mono ?_) (avg_one_le I)
      intro n _
      rcases dichotomy a m n with ⟨hf, _⟩ | ⟨hf, _⟩ <;> simp [B, cover, hf]
    · refine le_trans (avg_mono ?_) w.mass
      intro n _
      rcases dichotomy a m n with ⟨hf, hn, _⟩ | ⟨hf, hn, _⟩ <;> simp [B, cover, hf, hn]
  obtain ⟨s, hs, he⟩ := w.spectral
  have hG : avg I (fun n => G n ^ 2) ≤ (1+d)*(m*(cost β * loss y q β)) := by
    have hg : avg I (fun n => G n ^ 2) ≤ avg I (fun n => hits a m n * w.P n ^ 2) := by
      refine avg_mono fun n _ => ?_
      rcases dichotomy a m n with ⟨hf, hn, _⟩ | ⟨hf, hn, _⟩
      · simp [G, B, cover, hf, hn]
      · simp only [G, B, cover, hf, sub_zero, one_mul, sq_abs]
        exact le_mul_of_one_le_left (sq_nonneg _) hn
    refine hg.trans (w.restricted.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    refine le_trans (avg_mono (s := S) fun n _ => energy a m w.P n) ?_
    rw [avg_scale]
    exact mul_le_mul_of_nonneg_left (he.trans (tailBound hy hb hu hs q)) (by positivity)
  have hB0 : 0 ≤ avg I (fun n => B n ^ 2) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hG0 : 0 ≤ avg I (fun n => G n ^ 2) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hcs := Real.le_sqrt_of_sq_le ((avgCS I B G).trans
    (mul_le_mul hB hG hG0 (hB0.trans hB)))
  have hminor := avg_mono (s := I) fun n _ => minor a m w.P n
  rw [avg_add, avg_scale] at hminor
  have lhs : avg I (fun n => 2*w.P n - w.P n ^ 2) =
      2*avg I w.P - avg I (fun n => w.P n ^ 2) := by
    unfold avg
    rw [sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc]
  rw [lhs] at hminor
  dsimp [G, B] at hcs
  linarith [w.linear, w.square]

theorem parameters {b : ℝ} (hb : 0 < b) (h : 20*b < 1) :
    ∃ u β : ℝ, 0 < u ∧ 2*u < 1 ∧ 0 < β ∧ 10*β < 1 ∧ b < u*β := by
  let u := (10*b + 1/2)/2
  have hu : 0 < u := by unfold u; positivity
  have hl : b/u < 1/10 := (div_lt_iff₀ hu).mpr (by unfold u; linarith)
  obtain ⟨β, hβ, hβ'⟩ := exists_between hl
  exact ⟨u, β, hu, by unfold u; linarith, lt_trans (by positivity) hβ, by linarith,
    by rw [mul_comm]; exact (div_lt_iff₀ hu).mp hβ⟩

theorem exponents {t c A u : ℝ} (hy : 0 < y)
    (hA : 0 < A) (h : y ≤ c*t) (hb : c^2*max (A+2) (2*A+1) < u*β) :
    exp y * exp y * loss y (u*t^2) β ≤ exp (-A*y) ∧
    exp y * loss y (u*t^2) β ≤ exp (-A*y)^2 := by
  have step : ∀ r : ℝ, 0 ≤ r → r ≤ max (A+2) (2*A+1) → r*y ≤ β*(u*t^2)/y := by
    intro r hr hr'
    rw [le_div_iff₀ hy]
    calc
      _ = r*y^2 := by ring
      _ ≤ r*(c*t)^2 := by gcongr
      _ = c^2*r*t^2 := by ring
      _ ≤ u*β*t^2 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hr' (sq_nonneg c)).trans hb.le) (sq_nonneg t)
      _ = _ := by ring
  unfold loss
  rw [show exp (-A*y)^2 = exp (-A*y + -A*y) by rw [Real.exp_add, sq]]
  simp only [← Real.exp_add]
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [step (A+2) (by linarith) (le_max_left _ _)])
  · exact Real.exp_le_exp.mpr (by linarith [step (2*A+1) (by linarith) (le_max_right _ _)])

def spacingCost (C t y u : ℝ) :=
  C * (log 2 + y + u*t^2) * exp (2*y + (2*u - 1)*t^2)

theorem spacingSmall {t c A u C : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hu : 0 < u) (hu' : 2*u < 1) (hC : 0 ≤ C) (ht : 1 ≤ t) (h : y ≤ c*t)
    (h₁ : (A+2)*c ≤ ((1-2*u)/2)*t)
    (h₂ : 2*C*(log 2 + c + u) ≤ ((1-2*u)/2)^2*t^2) :
    spacingCost C t y u ≤ exp (-A*y) := by
  let r := (1-2*u)/2
  have hr : 0 < r := by unfold r; linarith
  have ht' : 0 ≤ t := by linarith
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hl' := mul_le_mul_of_nonneg_left (show 1 ≤ t^2 by nlinarith) hl.le
  have hc' := mul_le_mul_of_nonneg_left (show t ≤ t^2 by nlinarith) hc.le
  have hcost : C * (log 2 + y + u*t^2) ≤ exp (r*t^2) := by
    calc
      _ ≤ C * ((log 2 + c + u)*t^2) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      _ ≤ (r*t^2)^2/2 := by
        change 2*C*(log 2+c+u) ≤ r^2*t^2 at h₂
        linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg t)]
      _ ≤ _ := by linarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ r*t^2),
                             show 0 ≤ r*t^2 by positivity]
  unfold spacingCost
  refine (mul_le_mul_of_nonneg_right hcost (exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold r
  linarith [mul_le_mul_of_nonneg_right h₁ ht', mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ A+2)]

def constant (β : ℝ) := 4 + 2*cost β + 2*√(2*cost β)

theorem uniformError {A t c u : ℝ} (hy : 0 < y)
    (hA : 0 < A) (h : y ≤ c*t) (hb : 0 < β) (hu : 10*β < 1)
    (hcut : c^2*max (A+2) (2*A+1) < u*β) (hd : 0 ≤ d) (hd' : d ≤ exp (-A*y))
    (hm : (m:ℝ) ≤ exp y) (hμ : avg S (hits a m) ≤ exp y)
    (v : UpperData a m S I y (u*t^2) β d) (w : LowerData a m S I y (u*t^2) β d) :
    |avg I (miss a m) - avg S (miss a m)| ≤ constant β * exp (-A*y) := by
  obtain ⟨e₁,e₂⟩ := exponents hy hA h hcut
  have hK : 0 < cost β := by unfold cost; exact one_div_pos.mpr (by linarith)
  have hR : 0 < loss y (u*t^2) β := exp_pos _
  have hF : avg S (miss a m) ≤ 1 := by
    refine le_trans (avg_mono ?_) (avg_one_le S)
    intro n _
    rcases dichotomy a m n with ⟨hf, _⟩ | ⟨hf, _⟩ <;> simp [hf]
  have hμ0 : 0 ≤ avg S (hits a m) := by
    refine div_nonneg (sum_nonneg fun n _ => ?_) (by positivity)
    rcases dichotomy a m n with ⟨_,hn,_⟩ | ⟨_,hn,_⟩ <;> linarith
  have hd1 : d ≤ 1 := hd'.trans (Real.exp_le_one_iff.mpr (by nlinarith))
  have hupp : m * (avg S (hits a m) * (cost β * loss y (u*t^2) β)) ≤ cost β * exp (-A*y) := by
    calc
      _ ≤ exp y * (exp y * (cost β * loss y (u*t^2) β)) := by gcongr
      _ = cost β * (exp y * exp y * loss y (u*t^2) β) := by ring
      _ ≤ _ := by gcongr
  have hlo : √(min 1 ((1+d)*avg S (hits a m)) * ((1+d)*(m*(cost β * loss y (u*t^2) β)))) ≤
      √(2*cost β)*exp (-A*y) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 1 * (2 * (exp y * (cost β * loss y (u*t^2) β))) := by
        gcongr
        · exact min_le_left _ _
        · linarith
      _ = 2 * cost β * (exp y * loss y (u*t^2) β) := by ring
      _ ≤ _ := by gcongr
  have h1 := upperBound hy hb hu hd v
  have h2 := lowerBound hy hb hu hd w
  have he := exp_pos (-A*y)
  have hroot := Real.sqrt_nonneg (2*cost β)
  unfold constant
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg hK.le he.le]
  · have hp := mul_le_mul_of_nonneg_left hupp (by linarith : 0 ≤ 1+d)
    linarith [mul_le_mul_of_nonneg_left hF hd, mul_le_mul_of_nonneg_right hd1
      (mul_nonneg hK.le he.le), mul_nonneg hroot he.le]

def Represented (t y u β C e : ℝ) : Prop :=
  ∃ (a : Tests) (m : ℕ) (S I : Finset ℤ),
    e = |avg I (miss a m) - avg S (miss a m)| ∧
    (m : ℝ) ≤ exp y ∧ avg S (hits a m) ≤ exp y ∧
    Nonempty (UpperData a m S I y (u*t^2) β (spacingCost C t y u)) ∧
    Nonempty (LowerData a m S I y (u*t^2) β (spacingCost C t y u))

structure Family where
  t : ℕ → ℝ
  y : ℕ → ℝ
  grows : Tendsto t atTop atTop
  positive : ∀ n, 0 < y n
  error : ℕ → ℝ → Prop
  analytic : ∀ u β : ℝ, 0 < u → 2*u < 1 → 0 < β → 10*β < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ e, error n e → Represented (t n) (y n) u β C e

def Power (f : Family) (A : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ e, f.error n e → e ≤ K * exp (-A*f.y n)

theorem uniform (f : Family) {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (h : 20*(c^2*max (A+2) (2*A+1)) < 1) (hr : ∀ᶠ n in atTop, f.y n ≤ c*f.t n) :
    Power f A := by
  obtain ⟨u,b,hu,hu',hb,hb',hcut⟩ := parameters (by positivity) h
  obtain ⟨C,hC,hdata⟩ := f.analytic u b hu hu' hb hb'
  have hk : 0 < cost b := one_div_pos.mpr (by linarith)
  refine ⟨constant b, by unfold constant; positivity, ?_⟩
  let r := (1-2*u)/2
  have hr' : 0 < r := by unfold r; linarith
  filter_upwards [hr, hdata, f.grows.eventually (eventually_ge_atTop 1),
    f.grows.eventually (eventually_ge_atTop ((A+2)*c/r)),
    f.grows.eventually (eventually_ge_atTop (2*C*(log 2+c+u)/r^2))]
    with n hn hd ht ht₁ ht₂
  intro e he
  obtain ⟨a,m,S,I,rfl,hm,hμ,⟨v⟩,⟨w⟩⟩ := hd e he
  have hy := f.positive n
  have ht' : 0 ≤ f.t n := by linarith
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine uniformError hy hA hn hb hb' hcut
    (by unfold spacingCost; positivity) ?_ hm hμ v w
  apply spacingSmall hc hA hu hu' hC ht hn
  · rw [mul_comm r]
    exact (div_le_iff₀ hr').mp ht₁
  · rw [mul_comm (r^2)]
    exact (div_le_iff₀ (by positivity : 0 < r^2)).mp
      (ht₂.trans (by nlinarith : f.t n ≤ f.t n ^ 2))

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

theorem productBound (k : ℕ) (v : ℕ → ℝ) (h : ∀ i < k, 1/π ≤ v i) :
    (1/π)^k ≤ ∏ i ∈ range k, v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_succ]
    have hp : 0 < π := Real.pi_pos
    have hk := ih fun i hi => h i (by omega)
    exact mul_le_mul hk (h k (by omega)) (by positivity) (le_trans (by positivity) hk)

theorem weightedMax (s : Finset ℤ) (hs : s.Nonempty) (G w : ℤ → ℝ) (r : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : ∑ i ∈ s, w i = (s.card : ℝ))
    (hr : (s.card:ℝ)*r ≤ ∑ i ∈ s, w i * G i) :
    ∃ i ∈ s, r ≤ G i := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image s G hs
  refine ⟨j,hj,le_of_mul_le_mul_left ?_ (show 0 < (s.card:ℝ) by exact_mod_cast card_pos.mpr hs)⟩
  refine hr.trans ?_
  calc
    _ ≤ ∑ i ∈ s, w i * G j :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hw i hi)
    _ = _ := by rw [← sum_mul, hn]

structure Wave (k : ℕ) where
  s : Finset ℤ
  live : s.Nonempty
  G : ℤ → ℝ
  phase : ℤ → ℝ
  bounded : ∀ i ∈ s, |phase i| ≤ 1
  centered : ∑ i ∈ s, G i = 0
  balanced : ∑ i ∈ s, phase i = 0
  localFactor : ℕ → ℝ
  localLower : ∀ i < k, 1/π ≤ localFactor i
  kernel : ℝ
  kernelLower : 2/π ≤ kernel
  correlation : ∑ i ∈ s, phase i * G i =
    (s.card:ℝ)*((∏ i ∈ range k, localFactor i)*kernel)

theorem bothSigns {k : ℕ} (w : Wave k) :
    (∃ a ∈ w.s, 2/π^(k+1) ≤ w.G a) ∧ (∃ a ∈ w.s, 2/π^(k+1) ≤ -w.G a) := by
  have hp := Real.pi_pos
  have hb : (w.s.card:ℝ)*(2/π^(k+1)) ≤ ∑ i ∈ w.s, w.phase i * w.G i := by
    rw [w.correlation, show 2/π^(k+1) = (1/π)^k*(2/π) by rw [pow_succ, div_pow, one_pow]; ring]
    have h := productBound k w.localFactor w.localLower
    exact mul_le_mul_of_nonneg_left (mul_le_mul h w.kernelLower (by positivity)
      (le_trans (by positivity) h)) (by positivity)
  constructor
  · apply weightedMax w.s w.live w.G (fun i => 1+w.phase i)
    · intro i hi
      linarith [(abs_le.mp (w.bounded i hi)).1]
    · simp [sum_add_distrib, w.balanced]
    · simpa only [add_mul, one_mul, sum_add_distrib, w.centered, zero_add] using hb
  · apply weightedMax w.s w.live (fun i => -w.G i) (fun i => 1-w.phase i)
    · intro i hi
      linarith [(abs_le.mp (w.bounded i hi)).2]
    · simp [sum_sub_distrib, w.balanced]
    · simp only [sub_mul, one_mul, mul_neg, sum_sub_distrib, sum_neg_distrib, w.centered]
      linarith

def PrimeWitness (f : Family) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ J : ℝ, ∀ᶠ n in atTop, c*f.t n ≤ f.y n →
    ∃ (k : ℕ) (w : Wave k), ((k:ℝ)+1)*log π ≤ (log π/c^2)*f.y n + J ∧
      ∀ i ∈ w.s, f.error n |w.G i|

theorem obstruction (f : Family) (hw : PrimeWitness f) (c : ℝ) (hc : 0 < c) :
    ∃ J : ℝ, ∀ᶠ n in atTop, c*f.t n ≤ f.y n →
      ∃ e, f.error n e ∧ exp (-((log π/c^2)*f.y n + J)) ≤ e := by
  obtain ⟨J, hj⟩ := hw c hc
  refine ⟨J, ?_⟩
  filter_upwards [hj] with n hn
  intro hr
  obtain ⟨k,w,hk,he⟩ := hn hr
  obtain ⟨i,hi,hi'⟩ := (bothSigns w).1
  refine ⟨_, he i hi, le_trans ?_ (hi'.trans (le_abs_self _))⟩
  calc
    _ ≤ exp (-(((k+1:ℕ):ℝ)*log π)) := by
      rw [Real.exp_le_exp]; push_cast; linarith
    _ = 1/π^(k+1) := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log Real.pi_pos, one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (pow_nonneg Real.pi_pos.le _)

def Subcritical (f : Family) := ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, f.y n ≤ c*f.t n

theorem sharpRange (f : Family) (hw : PrimeWitness f) :
    (∀ A : ℝ, 0 < A → Power f A) ↔ Subcritical f := by
  constructor
  · intro hall c hc
    obtain ⟨J, hj⟩ := obstruction f hw c hc
    let a := log π/c^2
    let A := |a| + 1
    have ha : a ≤ |a| := le_abs_self _
    obtain ⟨K,hK,hk⟩ := hall A (by unfold A; positivity)
    filter_upwards [hj, hk, f.grows.eventually (eventually_gt_atTop ((J + log K)/c))]
      with n hn hn' ht
    by_contra! hr
    obtain ⟨e,he,hl⟩ := hn hr.le
    have he' := hl.trans (hn' e he)
    rw [← Real.exp_log hK, ← Real.exp_add, Real.exp_le_exp] at he'
    have hy := f.positive n
    have ht' := (div_lt_iff₀ hc).mp ht
    change -(a*f.y n + J) ≤ log K + -( |a| + 1)*f.y n at he'
    linarith [mul_le_mul_of_nonneg_right ha hy.le]
  · intro hs A hA
    let b := max (A+2) (2*A+1)
    have hb : 0 < b := by unfold b; positivity
    let c := √(1/(40*b))
    have hc : 0 < c := by unfold c; positivity
    apply uniform f hA hc _ (hs c hc)
    change 20*(c^2*b) < 1
    unfold c
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    linarith

theorem aboveRange (f : Family) (hw : PrimeWitness f)
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, c*f.t n ≤ f.y n)
    (A : ℝ) (hA : 0 < A) (K : ℝ) :
    ∀ᶠ n in atTop, ∃ e, f.error n e ∧ K ≤ exp (A*f.y n) * e := by
  let c := 1 + |log π|/A
  have hc : 0 < c := by unfold c; positivity
  have hc1 : 1 ≤ c := by unfold c; exact le_add_of_nonneg_right (by positivity)
  have hπ : |log π| = (c-1)*A := by unfold c; field_simp; ring
  obtain ⟨J,hj⟩ := obstruction f hw c hc
  filter_upwards [hj, h c hc,
    f.grows.eventually (eventually_ge_atTop ((K+J)/A))] with n hn hr ht
  obtain ⟨e,he,he'⟩ := hn hr
  refine ⟨e, he, le_trans ?_ (mul_le_mul_of_nonneg_left he' (exp_pos _).le)⟩
  rw [← Real.exp_add]
  have hy : f.t n ≤ f.y n/c := (le_div_iff₀ hc).mpr (by linarith)
  have hcoeff : log π/c^2 ≤ A-A/c := by
    apply (div_le_iff₀ (by positivity : 0 < c^2)).mpr
    rw [show (A-A/c)*c^2 = (c-1)*A*c by field_simp]
    exact (le_abs_self _).trans (by rw [← hπ]; exact le_mul_of_one_le_right (abs_nonneg _) hc1)
  have hlast := mul_le_mul_of_nonneg_right hcoeff (f.positive n).le
  have hK := mul_le_mul_of_nonneg_right (ht.trans hy) hA.le
  rw [div_mul_cancel₀ _ hA.ne'] at hK
  rw [show f.y n/c*A = A/c*f.y n by ring] at hK
  exact le_trans (by linarith : K ≤ A*f.y n + -((log π/c^2)*f.y n+J)+1) (Real.add_one_le_exp _)

theorem fixedCount {k : ℕ} (w : Wave k) :
    0 < 2/π^(k+1) ∧ ∃ i ∈ w.s, 2/π^(k+1) ≤ |w.G i| := by
  have hp := Real.pi_pos
  obtain ⟨i, hi, h⟩ := (bothSigns w).1
  exact ⟨by positivity, i, hi, h.trans (le_abs_self _)⟩

theorem rateExponents {ρ c u : ℝ} (h : y ≤ c^2 * ρ) :
    exp y * exp y * exp (-(u*β)*ρ) ≤ exp (-(u*β-2*c^2)*ρ) ∧
    √(exp y * exp (-(u*β)*ρ)) ≤ exp (-((u*β-c^2)/2)*ρ) := by
  constructor
  · rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · apply Real.sqrt_le_iff.mpr
    refine ⟨(exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith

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

def ProjectionInput (p : Scales) : Prop :=
  ∀ u b : ℝ, 0 < u → 2*u < 1 → 0 < b → 10*b < 1 →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ a, grouped a (p.size n) → ∀ z : ℤ,
    let I := window (p.X n) z
    let S := periodSet (p.size n)
    let q := u*(p.t n)^2
    let d := spacingCost C (p.t n) (p.logY n) u
    Nonempty (UpperData a (p.size n) S I (p.logY n) q b d) ∧
    Nonempty (LowerData a (p.size n) S I (p.logY n) q b d)

def WaveInput (p : Scales) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ J : ℝ, ∀ᶠ n in atTop, c*p.t n ≤ p.logY n →
    ∃ (k : ℕ) (w : Wave k) (a : Tests),
      grouped a (p.size n) ∧ primesOnly a (p.size n) ∧
      ((k:ℝ)+1)*log π ≤ (log π/c^2)*p.logY n + J ∧
      ∀ i ∈ w.s, w.G i = gap a (p.size n) (p.X n) i

def errors (p : Scales) (prime : Bool) (n : ℕ) (e : ℝ) : Prop :=
  ∃ (a : Tests) (z : ℤ), grouped a (p.size n) ∧
    (prime = true → primesOnly a (p.size n)) ∧ e = |gap a (p.size n) (p.X n) z|

def concrete (p : Scales) (h : ProjectionInput p) (prime : Bool) : Family where
  t := p.t
  y := p.logY
  grows := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp p.large))
  positive := fun n => Real.log_pos (by linarith [p.lower n])
  error := errors p prime
  analytic := by
    intro u b hu hu' hb hb'
    obtain ⟨C,hC,hdata⟩ := h u b hu hu' hb hb'
    refine ⟨C,hC,?_⟩
    filter_upwards [hdata] with n hn
    rintro _ ⟨a,z,hg,_,rfl⟩
    have hm : (p.size n : ℝ) ≤ exp (p.logY n) := by
      have hy : 0 < p.Y n := by linarith [p.lower n]
      rw [Scales.logY, Real.exp_log hy]
      exact Nat.floor_le hy.le
    exact ⟨a,p.size n,periodSet (p.size n),window (p.X n) z,rfl,hm,
      (mean_hits_le _ _ _).trans hm, hn a hg z⟩

theorem intervalRange (p : Scales) (h : ProjectionInput p) (hw : WaveInput p)
    (prime : Bool) :
    (∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      ∀ (a : Tests), grouped a (p.size n) → (prime = true → primesOnly a (p.size n)) →
      ∀ z : ℤ, |gap a (p.size n) (p.X n) z| ≤ K * exp (-A*log (p.Y n))) ↔
    (∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, log (p.Y n) ≤ c * √(log (p.X n))) := by
  have w : PrimeWitness (concrete p h prime) := by
    intro c hc
    obtain ⟨J,hJ⟩ := hw c hc
    refine ⟨J, ?_⟩
    filter_upwards [hJ] with n hn
    intro hr
    obtain ⟨k,v,a,hg,hp,hk,hv⟩ := hn hr
    exact ⟨k,v,hk,fun i hi => ⟨a,i,hg,fun _ => hp,congrArg (fun x : ℝ => |x|) (hv i hi)⟩⟩
  refine Iff.trans ?_ (sharpRange (concrete p h prime) w)
  constructor
  · intro hall A hA
    obtain ⟨K,hK,hk⟩ := hall A hA
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with n hn
    rintro _ ⟨a,z,hg,hp,rfl⟩
    exact hn a hg hp z
  · intro hall A hA
    obtain ⟨K,hK,hk⟩ := hall A hA
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with n hn
    exact fun a hg hp z => hn _ ⟨a,z,hg,hp,rfl⟩

end
end ProgressionSieve
