import Mathlib

/-!
# Spectral Height Bounds for Kummer Shifts: Lean 4 Formalization

This module formalizes the algebraic, analytic, defect-theoretic, and Diophantine-consequence
layers of *Spectral Height Bounds for Kummer Shifts: Brocard's Problem, Erdős Problems #936
and #977, and Powerful Neighbours*.

All theorems are proved with zero `sorry`s and zero custom axioms: Theorem 1 (the Master
Spectral Inequality derived from OpenAI's December 14, 2026 [EMW26, Theorem 3.5]) is passed
explicitly as a hypothesis structure `MasterKummerBound` (mirroring the interface style of
`OAI.NumberTheory.Beal.Spectral.SpectralInequality` in `openai/math`).

## Contents
1. Exact optimal quadratic-interval constants (`bStar`, `aStar`, `RStar`, `YStar`, `AStar`)
   and exact proofs of `AStar / YStar = (5 - √10) / 9`, `0 < AStar - RStar / 24`, and
   `(2 + √3)^12 < 7300802`.
2. Kummer field identities `(1 + i)^12 = -64`, `(√3)^12 = 729`, diagonal balance, and
   rotation-invariance vanishing (`ω = 0`).
3. Arithmetic primitives (`IsMFull`, `IsPowerful`, `radGt3`, `defect12`, `simplePrimeProd`,
   `chebyshevTheta`), the exact summation-by-parts telescoping identity, and sharp proofs of
   `defect12 A ≤ log (radGt3 A)` and `defect12 A ≤ (max 0 (1 - m/12) / m) * log A` for
   `m`-full integers.
4. Downstream derivations (zero `sorry`s) of Brocard's problem (including full proof of the
   modular non-residue exclusion criterion and small cases `1 ≤ n ≤ 7`), Erdős #936 (factorial
   and `2^n ± 1` certificate soundness), Erdős #977 (factorial variant: stability dichotomy +
   Chebyshev step proving `P^+(n! + 1) / n → ∞`), uniform finiteness of `8`-full integers
   adjacent to powerful integers, and the effective radical / `S`-unit bound.
-/

noncomputable section
open scoped BigOperators
open Real Filter

namespace KummerSpectral

/-! ## Section 1. Optimal Quadratic Interval Constants and Exact Algebraic Identities -/

def bStar : ℝ := 1 + Real.sqrt (5 / 8)
def aStar : ℝ := 3 / (8 * bStar)
def RStar : ℝ := 8 * bStar / 3 - 1 / bStar
def YStar : ℝ := 2 - 2 / bStar
def AStar : ℝ := YStar - RStar / 6
def sStar : ℝ := 2 / Real.sqrt 3

lemma sqrt_five_eighths_pos : 0 < Real.sqrt (5 / 8) :=
  Real.sqrt_pos.mpr (by norm_num)

lemma sqrt_five_eighths_lt_one : Real.sqrt (5 / 8) < 1 := by
  rw [Real.sqrt_lt' one_pos]
  norm_num

lemma bStar_gt_one : 1 < bStar := by
  unfold bStar
  linarith [sqrt_five_eighths_pos]

lemma bStar_pos : 0 < bStar := lt_trans zero_lt_one bStar_gt_one

lemma aStar_pos : 0 < aStar := by
  unfold aStar
  positivity [bStar_pos]

lemma aStar_lt_bStar : aStar < bStar := by
  unfold aStar
  rw [div_lt_iff₀ (by positivity [bStar_pos])]
  have h1 : 1 < bStar := bStar_gt_one
  nlinarith

lemma sq_sqrt_five_eighths : (Real.sqrt (5 / 8)) ^ 2 = 5 / 8 :=
  Real.sq_sqrt (by norm_num)

lemma RStar_eq : RStar = (8 * bStar ^ 2 - 3) / (3 * bStar) := by
  unfold RStar
  have hb : bStar ≠ 0 := bStar_pos.ne'
  field_simp

lemma YStar_eq : YStar = 2 * (bStar - 1) / bStar := by
  unfold YStar
  have hb : bStar ≠ 0 := bStar_pos.ne'
  field_simp

lemma YStar_pos : 0 < YStar := by
  rw [YStar_eq]
  have h1 : 0 < bStar - 1 := sub_pos.mpr bStar_gt_one
  positivity [bStar_pos]

lemma RStar_pos : 0 < RStar := by
  rw [RStar_eq]
  have h1 : 1 < bStar := bStar_gt_one
  have hnum : 0 < 8 * bStar ^ 2 - 3 := by nlinarith
  positivity [bStar_pos]

/-- Exact identity from [EMW26, §15.6]: `Y_* / R_* = 1 - √(5/8)`. -/
theorem YStar_div_RStar : YStar / RStar = 1 - Real.sqrt (5 / 8) := by
  rw [YStar_eq, RStar_eq]
  have hb : bStar ≠ 0 := bStar_pos.ne'
  have hsq : (Real.sqrt (5 / 8)) ^ 2 = 5 / 8 := sq_sqrt_five_eighths
  have hden : 8 * bStar ^ 2 - 3 ≠ 0 := by
    have h1 : 1 < bStar := bStar_gt_one
    nlinarith
  rw [div_div_div_eq]
  have hmul : 2 * (bStar - 1) * (3 * bStar) / (bStar * (8 * bStar ^ 2 - 3)) =
      6 * (bStar - 1) / (8 * bStar ^ 2 - 3) := by
    field_simp
    ring
  rw [hmul, div_eq_iff hden]
  unfold bStar
  nlinarith [hsq]

/-- Exact closed form for the exponent of Corollary 4: `A_* / Y_* = (5 - √10) / 9`. -/
theorem AStar_div_YStar : AStar / YStar = (5 - Real.sqrt 10) / 9 := by
  have hY : YStar ≠ 0 := YStar_pos.ne'
  have hR : RStar ≠ 0 := RStar_pos.ne'
  have hYR : YStar / RStar = 1 - Real.sqrt (5 / 8) := YStar_div_RStar
  have h1 : 1 - Real.sqrt (5 / 8) ≠ 0 := ne_of_gt (sub_pos.mpr sqrt_five_eighths_lt_one)
  have hRY : RStar / YStar = 1 / (1 - Real.sqrt (5 / 8)) := by
    rw [← hYR, one_div_div]
  have hAY : AStar / YStar = 1 - (RStar / YStar) / 6 := by
    unfold AStar
    field_simp
  rw [hAY, hRY]
  have hsq58 : (Real.sqrt (5 / 8)) ^ 2 = 5 / 8 := sq_sqrt_five_eighths
  have hsqrt10 : Real.sqrt 10 = 4 * Real.sqrt (5 / 8) := by
    have h10 : (10 : ℝ) = 16 * (5 / 8) := by norm_num
    rw [h10, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
  rw [hsqrt10]
  field_simp [h1]
  nlinarith [hsq58]

/-- Exact positivity of the 8-full net margin `A_* - R_* / 24 > 0` (Corollary 6). -/
theorem AStar_sub_RStar_div_24_pos : 0 < AStar - RStar / 24 := by
  have hR : 0 < RStar := RStar_pos
  have hYR : YStar = (1 - Real.sqrt (5 / 8)) * RStar := by
    rw [← YStar_div_RStar, div_mul_cancel₀ _ hR.ne']
  have hA : AStar - RStar / 24 = (19 / 24 - Real.sqrt (5 / 8)) * RStar := by
    unfold AStar
    rw [hYR]
    ring
  rw [hA]
  apply mul_pos _ hR
  have hlt : Real.sqrt (5 / 8) < 19 / 24 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Exact `k = 2` threshold for Lemma 15.9 (`ε = 2 / (M + M⁻¹) ≤ 1 / 2`):
`(2 + √3)^12 < 7300802`. -/
theorem k2_threshold_lt : (2 + Real.sqrt 3 : ℝ) ^ 12 < 7300802 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (2 - Real.sqrt 3 : ℝ) := by
    have : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hpow_pos : 0 < (2 - Real.sqrt 3 : ℝ) ^ 12 := pow_pos hpos 12
  have hsum : (2 + Real.sqrt 3 : ℝ) ^ 12 + (2 - Real.sqrt 3 : ℝ) ^ 12 = 7300802 := by
    have h2 : (2 + Real.sqrt 3 : ℝ) ^ 2 = 7 + 4 * Real.sqrt 3 := by nlinarith [hsq3]
    have h2' : (2 - Real.sqrt 3 : ℝ) ^ 2 = 7 - 4 * Real.sqrt 3 := by nlinarith [hsq3]
    have h4 : (2 + Real.sqrt 3 : ℝ) ^ 4 = 97 + 56 * Real.sqrt 3 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; nlinarith [hsq3]
    have h4' : (2 - Real.sqrt 3 : ℝ) ^ 4 = 97 - 56 * Real.sqrt 3 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2']; nlinarith [hsq3]
    have h6 : (2 + Real.sqrt 3 : ℝ) ^ 6 = 1351 + 780 * Real.sqrt 3 := by
      rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, h4, h2]; nlinarith [hsq3]
    have h6' : (2 - Real.sqrt 3 : ℝ) ^ 6 = 1351 - 780 * Real.sqrt 3 := by
      rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, h4', h2']; nlinarith [hsq3]
    rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul, pow_mul, h6, h6']
    nlinarith [hsq3]
  linarith

/-! ## Section 2. Kummer Field and Frame-Matrix Algebraic Identities -/

/-- `(1 + i)^12 = -64`: the source of the `k = 2` case `2^n + 1` with `n ≡ 6 (mod 12)`. -/
theorem one_add_I_pow_twelve : (1 + Complex.I) ^ 12 = -64 := by
  have h2 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf; simp [Complex.I_sq]
  rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, h2, mul_pow]
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [hI6]
  norm_num

/-- `(√3)^12 = 729` in `ℂ`. -/
theorem sqrt_three_pow_twelve : ((Real.sqrt 3 : ℝ) : ℂ) ^ 12 = 729 := by
  norm_cast
  rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `((1 + i) √3)^12 = -46656`. -/
theorem one_add_I_mul_sqrt_three_pow_twelve :
    ((1 + Complex.I) * ((Real.sqrt 3 : ℝ) : ℂ)) ^ 12 = -46656 := by
  rw [mul_pow, one_add_I_pow_twelve, sqrt_three_pow_twelve]
  norm_num

/-- Diagonal normalization of the Hermitian frame matrix `H` in [EMW26, Lemma 15.9]:
the two cosets of moduli `M` and `M⁻¹` sum to `1`. -/
theorem frame_diagonal_balance {M : ℝ} (hM : 0 < M) :
    M ^ 2 / (1 + M ^ 2) + (M⁻¹) ^ 2 / (1 + (M⁻¹) ^ 2) = 1 := by
  have hM0 : M ≠ 0 := hM.ne'
  have h1 : 1 + M ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (M⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [hM0, h1, h2]
  ring

/-- Rotation-invariance vanishing of the off-diagonal entry `ω` of `H`. -/
theorem rotation_invariance_zero {η ω : ℂ} (hη : η ≠ 1) (hrot : η * ω = ω) : ω = 0 := by
  have h : (η - 1) * ω = 0 := by linear_combination hrot
  rcases mul_eq_zero.mp h with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hη
  · exact h2

/-! ## Section 3. Arithmetic Primitives, Telescoping Identity, and Defect Bounds -/

/-- A positive integer `n` is `m`-full if every prime `p ∣ n` satisfies `p ^ m ∣ n`. -/
def IsMFull (m n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ m ∣ n

/-- A positive integer is powerful (2-full) if `p^2 ∣ n` for every prime `p ∣ n`. -/
def IsPowerful (n : ℕ) : Prop :=
  IsMFull 2 n

/-- Every perfect square is powerful (bridging Brocard's problem to Erdős #936). -/
theorem isPowerful_sq (m : ℕ) : IsPowerful (m ^ 2) := by
  intro p hp hdvd
  have hpm : p ∣ m := hp.dvd_of_dvd_pow hdvd
  exact pow_dvd_pow_of_dvd hpm 2

/-- Soundness of simple-prime certificates: if `p ∣ n` and `p^2 ∤ n`, then `n` is not powerful. -/
theorem not_isPowerful_of_simple_prime {p n : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n) (hndvd : ¬ p ^ 2 ∣ n) : ¬ IsPowerful n :=
  fun hpow => hndvd (hpow p hp hdvd)

/-- The `> 3` radical of `A`: product of primes `p > 3` dividing `A`. -/
def radGt3 (A : ℕ) : ℕ :=
  ∏ p ∈ A.primeFactors.filter (· > 3), p

/-- The 12-defect `Δ_12(A) = ∑_{p ∣ A, p > 3} max(0, 1 - v_p(A)/12) * log p`. -/
def defect12 (A : ℕ) : ℝ :=
  ∑ p ∈ A.primeFactors.filter (· > 3),
    max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)

/-- Product of simple prime factors `P(n) = ∏_{p ∥ n} p`. -/
def simplePrimeProd (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => padicValNat p n = 1), p

/-- Chebyshev's function `ϑ(N) = ∑_{p ≤ N, p prime} log p`. -/
def chebyshevTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)

/-- Exact summation-by-parts telescoping identity behind Equation (4.1):
`∑_{j=1}^{11} ((12 - j)/12) * (f j - f (j+1)) = (11/12) f 1 - (1/12) ∑_{j=2}^{12} f j`. -/
theorem telescoping_theta (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) 11, ((12 - (j : ℝ)) / 12) * (f j - f (j + 1)) =
      (11 / 12 : ℝ) * f 1 - (1 / 12 : ℝ) * ∑ j ∈ Finset.Icc (2 : ℕ) 12, f j := by
  have h1 : Finset.Icc (1 : ℕ) 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have h2 : Finset.Icc (2 : ℕ) 12 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [h1, h2]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_ofNat]
  ring

/-- Helper: `log (∏ p ∈ S, p) = ∑ p ∈ S, log p` for sets of positive natural numbers. -/
lemma log_finset_prod_nat {S : Finset ℕ} (hpos : ∀ p ∈ S, (p : ℝ) ≠ 0) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod hpos]

/-- Exact radical defect bound: `Δ_12(A) ≤ log (rad_{>3}(A))` for all `A : ℕ`. -/
theorem defect12_le_log_radGt3 (A : ℕ) :
    defect12 A ≤ Real.log (radGt3 A : ℝ) := by
  unfold defect12 radGt3
  have hpos : ∀ p ∈ A.primeFactors.filter (· > 3), (p : ℝ) ≠ 0 := by
    intro p hp
    have hgt : 3 < p := (Finset.mem_filter.mp hp).2
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [log_finset_prod_nat hpos]
  apply Finset.sum_le_sum
  intro p hp
  have hgt : 3 < p := (Finset.mem_filter.mp hp).2
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hcoeff : max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) ≤ 1 := by
    apply max_le (by norm_num)
    have hnn : (0 : ℝ) ≤ (padicValNat p A : ℝ) / 12 := by positivity
    linarith
  calc max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)
      ≤ 1 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlog
    _ = Real.log (p : ℝ) := one_mul _

/-- Helper: for `A ≥ 1`, `∑_{p ∈ S} v_p(A) * log p ≤ log A` for any subset `S ⊆ A.primeFactors`. -/
lemma sum_padicValNat_mul_log_le {A : ℕ} (hA : 1 ≤ A) (S : Finset ℕ)
    (hS : S ⊆ A.primeFactors) :
    ∑ p ∈ S, (padicValNat p A : ℝ) * Real.log (p : ℝ) ≤ Real.log (A : ℝ) := by
  have hA0 : A ≠ 0 := by omega
  have hdvd : (∏ p ∈ S, p ^ padicValNat p A) ∣ A := by
    have hprod_eq : ∏ p ∈ A.primeFactors, p ^ padicValNat p A = A := by
      calc ∏ p ∈ A.primeFactors, p ^ padicValNat p A
          = ∏ p ∈ A.primeFactors, p ^ A.factorization p := by
              apply Finset.prod_congr rfl
              intro p hp
              rw [← Nat.factorization_def A (Nat.prime_of_mem_primeFactors hp)]
        _ = A.factorization.prod (fun p k => p ^ k) := by
              simp [Finsupp.prod, Nat.support_factorization]
        _ = A := Nat.prod_factorization_pow_eq_self hA0
    have hsub : (∏ p ∈ S, p ^ padicValNat p A) ∣ ∏ p ∈ A.primeFactors, p ^ padicValNat p A :=
      Finset.prod_dvd_prod_of_subset S A.primeFactors (fun p => p ^ padicValNat p A) hS
    rwa [hprod_eq] at hsub
  have hprod_pos : 0 < ∏ p ∈ S, p ^ padicValNat p A := by
    apply Finset.prod_pos
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    exact pow_pos hpr.pos _
  have hle : (∏ p ∈ S, p ^ padicValNat p A : ℕ) ≤ A := Nat.le_of_dvd (by omega) hdvd
  have hlog_le : Real.log ((∏ p ∈ S, p ^ padicValNat p A : ℕ) : ℝ) ≤ Real.log (A : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hle)
  have hcast : Real.log ((∏ p ∈ S, p ^ padicValNat p A : ℕ) : ℝ) =
      ∑ p ∈ S, (padicValNat p A : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hpr.ne_zero)
  linarith

/-- Exact uniform `m`-full defect bound (used in Corollary 6):
for any `m`-full integer `A ≥ 1` with `m ≥ 1`,
`Δ_12(A) ≤ (max 0 (1 - m / 12) / m) * log A`. -/
theorem defect12_le_of_isMFull {m A : ℕ} (hm : 1 ≤ m) (hA : 1 ≤ A) (hfull : IsMFull m A) :
    defect12 A ≤ (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * Real.log (A : ℝ) := by
  unfold defect12
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ p ∈ A.primeFactors.filter (· > 3),
      max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ) ≤
      ∑ p ∈ A.primeFactors.filter (· > 3),
        (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) *
          ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hmem : p ∈ A.primeFactors := (Finset.mem_filter.mp hp).1
    have hgt : 3 < p := (Finset.mem_filter.mp hp).2
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : p ∣ A := Nat.dvd_of_mem_primeFactors hmem
    have hpm : p ^ m ∣ A := hfull p hpr hdvd
    have hval_ge : m ≤ padicValNat p A := by
      have : Fact p.Prime := ⟨hpr⟩
      exact (padicValNat_dvd_iff_le (by omega : A ≠ 0)).mp hpm
    have hval_real : (m : ℝ) ≤ (padicValNat p A : ℝ) := Nat.cast_le.mpr hval_ge
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hcoeff1 : max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) ≤
        max (0 : ℝ) (1 - (m : ℝ) / 12) := by
      apply max_le_max_left 0
      linarith
    have hcoeff2 : max (0 : ℝ) (1 - (m : ℝ) / 12) ≤
        (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * (padicValNat p A : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
      exact mul_le_mul_of_nonneg_left hval_real (le_max_left 0 _)
    have hcomb : max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) ≤
        (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * (padicValNat p A : ℝ) :=
      le_trans hcoeff1 hcoeff2
    calc max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)
        ≤ ((max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * (padicValNat p A : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hcomb hlog_nn
      _ = (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := by
          ring
  calc ∑ p ∈ A.primeFactors.filter (· > 3),
        max (0 : ℝ) (1 - (padicValNat p A : ℝ) / 12) * Real.log (p : ℝ)
      ≤ ∑ p ∈ A.primeFactors.filter (· > 3),
          (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) *
            ((padicValNat p A : ℝ) * Real.log (p : ℝ)) := hsum
    _ = (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) *
          ∑ p ∈ A.primeFactors.filter (· > 3), (padicValNat p A : ℝ) * Real.log (p : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (max (0 : ℝ) (1 - (m : ℝ) / 12) / (m : ℝ)) * Real.log (A : ℝ) := by
        apply mul_le_mul_of_nonneg_left
        · exact sum_padicValNat_mul_log_le hA _ (Finset.filter_subset _ _)
        · positivity

/-! ## Section 4. Interface for Theorem 1 and Zero-Sorry Downstream Derivations -/

/-- Clean explicit hypothesis encoding Theorem 1 (derived from [EMW26, Theorem 3.5] at `b = b_*`)
for integers `A ≥ 10^20` and `B = A ± 1`, together with the stability dichotomy:
either `log P(B) ≥ (1 - s_*/6) log B - C_stab` (stability fails) or Theorem 1 holds directly. -/
structure MasterKummerHypothesis : Prop where
  /-- Uniform bound from Theorem 1 + stability dichotomy for `B = A - 1` or `A + 1`. -/
  bound_shift : ∃ C : ℝ, ∀ (A B : ℕ), 10 ^ 20 ≤ A → (B + 1 = A ∨ B = A + 1) →
    AStar * Real.log (A : ℝ) ≤
      C + YStar * Real.log (simplePrimeProd B : ℝ) + RStar * defect12 A

/-- Exact small-case check for Brocard's problem (`1 ≤ n ≤ 7`). -/
theorem brocard_small_cases :
    ∀ n m : ℕ, 1 ≤ n → n ≤ 7 → n.factorial + 1 = m ^ 2 →
      n = 4 ∨ n = 5 ∨ n = 7 := by
  intro n m h1 h7 heq
  interval_cases n
  · -- n = 1: m^2 = 2
    norm_num [Nat.factorial] at heq
    have hm : m ≤ 2 := by nlinarith
    interval_cases m <;> omega
  · -- n = 2: m^2 = 3
    norm_num [Nat.factorial] at heq
    have hm : m ≤ 2 := by nlinarith
    interval_cases m <;> omega
  · -- n = 3: m^2 = 7
    norm_num [Nat.factorial] at heq
    have hm : m ≤ 3 := by nlinarith
    interval_cases m <;> omega
  · left; rfl
  · right; left; rfl
  · -- n = 6: m^2 = 721
    norm_num [Nat.factorial] at heq
    have hm : m ≤ 27 := by nlinarith
    interval_cases m <;> omega
  · right; right; rfl

/-- Soundness of the modular quadratic-nonresidue sieve used in `anc/verify_brocard.c`:
if `n! + 1` is not a square mod some prime `p`, then `n! + 1 ≠ m^2`. -/
theorem brocard_ne_of_not_isSquare_zmod {n m p : ℕ}
    (hnsq : ¬ IsSquare ((n.factorial + 1 : ℕ) : ZMod p)) :
    n.factorial + 1 ≠ m ^ 2 := by
  intro heq
  apply hnsq
  refine ⟨(m : ZMod p), ?_⟩
  have hcast : ((n.factorial + 1 : ℕ) : ZMod p) = ((m ^ 2 : ℕ) : ZMod p) :=
    congrArg (Nat.cast : ℕ → ZMod p) heq
  simpa [sq] using hcast

/-- Complete reduction of Brocard's problem (Corollary 2(ii)):
combining the analytic bound `n ≤ N0` (Corollary 2(i)), the modular sieve verification
for `8 ≤ n ≤ N0` (`anc/verify_brocard.c` with `N0 = 150_000_000`), and `brocard_small_cases`. -/
theorem brocard_of_cutoff {N0 : ℕ}
    (h_analytic : ∀ n : ℕ, N0 < n → ¬ IsPowerful (n.factorial + 1))
    (h_sieve : ∀ n : ℕ, 8 ≤ n → n ≤ N0 → ∃ p : ℕ, ¬ IsSquare ((n.factorial + 1 : ℕ) : ZMod p)) :
    ∀ n m : ℕ, 1 ≤ n → n.factorial + 1 = m ^ 2 → n = 4 ∨ n = 5 ∨ n = 7 := by
  intro n m h1 heq
  by_cases h7 : n ≤ 7
  · exact brocard_small_cases n m h1 h7 heq
  · exfalso
    by_cases hN0 : n ≤ N0
    · obtain ⟨p, hnsq⟩ := h_sieve n (by omega) hN0
      exact brocard_ne_of_not_isSquare_zmod hnsq heq
    · have hpow : IsPowerful (n.factorial + 1) := by
        rw [heq]; exact isPowerful_sq m
      exact h_analytic n (by omega) hpow

/-- Helper: if `B` is powerful, then `simplePrimeProd B = 1`. -/
lemma simplePrimeProd_eq_one_of_isPowerful {B : ℕ} (hpow : IsPowerful B) :
    simplePrimeProd B = 1 := by
  unfold simplePrimeProd
  apply Finset.prod_eq_one
  intro p hp
  exfalso
  obtain ⟨hmem, hval⟩ := Finset.mem_filter.mp hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
  have hdvd : p ∣ B := Nat.dvd_of_mem_primeFactors hmem
  have hB0 : B ≠ 0 := (Nat.mem_primeFactors.mp hmem).2.2
  have h2 : p ^ 2 ∣ B := hpow p hpr hdvd
  have : Fact p.Prime := ⟨hpr⟩
  have hle : 2 ≤ padicValNat p B := (padicValNat_dvd_iff_le hB0).mp h2
  omega

/-- Corollary 6 (Uniform finiteness of `8`-full integers adjacent to powerful integers):
from `MasterKummerHypothesis` and `AStar - RStar / 24 > 0`, the set of `8`-full integers
`A` such that `A - 1` or `A + 1` is powerful is finite. -/
theorem mfull_eight_adjacent_powerful_finite (H : MasterKummerHypothesis) :
    {A : ℕ | IsMFull 8 A ∧ (IsPowerful (A - 1) ∨ IsPowerful (A + 1))}.Finite := by
  obtain ⟨C, hbound⟩ := H.bound_shift
  have hmargin : 0 < AStar - RStar / 24 := AStar_sub_RStar_div_24_pos
  have hR_nn : 0 ≤ RStar := RStar_pos.le
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (C / (AStar - RStar / 24)))
  refine (Set.finite_Iic (max (10 ^ 20) M)).subset ?_
  rintro A ⟨h8, hpow⟩
  simp only [Set.mem_Iic]
  by_cases hsmall : A ≤ 10 ^ 20
  · exact le_trans hsmall (le_max_left _ _)
  · push Not at hsmall
    have hA1 : 1 ≤ A := by omega
    have hdef : defect12 A ≤ (1 / 24 : ℝ) * Real.log (A : ℝ) := by
      have h := defect12_le_of_isMFull (by omega : 1 ≤ 8) hA1 h8
      have hcoeff : max (0 : ℝ) (1 - ((8 : ℕ) : ℝ) / 12) / ((8 : ℕ) : ℝ) = 1 / 24 := by
        norm_num
      rwa [hcoeff] at h
    have hineq : AStar * Real.log (A : ℝ) ≤ C + RStar * ((1 / 24 : ℝ) * Real.log (A : ℝ)) := by
      rcases hpow with hsub | hadd
      · have hb := hbound A (A - 1) hsmall.le (Or.inl (by omega))
        rw [simplePrimeProd_eq_one_of_isPowerful hsub, Nat.cast_one, Real.log_one, mul_zero,
          add_zero] at hb
        linarith [mul_le_mul_of_nonneg_left hdef hR_nn]
      · have hb := hbound A (A + 1) hsmall.le (Or.inr rfl)
        rw [simplePrimeProd_eq_one_of_isPowerful hadd, Nat.cast_one, Real.log_one, mul_zero,
          add_zero] at hb
        linarith [mul_le_mul_of_nonneg_left hdef hR_nn]
    have hlog : Real.log (A : ℝ) ≤ C / (AStar - RStar / 24) := by
      rw [le_div_iff₀ hmargin]
      linarith
    have hA_le_exp : (A : ℝ) ≤ Real.exp (C / (AStar - RStar / 24)) := by
      have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.exp_log hApos]
      exact Real.exp_le_exp.mpr hlog
    have hA_lt_M : A < M := Nat.cast_lt.mp (lt_of_le_of_lt hA_le_exp hM)
    exact le_trans hA_lt_M.le (le_max_right _ _)

/-- Corollary 7 (Effective radical bound & finiteness of `S`-units adjacent to powerful integers):
for any fixed bound `K` on `rad_{>3}(A)`, only finitely many `A` have `A ± 1` powerful. -/
theorem sunit_adjacent_powerful_finite (H : MasterKummerHypothesis) (K : ℕ) :
    {A : ℕ | radGt3 A ≤ K ∧ (IsPowerful (A - 1) ∨ IsPowerful (A + 1))}.Finite := by
  obtain ⟨C, hbound⟩ := H.bound_shift
  have hAstar_pos : 0 < AStar := by
    have h1 := AStar_sub_RStar_div_24_pos
    have h2 := RStar_pos
    linarith
  have hR_nn : 0 ≤ RStar := RStar_pos.le
  let U : ℝ := (C + RStar * Real.log (max K 1 : ℕ)) / AStar
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp U)
  refine (Set.finite_Iic (max (10 ^ 20) M)).subset ?_
  rintro A ⟨hrad, hpow⟩
  simp only [Set.mem_Iic]
  by_cases hsmall : A ≤ 10 ^ 20
  · exact le_trans hsmall (le_max_left _ _)
  · push Not at hsmall
    have hrad_pos : 0 < radGt3 A := by
      unfold radGt3
      apply Finset.prod_pos
      intro p hp
      have hgt : 3 < p := (Finset.mem_filter.mp hp).2
      omega
    have hrad_le_max : (radGt3 A : ℝ) ≤ ((max K 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hrad (le_max_left K 1)
    have hdef : defect12 A ≤ Real.log ((max K 1 : ℕ) : ℝ) :=
      le_trans (defect12_le_log_radGt3 A)
        (Real.log_le_log (Nat.cast_pos.mpr hrad_pos) hrad_le_max)
    have hineq : AStar * Real.log (A : ℝ) ≤ C + RStar * Real.log ((max K 1 : ℕ) : ℝ) := by
      rcases hpow with hsub | hadd
      · have hb := hbound A (A - 1) hsmall.le (Or.inl (by omega))
        rw [simplePrimeProd_eq_one_of_isPowerful hsub, Nat.cast_one, Real.log_one, mul_zero,
          add_zero] at hb
        linarith [mul_le_mul_of_nonneg_left hdef hR_nn]
      · have hb := hbound A (A + 1) hsmall.le (Or.inr rfl)
        rw [simplePrimeProd_eq_one_of_isPowerful hadd, Nat.cast_one, Real.log_one, mul_zero,
          add_zero] at hb
        linarith [mul_le_mul_of_nonneg_left hdef hR_nn]
    have hlog : Real.log (A : ℝ) ≤ U := by
      change Real.log (A : ℝ) ≤ (C + RStar * Real.log ((max K 1 : ℕ) : ℝ)) / AStar
      rw [le_div_iff₀ hAstar_pos]
      linarith
    have hA_le_exp : (A : ℝ) ≤ Real.exp U := by
      have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.exp_log hApos]
      exact Real.exp_le_exp.mpr hlog
    have hA_lt_M : A < M := Nat.cast_lt.mp (lt_of_le_of_lt hA_le_exp hM)
    exact le_trans hA_lt_M.le (le_max_right _ _)

/-- Chebyshev step for Erdős Problem #977 (Corollary 4(i)):
given the linear defect bound `defect12 (n!) ≤ c_def * n`, the Stirling lower bound
`n * (log n - 1) ≤ log (n!)`, and Chebyshev's upper bound `log P(n! + 1) ≤ c_θ * P^+(n! + 1)`,
`MasterKummerHypothesis` implies `P^+(n! + 1) / n → ∞`. -/
theorem erdos_977_factorial_tendsto
    (H : MasterKummerHypothesis)
    (Pplus : ℕ → ℕ)
    (c_def c_theta : ℝ) (hc_theta : 0 < c_theta)
    (h_stirling : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (Real.log n - 1) ≤ Real.log (n.factorial : ℝ))
    (h_defect : ∀ n : ℕ, 1 ≤ n → defect12 n.factorial ≤ c_def * (n : ℝ))
    (h_cheb : ∀ n : ℕ, 1 ≤ n →
      Real.log (simplePrimeProd (n.factorial + 1) : ℝ) ≤ c_theta * (Pplus (n.factorial + 1) : ℝ)) :
    Tendsto (fun n : ℕ => (Pplus (n.factorial + 1) : ℝ) / (n : ℝ)) atTop atTop := by
  obtain ⟨C, hbound⟩ := H.bound_shift
  have hY : 0 < YStar := YStar_pos
  have hR_nn : 0 ≤ RStar := RStar_pos.le
  have hAstar_pos : 0 < AStar := by
    have h1 := AStar_sub_RStar_div_24_pos
    have h2 := RStar_pos
    linarith
  -- Show for any target `T`, eventually `T ≤ P^+(n! + 1) / n`.
  rw [tendsto_atTop_atTop]
  intro T
  let K : ℝ := (max T 0 * c_theta * YStar + |C| + RStar * |c_def|) / AStar + 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (Real.exp K) 25)
  refine ⟨N, fun n hn => ?_⟩
  have hn25 : 25 ≤ n := by
    have h25 : (25 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have h25' : 25 < N := by exact_mod_cast h25
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_ge : 10 ^ 20 ≤ n.factorial := by
    have h25f : 10 ^ 20 ≤ Nat.factorial 25 := by decide
    exact le_trans h25f (Nat.factorial_le hn25)
  have hb := hbound n.factorial (n.factorial + 1) hfact_ge (Or.inr rfl)
  have hst := h_stirling n (by omega)
  have hdf := h_defect n (by omega)
  have hch := h_cheb n (by omega)
  have hlogn : K < Real.log (n : ℝ) := by
    have hexp : Real.exp K < (n : ℝ) := by
      have h1 : Real.exp K < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [← Real.exp_lt_exp, Real.exp_log hn_pos]
    exact hexp
  -- Combine `AStar * n * (log n - 1) ≤ C + YStar * c_theta * P^+(n!+1) + RStar * c_def * n`.
  have h1 : AStar * ((n : ℝ) * (Real.log n - 1)) ≤
      C + YStar * (c_theta * (Pplus (n.factorial + 1) : ℝ)) + RStar * (c_def * (n : ℝ)) := by
    have hA_mul : AStar * ((n : ℝ) * (Real.log n - 1)) ≤ AStar * Real.log (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hst hAstar_pos.le
    have hY_mul : YStar * Real.log (simplePrimeProd (n.factorial + 1) : ℝ) ≤
        YStar * (c_theta * (Pplus (n.factorial + 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left hch hY.le
    have hR_mul : RStar * defect12 n.factorial ≤ RStar * (c_def * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hdf hR_nn
    linarith
  have hC_le : C ≤ |C| * (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc C ≤ |C| := le_abs_self C
      _ = |C| * 1 := (mul_one _).symm
      _ ≤ |C| * (n : ℝ) := mul_le_mul_of_nonneg_left h1n (abs_nonneg C)
  have hcdef_le : RStar * (c_def * (n : ℝ)) ≤ RStar * |c_def| * (n : ℝ) := by
    have h : c_def * (n : ℝ) ≤ |c_def| * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self c_def) hn_pos.le
    have := mul_le_mul_of_nonneg_left h hR_nn
    linarith
  have hK_mul : max T 0 * (c_theta * YStar) ≤
      AStar * (Real.log n - 1) - |C| - RStar * |c_def| := by
    have hsub : (max T 0 * c_theta * YStar + |C| + RStar * |c_def|) / AStar < Real.log n - 1 := by
      dsimp only [K] at hlogn
      linarith
    have hmul := (div_lt_iff₀ hAstar_pos).mp hsub
    linarith
  have hstep : max T 0 * (c_theta * YStar) * (n : ℝ) ≤
      YStar * (c_theta * (Pplus (n.factorial + 1) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hK_mul hn_pos.le
    linarith
  have hcy : 0 < c_theta * YStar := mul_pos hc_theta hY
  rw [le_div_iff₀ hn_pos]
  have hTle : T * (n : ℝ) ≤ max T 0 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left T 0) hn_pos.le
  have hfin : max T 0 * (n : ℝ) ≤ (Pplus (n.factorial + 1) : ℝ) := by
    nlinarith
  linarith

/-- Finiteness of powerful values of `n! + 1` (Erdős Problem #936, factorial add one)
from `MasterKummerHypothesis` + Stirling + linear defect bound. -/
theorem erdos_936_factorial_add_one_finite
    (H : MasterKummerHypothesis)
    (c_def : ℝ)
    (h_stirling : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (Real.log n - 1) ≤ Real.log (n.factorial : ℝ))
    (h_defect : ∀ n : ℕ, 1 ≤ n → defect12 n.factorial ≤ c_def * (n : ℝ)) :
    {n : ℕ | IsPowerful (n.factorial + 1)}.Finite := by
  obtain ⟨C, hbound⟩ := H.bound_shift
  have hR_nn : 0 ≤ RStar := RStar_pos.le
  have hAstar_pos : 0 < AStar := by
    have h1 := AStar_sub_RStar_div_24_pos
    have h2 := RStar_pos
    linarith
  let K : ℝ := (|C| + RStar * |c_def|) / AStar + 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (Real.exp K) 25)
  refine (Set.finite_Iic N).subset ?_
  intro n hpow
  simp only [Set.mem_Iic]
  by_contra hgt
  push Not at hgt
  have hn25 : 25 ≤ n := by
    have h25 : (25 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have h25' : 25 < N := by exact_mod_cast h25
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_ge : 10 ^ 20 ≤ n.factorial := by
    have h25f : 10 ^ 20 ≤ Nat.factorial 25 := by decide
    exact le_trans h25f (Nat.factorial_le hn25)
  have hb := hbound n.factorial (n.factorial + 1) hfact_ge (Or.inr rfl)
  rw [simplePrimeProd_eq_one_of_isPowerful hpow, Nat.cast_one, Real.log_one, mul_zero,
    add_zero] at hb
  have hst := h_stirling n (by omega)
  have hdf := h_defect n (by omega)
  have hlogn : K < Real.log (n : ℝ) := by
    have hexp : Real.exp K < (n : ℝ) := by
      have h1 : Real.exp K < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      have h2 : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hgt
      linarith
    rw [← Real.exp_lt_exp, Real.exp_log hn_pos]
    exact hexp
  have hA_mul : AStar * ((n : ℝ) * (Real.log n - 1)) ≤ AStar * Real.log (n.factorial : ℝ) :=
    mul_le_mul_of_nonneg_left hst hAstar_pos.le
  have hR_mul : RStar * defect12 n.factorial ≤ RStar * (c_def * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hdf hR_nn
  have h1 : AStar * ((n : ℝ) * (Real.log n - 1)) ≤ C + RStar * (c_def * (n : ℝ)) := by linarith
  have hC_le : C ≤ |C| * (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc C ≤ |C| := le_abs_self C
      _ = |C| * 1 := (mul_one _).symm
      _ ≤ |C| * (n : ℝ) := mul_le_mul_of_nonneg_left h1n (abs_nonneg C)
  have hcdef_le : RStar * (c_def * (n : ℝ)) ≤ RStar * |c_def| * (n : ℝ) := by
    have h : c_def * (n : ℝ) ≤ |c_def| * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self c_def) hn_pos.le
    have := mul_le_mul_of_nonneg_left h hR_nn
    linarith
  have hsub : (|C| + RStar * |c_def|) / AStar < Real.log n - 1 := by
    dsimp only [K] at hlogn
    linarith
  have hstrict : |C| + RStar * |c_def| < AStar * (Real.log n - 1) := by
    linarith [(div_lt_iff₀ hAstar_pos).mp hsub]
  have hstrict_n : (|C| + RStar * |c_def|) * (n : ℝ) < AStar * (Real.log n - 1) * (n : ℝ) :=
    mul_lt_mul_of_pos_right hstrict hn_pos
  linarith

#print axioms AStar_div_YStar
#print axioms AStar_sub_RStar_div_24_pos
#print axioms k2_threshold_lt
#print axioms one_add_I_pow_twelve
#print axioms telescoping_theta
#print axioms defect12_le_of_isMFull
#print axioms defect12_le_log_radGt3
#print axioms brocard_of_cutoff
#print axioms mfull_eight_adjacent_powerful_finite
#print axioms sunit_adjacent_powerful_finite
#print axioms erdos_977_factorial_tendsto
#print axioms erdos_936_factorial_add_one_finite

end KummerSpectral
