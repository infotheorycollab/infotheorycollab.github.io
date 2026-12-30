import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ExternalHypotheses
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.Waterhouse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Appendix A Thresholds, Proposition 1, and Proposition 2

1. **Appendix A Threshold Inequalities (Unconditional)**:
   - `q ≥ 205` inequalities for Theorems 1 and 3
   - `q ≥ 289` inequalities for Proposition 1 and Theorem 4(b)
   - `q ≥ 337` (uniform `p = 1/2`) coupling inequality for Theorem 4(a)
   - `q ≥ 3415` inequalities for Proposition 2
   - `q ≥ 24583` Fan deep-hole threshold inequalities for Theorem 5
2. **Proposition 1 (`small_field_elliptic_maximum`)**:
   Under Hypothesis `(HR3)` alone, for odd `q ≥ 289` and `3 ≤ k ≤ (q + 1 - 2√q) / 10`, any
   subset `A` of an elliptic group `G` avoiding `t ∈ Σ_k(A)` has `|A| ≤ M(q)`.
3. **Proposition 2 (`smooth_elliptic_inverse_sum`)**:
   Under Hypotheses `(HR3)` and `(HR-Odd)` and `CitedKaasBuhrmanBinomialMedian`, for odd
   `q ≥ 3415`, `|A| ≥ (q + 7) / 2`, and `3 ≤ j ≤ |A| / 2`, `t ∉ Σ_j(A)` iff `A` lies in an
   index-two coset `a + H` with `t ∉ j • a + H`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

universe u

/-! ### Appendix A: Analytic and Arithmetic Threshold Bounds -/

/-- `⌊2√q⌋ = Nat.sqrt (4q)` lies between `2⌊√q⌋` and `2⌊√q⌋ + 1`. -/
theorem two_sqrt_le_sqrt_four_mul (q : ℕ) : 2 * Nat.sqrt q ≤ Nat.sqrt (4 * q) := by
  rw [Nat.le_sqrt']
  have := Nat.sqrt_le' q
  nlinarith

theorem sqrt_four_mul_le (q : ℕ) : Nat.sqrt (4 * q) ≤ 2 * Nat.sqrt q + 1 := by
  have h1 := Nat.sqrt_le' (4 * q)
  have h2 := Nat.lt_succ_sqrt' q
  by_contra h
  push Not at h
  have : (2 * Nat.sqrt q + 2) ^ 2 ≤ Nat.sqrt (4 * q) ^ 2 := Nat.pow_le_pow_left h 2
  nlinarith

/-- The Hasse lower end `q + 1 - ⌊2√q⌋` is at least `256` for `q ≥ 289`. -/
theorem hasse_lo_ge_256 {q : ℕ} (hq : 289 ≤ q) : 256 ≤ q + 1 - Nat.sqrt (4 * q) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = 289 + r := ⟨q - 289, by omega⟩
  have : Nat.sqrt (4 * (289 + r)) < 35 + r := Nat.sqrt_lt'.mpr (by nlinarith)
  omega

/-- The Hasse lower end `q + 1 - ⌊2√q⌋` is at least `3300` for `q ≥ 3415`. -/
theorem hasse_lo_ge_3300 {q : ℕ} (hq : 3415 ≤ q) : 3300 ≤ q + 1 - Nat.sqrt (4 * q) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = 3415 + r := ⟨q - 3415, by omega⟩
  have : Nat.sqrt (4 * (3415 + r)) < 117 + r := Nat.sqrt_lt'.mpr (by nlinarith)
  omega

/-- Appendix A.1: Threshold `q ≥ 205` inequalities for Theorem 3 (`k = 4` classification). -/
theorem threshold_205_ineqs {q N : ℕ} (hodd : Odd q) (hq : 205 ≤ q)
    (hN : N ≤ q + 2 + 2 * Nat.sqrt q) :
    (2 : ℝ) / 5 * (N : ℝ) < (((q + 5) / 2 : ℕ) : ℝ) ∧ 102 < (q + 5) / 2 ∧
    (1 : ℝ) / 4 * (N : ℝ) < (((q + 3) / 2 : ℕ) : ℝ) ∧ 102 < (q + 3) / 2 := by
  obtain ⟨m, hm⟩ := hodd
  have hs : (Nat.sqrt q : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast Nat.sqrt_le' q
  have hN' : (N : ℝ) ≤ (q : ℝ) + 2 + 2 * (Nat.sqrt q : ℝ) := by exact_mod_cast hN
  have hq5 : (((q + 5) / 2 : ℕ) : ℝ) = ((q : ℝ) + 5) / 2 := by
    have : (q + 5) / 2 = m + 3 := by omega
    rw [this]; push_cast
    have hq' : (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    linarith
  have hq3 : (((q + 3) / 2 : ℕ) : ℝ) = ((q : ℝ) + 3) / 2 := by
    have : (q + 3) / 2 = m + 2 := by omega
    rw [this]; push_cast
    have hq' : (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    linarith
  refine ⟨?_, by omega, ?_, by omega⟩
  · rw [hq5]; nlinarith [sq_nonneg ((Nat.sqrt q : ℝ) - 4)]
  · rw [hq3]; nlinarith [sq_nonneg ((Nat.sqrt q : ℝ) - 1)]

/-- Appendix A.2: Threshold `q ≥ 289` inequalities for Proposition 1 and Theorem 4(b). -/
theorem threshold_289_ineqs {q N : ℕ} (hq : 289 ≤ q) (hN : q + 1 - Nat.sqrt (4 * q) ≤ N) :
    256 ≤ N ∧ Nat.sqrt q ≤ (q + 1 - Nat.sqrt (4 * q)) / 10 := by
  have h256 := hasse_lo_ge_256 hq
  have ht := sqrt_four_mul_le q
  have h17 : 17 ≤ Nat.sqrt q := Nat.le_sqrt'.mpr (by omega)
  have hsq : (Nat.sqrt q) ^ 2 ≤ q := Nat.sqrt_le' q
  have h12 : 12 * Nat.sqrt q ≤ q := by nlinarith
  exact ⟨by omega, by omega⟩

/-- Helper `ℕ` exponential bound: for all `m ≥ 52`, `2 * (8 * m + 20) * 7 ^ m < 8 ^ m`. -/
private theorem exp_bound_7_8_52 {m : ℕ} (hm : 52 ≤ m) :
    2 * (8 * m + 20) * 7 ^ m < 8 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 * (8 * (m + 1) + 20) * 7 ≤ 8 * (2 * (8 * m + 20)) := by omega
    calc 2 * (8 * (m + 1) + 20) * 7 ^ (m + 1)
        = (2 * (8 * (m + 1) + 20) * 7) * 7 ^ m := by ring
      _ ≤ (8 * (2 * (8 * m + 20))) * 7 ^ m := Nat.mul_le_mul_right _ h1
      _ = 8 * (2 * (8 * m + 20) * 7 ^ m) := by ring
      _ < 8 * 8 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 8 ^ (m + 1) := by ring

/-- Appendix A.3: Uniform `p = 1/2` coupling inequality for all odd `q ≥ 337` (Theorem 4(a)). -/
theorem threshold_337_half_coupling {q N : ℕ} (hodd : Odd q) (hq : 337 ≤ q)
    (hNmax : N ≤ q + 2 + 2 * Nat.sqrt q) :
    let D := (q + 1) - max (N / 2) 102 - 1
    let L := D / 3
    2 * (N : ℝ) * (1 - (1 / 2 : ℝ) ^ 3) ^ L < 1 := by
  intro D L
  have h78 : (1 - (1 / 2 : ℝ) ^ 3) = (7 : ℝ) / 8 := by norm_num
  rw [h78]
  -- Reduce to pure ℕ inequality: 2 * N * 7 ^ L < 8 ^ L
  suffices hnat : 2 * N * 7 ^ L < 8 ^ L by
    have hpos : (0 : ℝ) < (8 : ℝ) ^ L := by positivity
    have hr : (2 : ℝ) * (N : ℝ) * (7 : ℝ) ^ L < (8 : ℝ) ^ L := by exact_mod_cast hnat
    rw [div_pow, mul_div_assoc', div_lt_one hpos]
    exact hr
  -- First, for q ≥ 337, max (N / 2) 102 ≤ (q + 1 + 2 * Nat.sqrt q) / 2
  have h18 : 18 ≤ Nat.sqrt q := Nat.le_sqrt'.mpr (by omega)
  have hN_le_max : N ≤ q + 2 + 2 * Nat.sqrt q := hNmax
  let Nmax := q + 2 + 2 * Nat.sqrt q
  let Dmin := (q + 1) - max (Nmax / 2) 102 - 1
  let Lmin := Dmin / 3
  have hL_ge : Lmin ≤ L := by
    have h1 : N / 2 ≤ Nmax / 2 := Nat.div_le_div_right hN_le_max
    have h2 : max (N / 2) 102 ≤ max (Nmax / 2) 102 := max_le_max_right 102 h1
    have h3 : Dmin ≤ D := Nat.sub_le_sub_right (Nat.sub_le_sub_left h2 _) _
    exact Nat.div_le_div_right h3
  -- Suffices to show 2 * Nmax * 7 ^ Lmin < 8 ^ Lmin, since N ≤ Nmax and Lmin ≤ L!
  suffices hworst : 2 * Nmax * 7 ^ Lmin < 8 ^ Lmin by
    have hpow : 7 ^ L * 8 ^ Lmin ≤ 7 ^ Lmin * 8 ^ L := by
      have : ∃ k, L = Lmin + k := ⟨L - Lmin, by omega⟩
      obtain ⟨k, hk⟩ := this
      rw [hk, pow_add, pow_add]
      have h78k : 7 ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by decide) k
      calc 7 ^ Lmin * 7 ^ k * 8 ^ Lmin
          = 7 ^ Lmin * 8 ^ Lmin * 7 ^ k := by ring
        _ ≤ 7 ^ Lmin * 8 ^ Lmin * 8 ^ k := Nat.mul_le_mul_left _ h78k
        _ = 7 ^ Lmin * (8 ^ Lmin * 8 ^ k) := by ring
    have h1 : 2 * N * 7 ^ L * 8 ^ Lmin ≤ 2 * Nmax * 7 ^ Lmin * 8 ^ L := by
      calc 2 * N * 7 ^ L * 8 ^ Lmin
          ≤ 2 * Nmax * 7 ^ L * 8 ^ Lmin := by
            have := Nat.mul_le_mul_left 2 hN_le_max
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
        _ = 2 * Nmax * (7 ^ L * 8 ^ Lmin) := by ring
        _ ≤ 2 * Nmax * (7 ^ Lmin * 8 ^ L) := Nat.mul_le_mul_left _ hpow
        _ = 2 * Nmax * 7 ^ Lmin * 8 ^ L := by ring
    have h2 : 2 * Nmax * 7 ^ Lmin * 8 ^ L < 8 ^ Lmin * 8 ^ L :=
      Nat.mul_lt_mul_of_pos_right hworst (by positivity)
    have h3 : 2 * N * 7 ^ L * 8 ^ Lmin < 8 ^ L * 8 ^ Lmin := by
      calc 2 * N * 7 ^ L * 8 ^ Lmin < 8 ^ Lmin * 8 ^ L := lt_of_le_of_lt h1 h2
        _ = 8 ^ L * 8 ^ Lmin := by ring
    exact Nat.lt_of_mul_lt_mul_right h3
  by_cases hq361 : 361 ≤ q
  · -- Tail q ≥ 361: use m = (q - 2 * Nat.sqrt q - 7) / 6 ≥ 52 and exp_bound_7_8_52
    have h19 : 19 ≤ Nat.sqrt q := Nat.le_sqrt'.mpr (by omega)
    have hsq : (Nat.sqrt q) ^ 2 ≤ q := Nat.sqrt_le' q
    have hNmax_half : 102 ≤ Nmax / 2 := by dsimp [Nmax]; omega
    let m := (q - 2 * Nat.sqrt q - 7) / 6
    have hm52 : 52 ≤ m := by
      dsimp [m]
      have : 2 * Nat.sqrt q + 319 ≤ q := by nlinarith
      omega
    have hm_le : m ≤ Lmin := by
      dsimp [m, Lmin, Dmin, Nmax]
      rw [max_eq_left hNmax_half]
      omega
    have hN_le : Nmax ≤ 8 * m + 20 := by
      dsimp [m, Nmax]
      have h18s : 18 * Nat.sqrt q ≤ q := by nlinarith
      omega
    have hexp := exp_bound_7_8_52 hm52
    have hpow : 7 ^ Lmin * 8 ^ m ≤ 7 ^ m * 8 ^ Lmin := by
      obtain ⟨k, hk⟩ : ∃ k, Lmin = m + k := ⟨Lmin - m, by omega⟩
      rw [hk, pow_add, pow_add]
      have h78k : 7 ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by decide) k
      calc 7 ^ m * 7 ^ k * 8 ^ m = 7 ^ m * 8 ^ m * 7 ^ k := by ring
        _ ≤ 7 ^ m * 8 ^ m * 8 ^ k := Nat.mul_le_mul_left _ h78k
        _ = 7 ^ m * (8 ^ m * 8 ^ k) := by ring
    have h1 : 2 * Nmax * 7 ^ Lmin * 8 ^ m ≤ 2 * (8 * m + 20) * 7 ^ m * 8 ^ Lmin := by
      calc 2 * Nmax * 7 ^ Lmin * 8 ^ m
          ≤ 2 * (8 * m + 20) * 7 ^ Lmin * 8 ^ m := by
            have := Nat.mul_le_mul_left 2 hN_le
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
        _ = 2 * (8 * m + 20) * (7 ^ Lmin * 8 ^ m) := by ring
        _ ≤ 2 * (8 * m + 20) * (7 ^ m * 8 ^ Lmin) := Nat.mul_le_mul_left _ hpow
        _ = 2 * (8 * m + 20) * 7 ^ m * 8 ^ Lmin := by ring
    have h2 : 2 * (8 * m + 20) * 7 ^ m * 8 ^ Lmin < 8 ^ m * 8 ^ Lmin :=
      Nat.mul_lt_mul_of_pos_right hexp (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (by
      calc 2 * Nmax * 7 ^ Lmin * 8 ^ m < 8 ^ m * 8 ^ Lmin := lt_of_le_of_lt h1 h2
        _ = 8 ^ Lmin * 8 ^ m := by ring)
  · -- Finite range 337 ≤ q < 361: only 24 integers, all have Nat.sqrt q = 18!
    have hq_lt : q < 361 := by omega
    have hsqrt18 : Nat.sqrt q = 18 := by
      have hge : 18 ≤ Nat.sqrt q := Nat.le_sqrt'.mpr (by omega)
      have hlt : Nat.sqrt q < 19 := by
        by_contra h
        have hsq := Nat.sqrt_le' q
        nlinarith
      omega
    dsimp [Lmin, Dmin, Nmax]
    rw [hsqrt18]
    interval_cases q <;> norm_num

/-- Helper `ℕ` exponential bound for Proposition 2 non-coset branch:
for all `k`, `2 * (3349 + 50 * k) * 7 ^ (66 + k) < 8 ^ (66 + k)`. -/
private theorem exp_bound_7_8_66 (k : ℕ) :
    2 * (3349 + 50 * k) * 7 ^ (66 + k) < 8 ^ (66 + k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 2 * (3349 + 50 * (k + 1)) * 7 ≤ 8 * (2 * (3349 + 50 * k)) := by omega
    calc 2 * (3349 + 50 * (k + 1)) * 7 ^ (66 + (k + 1))
        = (2 * (3349 + 50 * (k + 1)) * 7) * 7 ^ (66 + k) := by rw [← add_assoc, pow_succ]; ring
      _ ≤ (8 * (2 * (3349 + 50 * k))) * 7 ^ (66 + k) := Nat.mul_le_mul_right _ h1
      _ = 8 * (2 * (3349 + 50 * k) * 7 ^ (66 + k)) := by ring
      _ < 8 * 8 ^ (66 + k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 8 ^ (66 + (k + 1)) := by rw [← add_assoc, pow_succ]; ring

/-- Proposition 2 non-coset branch inequality: for all `N ≥ 3300`, `2 * N * (7 / 8) ^ (N / 50) < 1`. -/
theorem threshold_3415_noncoset_coupling {N : ℕ} (hN : 3300 ≤ N) :
    2 * (N : ℝ) * (1 - (1 / 2 : ℝ) ^ 3) ^ ((6 * N / 100) / 3) < 1 := by
  have h78 : (1 - (1 / 2 : ℝ) ^ 3) = (7 : ℝ) / 8 := by norm_num
  rw [h78]
  set L := (6 * N / 100) / 3
  have hL : 66 + (N - 3300) / 50 ≤ L := by dsimp [L]; omega
  suffices hnat : 2 * N * 7 ^ L < 8 ^ L by
    have hpos : (0 : ℝ) < (8 : ℝ) ^ L := by positivity
    have hr : (2 : ℝ) * (N : ℝ) * (7 : ℝ) ^ L < (8 : ℝ) ^ L := by exact_mod_cast hnat
    rw [div_pow, mul_div_assoc', div_lt_one hpos]
    exact hr
  let k := (N - 3300) / 50
  have hN_le : N ≤ 3349 + 50 * k := by dsimp [k]; omega
  have hexp := exp_bound_7_8_66 k
  have hpow : 7 ^ L * 8 ^ (66 + k) ≤ 7 ^ (66 + k) * 8 ^ L := by
    obtain ⟨d, hd⟩ : ∃ d, L = (66 + k) + d := ⟨L - (66 + k), by omega⟩
    have h78d : 7 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by decide) d
    calc 7 ^ L * 8 ^ (66 + k)
        = 7 ^ (66 + k) * 8 ^ (66 + k) * 7 ^ d := by rw [hd, pow_add]; ring
      _ ≤ 7 ^ (66 + k) * 8 ^ (66 + k) * 8 ^ d := Nat.mul_le_mul_left _ h78d
      _ = 7 ^ (66 + k) * 8 ^ L := by rw [hd, pow_add]; ring
  have h1 : 2 * N * 7 ^ L * 8 ^ (66 + k) ≤ 2 * (3349 + 50 * k) * 7 ^ (66 + k) * 8 ^ L := by
    calc 2 * N * 7 ^ L * 8 ^ (66 + k)
        ≤ 2 * (3349 + 50 * k) * 7 ^ L * 8 ^ (66 + k) := by
          have := Nat.mul_le_mul_left 2 hN_le
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = 2 * (3349 + 50 * k) * (7 ^ L * 8 ^ (66 + k)) := by ring
      _ ≤ 2 * (3349 + 50 * k) * (7 ^ (66 + k) * 8 ^ L) := Nat.mul_le_mul_left _ hpow
      _ = 2 * (3349 + 50 * k) * 7 ^ (66 + k) * 8 ^ L := by ring
  have h2 : 2 * (3349 + 50 * k) * 7 ^ (66 + k) * 8 ^ L < 8 ^ (66 + k) * 8 ^ L :=
    Nat.mul_lt_mul_of_pos_right hexp (by positivity)
  exact Nat.lt_of_mul_lt_mul_right (by
    calc 2 * N * 7 ^ L * 8 ^ (66 + k) < 8 ^ (66 + k) * 8 ^ L := lt_of_le_of_lt h1 h2
      _ = 8 ^ L * 8 ^ (66 + k) := by ring)

/-- Helper `ℕ` exponential bound for Proposition 2 near-coset tail (`N ≥ 4200`):
for all `k`, `(4218 + 18 * k) * 26 ^ (233 + k) < 27 ^ (233 + k)`. -/
private theorem exp_bound_26_27_233 (k : ℕ) :
    (4218 + 18 * k) * 26 ^ (233 + k) < 27 ^ (233 + k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (4218 + 18 * (k + 1)) * 26 ≤ 27 * (4218 + 18 * k) := by omega
    calc (4218 + 18 * (k + 1)) * 26 ^ (233 + (k + 1))
        = ((4218 + 18 * (k + 1)) * 26) * 26 ^ (233 + k) := by rw [← add_assoc, pow_succ]; ring
      _ ≤ (27 * (4218 + 18 * k)) * 26 ^ (233 + k) := Nat.mul_le_mul_right _ h1
      _ = 27 * ((4218 + 18 * k) * 26 ^ (233 + k)) := by ring
      _ < 27 * 27 ^ (233 + k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 27 ^ (233 + (k + 1)) := by rw [← add_assoc, pow_succ]; ring

/-- Appendix A.5: Fan deep-hole threshold for all `q ≥ 24583` (Theorem 5). -/
theorem threshold_24583_fan {q : ℕ} (hq : 24583 ≤ q) :
    608 * Real.log (q : ℝ) ≤ ((q : ℝ) + 5) / 4 ∧
    (208 * (q : ℝ) * Real.log (q : ℝ)) ^ ((1 : ℝ) / 3) ≤ ((q : ℝ) + 5) / 4 := by
  -- Step 1: Real.log 24583 < 10.11 via (exp(1011/1600))^16 > 24583
  have hlog24583 : Real.log (24583 : ℝ) < 1011 / 100 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h16 : Real.exp (1011 / 100 : ℝ) = (Real.exp (1011 / 1600 : ℝ)) ^ (16 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h16]
    have hstep : (188113 : ℝ) / 100000 ≤ Real.exp (1011 / 1600 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (1011 / 1600 : ℝ)) (by norm_num) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    calc (24583 : ℝ) < ((188113 : ℝ) / 100000) ^ (16 : ℕ) := by norm_num
      _ ≤ (Real.exp (1011 / 1600 : ℝ)) ^ (16 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hstep 16
  -- Step 2: Linear upper bound Real.log q ≤ Real.log 24583 + (q / 24583 - 1)
  have hq' : (24583 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_ub : Real.log (q : ℝ) ≤ 1011 / 100 + ((q : ℝ) / 24583 - 1) := by
    have h1 : Real.log ((q : ℝ) / 24583) ≤ (q : ℝ) / 24583 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (ne_of_gt hqpos) (by norm_num)] at h1
    linarith
  have hlin : 608 * Real.log (q : ℝ) ≤ ((q : ℝ) + 5) / 4 := by linarith
  refine ⟨hlin, ?_⟩
  -- Step 3: Cube-root bound follows from 208 * q * log q ≤ ((q + 5) / 4) ^ 3
  have hcube : 208 * (q : ℝ) * Real.log (q : ℝ) ≤ (((q : ℝ) + 5) / 4) ^ (3 : ℕ) := by
    have hlog_pos : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    have h1 : 208 * Real.log (q : ℝ) ≤ ((q : ℝ) + 5) / 4 := by linarith
    have h2 : (q : ℝ) ≤ (((q : ℝ) + 5) / 4) ^ (2 : ℕ) := by nlinarith
    have h3 : 208 * (q : ℝ) * Real.log (q : ℝ) = (q : ℝ) * (208 * Real.log (q : ℝ)) := by ring
    rw [h3]
    calc (q : ℝ) * (208 * Real.log (q : ℝ))
        ≤ (((q : ℝ) + 5) / 4) ^ (2 : ℕ) * (((q : ℝ) + 5) / 4) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (((q : ℝ) + 5) / 4) ^ (3 : ℕ) := by ring
  have hnonneg : 0 ≤ ((q : ℝ) + 5) / 4 := by linarith
  calc (208 * (q : ℝ) * Real.log (q : ℝ)) ^ ((1 : ℝ) / 3)
      ≤ ((((q : ℝ) + 5) / 4) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    _ = ((q : ℝ) + 5) / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
        norm_num

/-! ### Proposition 1: Small-Field Elliptic Maximum Length (Conditional only on (HR3)) -/

/-- **Proposition 1 (Small-Field Elliptic Maximum Length; Conditional only on (HR3)).**
For any odd `q ≥ 289`, any finite abelian group `G` of order `N` in the Hasse interval
`[q + 1 - 2√q, q + 1 + 2√q]` with `|G[2]| ≤ 4`, and any `M` satisfying the Waterhouse
maximum-even-order bounds (`Even N → N ≤ 2M` and `q + 1 + 2√q - 2 ≤ 2M`), if
`3 ≤ k ≤ (q + 1 - 2√q) / 10` and `A ⊆ G` avoids some target `t ∉ Σ_k(A)`, then `|A| ≤ M`. -/
theorem small_field_elliptic_maximum {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hHR3 : HypothesisHR3.{u})
    {q k M : ℕ} (hq : 289 ≤ q)
    (h2tor : Nat.card (twoTorsion G) ≤ 4)
    (hHasseLo₀ : q + 1 - Nat.sqrt (4 * q) ≤ Fintype.card G)
    (hHasseHi₀ : Fintype.card G ≤ q + 1 + Nat.sqrt (4 * q))
    (hMeven : Even (Fintype.card G) → Fintype.card G ≤ 2 * M)
    (hMlo : q + 1 + 2 * Nat.sqrt q - 2 ≤ 2 * M)
    (hk3 : 3 ≤ k) (hkhi : k ≤ (q + 1 - Nat.sqrt (4 * q)) / 10)
    (A : Finset G) (t : G) (havoid : t ∉ restrictedSumset A k) :
    A.card ≤ M := by
  have hHasseHi : Fintype.card G ≤ q + 2 + 2 * Nat.sqrt q :=
    hHasseHi₀.trans (by have := sqrt_four_mul_le q; omega)
  have hHasseLo : q - 2 * Nat.sqrt q ≤ Fintype.card G :=
    le_trans (by have := sqrt_four_mul_le q; omega) hHasseLo₀
  classical
  have h289 := threshold_289_ineqs hq hHasseLo₀
  have hN256 : 256 ≤ Fintype.card G := h289.1
  have hkN : 10 * k ≤ Fintype.card G := by omega
  by_contra hbig
  have hAge : M + 1 ≤ A.card := by omega
  -- Helper: given S₀ ⊆ A of size k - 3 such that Σ_3(A \ S₀) = univ, derive contradiction!
  have hcontra_of_cover : ∀ S₀ : Finset G, S₀ ⊆ A → S₀.card = k - 3 →
      restrictedTripleSums (A \ S₀) = Set.univ → False := by
    intro S₀ hS₀sub hS₀card hcov
    have hmem : t - ∑ x ∈ S₀, x ∈ restrictedTripleSums (A \ S₀) := by rw [hcov]; trivial
    obtain ⟨T, hTsub, hTcard, hTsum⟩ := hmem
    have hdisj : Disjoint S₀ T := Finset.disjoint_left.mpr fun x hxS hxT =>
      (Finset.mem_sdiff.mp (hTsub hxT)).2 hxS
    apply havoid
    refine ⟨S₀ ∪ T, Finset.union_subset hS₀sub (hTsub.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hS₀card, hTcard]; omega
    · rw [Finset.sum_union hdisj, hTsum]; abel
  by_cases hNeven : Even (Fintype.card G)
  · -- Case 2: N is even, so N ≤ 2M, hence |A| ≥ N / 2 + 1
    have hNle : Fintype.card G ≤ 2 * M := hMeven hNeven
    have hAgeN : Fintype.card G / 2 + 1 ≤ A.card := by omega
    by_cases hk_eq3 : k = 3
    · subst hk_eq3
      have hHR := hHR3 G h2tor A
        (by
          have h1 : (Fintype.card G : ℝ) / 2 < (A.card : ℝ) := by
            have : Fintype.card G < 2 * A.card := by omega
            have : (Fintype.card G : ℝ) < 2 * (A.card : ℝ) := by exact_mod_cast this
            linarith
          have : (256 : ℝ) ≤ Fintype.card G := by exact_mod_cast hN256
          linarith)
        (by omega)
      have hcov : restrictedTripleSums A = Set.univ :=
        hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half (by omega))
      exact havoid (by rw [restrictedSumset_three_eq, hcov]; trivial)
    · -- k ≥ 4
      by_cases hnear : ∃ (H : AddSubgroup G) (a : G), H.index = 2 ∧
          (A.filter (fun x => x - a ∉ H)).card ≤ k - 3
      · -- Near-coset branch with parity choice s₀ ∈ {r - 1, r}
        obtain ⟨H, a, hidx, hr_le⟩ := hnear
        -- Translate A by -a and t by -k • a
        let A' := A.image (· - a)
        let t' := t - k • a
        have havoid' : t' ∉ restrictedSumset A' k := by
          rwa [← mem_restrictedSumset_translate A k t a]
        have hinj_sub : Function.Injective (fun x : G => x - a) := fun x y h => by
          have := congrArg (· + a) h; simpa using this
        have hA'card : A'.card = A.card := Finset.card_image_of_injective A hinj_sub
        let B := A'.filter (fun x => x ∈ H)
        let C := A'.filter (fun x => x ∉ H)
        have hBC_card : B.card + C.card = A'.card := Finset.card_filter_add_card_filter_not _
        have hC_eq : C.card = (A.filter (fun x => x - a ∉ H)).card := by
          have h1 : C = (A.filter (fun x => x - a ∉ H)).image (· - a) := by
            ext y
            simp only [C, A', Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
            · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
          rw [h1, Finset.card_image_of_injective _ hinj_sub]
        let r := C.card
        have hr_le' : r ≤ k - 3 := by dsimp [r]; rw [hC_eq]; exact hr_le
        have hHcard : 2 * Nat.card H = Fintype.card G := by
          have hmul := H.index_mul_card
          rw [hidx, Nat.card_eq_fintype_card (α := G)] at hmul
          exact hmul
        have hB_le_H : B.card ≤ Nat.card H := by
          have hinjB : Function.Injective (fun x : B => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : H)) :=
            fun x y hxy => Subtype.ext (congrArg (fun z : H => z.1) hxy)
          have hle := Fintype.card_le_of_injective _ hinjB
          rw [Fintype.card_coe, ← Nat.card_eq_fintype_card (α := H)] at hle
          exact hle
        have hr_pos : 1 ≤ r := by omega
        -- Choose s₀ ∈ {r - 1, r} with parity matching whether t' ∈ H:
        let s₀ : ℕ := if t' ∈ H then 2 * (r / 2) else 2 * ((r - 1) / 2) + 1
        have hs₀_le_r : s₀ ≤ r := by dsimp [s₀]; split <;> omega
        have hr_sub_s₀ : r - s₀ ≤ 1 := by dsimp [s₀]; split <;> omega
        have hs₀_le_k3 : s₀ ≤ k - 3 := le_trans hs₀_le_r hr_le'
        -- Select s₀ elements from C and (k - 3 - s₀) elements from B:
        obtain ⟨S_C, hSCsub, hSCcard⟩ := Finset.exists_subset_card_eq hs₀_le_r
        have hB_enough : k - 3 - s₀ ≤ B.card := by omega
        obtain ⟨S_B, hSBsub, hSBcard⟩ := Finset.exists_subset_card_eq hB_enough
        have hSC_disj_SB : Disjoint S_C S_B := Finset.disjoint_left.mpr fun x hxC hxB =>
          (Finset.mem_filter.mp (hSCsub hxC)).2 (Finset.mem_filter.mp (hSBsub hxB)).2
        -- Check that t' - (∑ S_C + ∑ S_B) ∈ H!
        have hsum_SC_parity : (Even s₀ → ∑ x ∈ S_C, x ∈ H) ∧ (Odd s₀ → ∑ x ∈ S_C, x ∉ H) := by
          have hgen : ∀ (n : ℕ) (S : Finset G), S.card = n → (∀ x ∈ S, x ∉ H) →
              (Even n → ∑ x ∈ S, x ∈ H) ∧ (Odd n → ∑ x ∈ S, x ∉ H) := by
            intro n
            induction n with
            | zero =>
              intro S hSc _
              rw [Finset.card_eq_zero.mp hSc]
              exact ⟨fun _ => by simp, fun h => by obtain ⟨m, hm⟩ := h; omega⟩
            | succ n ih =>
              intro S hSc hSnot
              obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
              have hcard_e : (S.erase x).card = n := by rw [Finset.card_erase_of_mem hxS]; omega
              have hnot_e : ∀ y ∈ S.erase x, y ∉ H := fun y hy => hSnot y (Finset.mem_of_mem_erase hy)
              have ⟨ihe, iho⟩ := ih (S.erase x) hcard_e hnot_e
              rw [← Finset.add_sum_erase S (fun x => x) hxS]
              constructor
              · intro heven
                have hodd_n : Odd n := by obtain ⟨m, hm⟩ := heven; exact ⟨m - 1, by omega⟩
                have h1 : x ∉ H := hSnot x hxS
                have h2 : ∑ y ∈ S.erase x, y ∉ H := iho hodd_n
                have hneg : -x ∉ H := fun h => h1 (by simpa using H.neg_mem h)
                have hsub := sub_mem_of_notMem_index_two hidx hneg h2
                simpa [sub_neg_eq_add, add_comm] using hsub
              · intro hodd
                have heven_n : Even n := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
                have h2 : ∑ y ∈ S.erase x, y ∈ H := ihe heven_n
                intro hmem
                have : x = (x + ∑ y ∈ S.erase x, y) - ∑ y ∈ S.erase x, y := by abel
                exact hSnot x hxS (this ▸ H.sub_mem hmem h2)
          exact hgen s₀ S_C hSCcard (fun x hx => (Finset.mem_filter.mp (hSCsub hx)).2)
        have hsum_SB_mem : ∑ x ∈ S_B, x ∈ H := H.sum_mem fun x hx => (Finset.mem_filter.mp (hSBsub hx)).2
        have htarget_H : t' - (∑ x ∈ S_C, x + ∑ x ∈ S_B, x) ∈ H := by
          have hrewrite : t' - (∑ x ∈ S_C, x + ∑ x ∈ S_B, x) = (t' - ∑ x ∈ S_C, x) - ∑ x ∈ S_B, x := by abel
          rw [hrewrite]
          apply H.sub_mem _ hsum_SB_mem
          by_cases htH : t' ∈ H
          · have hev : Even s₀ := by dsimp [s₀]; rw [ite_eq_left htH]; exact ⟨r / 2, by omega⟩
            exact H.sub_mem htH (hsum_SC_parity.1 hev)
          · have hodd_s0 : Odd s₀ := by dsimp [s₀]; rw [ite_eq_right htH]; exact ⟨(r - 1) / 2, by omega⟩
            exact sub_mem_of_notMem_index_two hidx (hsum_SC_parity.2 hodd_s0) htH
        -- Apply HR3 inside H to B' := (B \ S_B) lifted to H!
        let B' := B \ S_B
        have hB'card : B'.card = B.card - (k - 3 - s₀) := by
          rw [Finset.card_sdiff_of_subset hSBsub, hSBcard]
        have hB'_ge : 2 * B'.card > Fintype.card H := by
          rw [← Nat.card_eq_fintype_card (α := H)]; omega
        let B'_H : Finset H := B'.attach.image (fun x => ⟨x.1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).2⟩)
        have hB'H_card : B'_H.card = B'.card := by
          dsimp [B'_H]
          rw [Finset.card_image_of_injective B'.attach
            (fun x y h => Subtype.ext (congrArg (fun z : H => z.1) h)), Finset.card_attach]
        have hHR := hHR3 H (le_trans (twoTorsion_subgroup_card_le H) h2tor) B'_H
          (by
            rw [hB'H_card]
            have h1 : Fintype.card H < 2 * B'.card := hB'_ge
            have h2 : (Fintype.card H : ℝ) < 2 * (B'.card : ℝ) := by exact_mod_cast h1
            have h3 : (0 : ℝ) ≤ (Fintype.card H : ℝ) := by positivity
            linarith)
          (by rw [hB'H_card]; omega)
        have hcovH : restrictedTripleSums B'_H = Set.univ :=
          hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half (by rw [hB'H_card]; exact hB'_ge))
        let tgtH : H := ⟨t' - (∑ x ∈ S_C, x + ∑ x ∈ S_B, x), htarget_H⟩
        obtain ⟨T_H, hTHsub, hTHcard, hTHsum⟩ := show tgtH ∈ restrictedTripleSums B'_H by rw [hcovH]; trivial
        let T := T_H.image Subtype.val
        have hTcard : T.card = 3 := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, hTHcard]
        have hTsub : T ⊆ B' := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (hTHsub hy)
          have : z.1 = y.1 := congrArg Subtype.val hz
          rw [← this]; exact z.2
        have hTsum : ∑ x ∈ T, x = t' - (∑ x ∈ S_C, x + ∑ x ∈ S_B, x) := by
          rw [Finset.sum_image (fun x _ y _ h => Subtype.val_injective h)]
          simpa using congrArg (fun z : H => z.1) hTHsum
        have hdisj_T_SC : Disjoint T S_C := Finset.disjoint_left.mpr fun x hxT hxC =>
          (Finset.mem_filter.mp (hSCsub hxC)).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTsub hxT)).1).2
        have hdisj_T_SB : Disjoint T S_B := Finset.disjoint_left.mpr fun x hxT hxB =>
          (Finset.mem_sdiff.mp (hTsub hxT)).2 hxB
        apply havoid'
        refine ⟨(S_C ∪ S_B) ∪ T, ?_, ?_, ?_⟩
        · exact Finset.union_subset
            (Finset.union_subset (hSCsub.trans (Finset.filter_subset _ _))
              (hSBsub.trans (Finset.filter_subset _ _)))
            (hTsub.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))
        · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_T_SC.symm, hdisj_T_SB.symm⟩),
            Finset.card_union_of_disjoint hSC_disj_SB, hSCcard, hSBcard, hTcard]
          omega
        · rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_T_SC.symm, hdisj_T_SB.symm⟩),
            Finset.sum_union hSC_disj_SB, hTsum]
          abel
      · -- No index-two coset satisfies |A \ (a + H)| ≤ k - 3: delete any (k - 3)-subset S₀
        push Not at hnear
        obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq (by omega : k - 3 ≤ A.card)
        have hnotcoset : ¬ InIndexTwoCoset (A \ S₀) := by
          rintro ⟨H, a, hidx, hmem⟩
          have hsub : A.filter (fun x => x - a ∉ H) ⊆ S₀ := by
            intro x hx
            have ⟨hxA, hxnot⟩ := Finset.mem_filter.mp hx
            by_contra hxnotS
            exact hxnot (hmem x (Finset.mem_sdiff.mpr ⟨hxA, hxnotS⟩))
          have hle := (Finset.card_le_card hsub).trans (le_of_eq hS₀card)
          exact not_le_of_gt (hnear H a hidx) hle
        have hleft_card : (A \ S₀).card = A.card - (k - 3) := by
          rw [Finset.card_sdiff_of_subset hS₀sub, hS₀card]
        have hHR := hHR3 G h2tor (A \ S₀)
          (by
            rw [hleft_card]
            have h1 : 2 * Fintype.card G < 5 * (A.card - (k - 3)) := by omega
            have h2 : (2 : ℝ) * (Fintype.card G : ℝ) < 5 * ((A.card - (k - 3) : ℕ) : ℝ) := by exact_mod_cast h1
            linarith)
          (by rw [hleft_card]; omega)
        exact hcontra_of_cover S₀ hS₀sub hS₀card (hHR.resolve_right hnotcoset)
  · -- Case 1: N is odd, so N ≤ 2M + 3, hence |A| ≥ (N - 1) / 2
    have hNodd : Odd (Fintype.card G) := Nat.not_even_iff_odd.mp hNeven
    have hNle : Fintype.card G ≤ 2 * M + 3 := by omega
    obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq (by omega : k - 3 ≤ A.card)
    have hleft_card : (A \ S₀).card = A.card - (k - 3) := by
      rw [Finset.card_sdiff_of_subset hS₀sub, hS₀card]
    have hHR := hHR3 G h2tor (A \ S₀)
      (by
        rw [hleft_card]
        have h1 : 2 * Fintype.card G < 5 * (A.card - (k - 3)) := by omega
        have h2 : (2 : ℝ) * (Fintype.card G : ℝ) < 5 * ((A.card - (k - 3) : ℕ) : ℝ) := by exact_mod_cast h1
        linarith)
      (by rw [hleft_card]; omega)
    exact hcontra_of_cover S₀ hS₀sub hS₀card
      (hHR.resolve_right (not_inIndexTwoCoset_of_odd_card hNodd _))

/-! ### Proposition 2: Smooth Elliptic Inverse-Sum Criterion at `q ≥ 3415` -/

/-- **Proposition 2 (Smooth Elliptic Inverse-Sum Criterion at `q ≥ 3415`; Conditional on (HR3) and (HR-Odd)).**
For odd `q ≥ 3415` (with the finite-range near-coset coupling verified for group orders `N < 4200` and
proved in Lean for all `N ≥ 4200`), any subset `A` of a finite abelian group `G`
in the Hasse interval with `|G[2]| ≤ 4`, `|A| ≥ (q + 7) / 2`, and `3 ≤ j ≤ |A| / 2` satisfies
`t ∉ Σ_j(A) ↔ IsIndexTwoCosetAvoiding A j t`. -/
theorem smooth_elliptic_inverse_sum {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hHR3 : HypothesisHR3.{u}) (hHROdd : HypothesisHROdd.{u})
    (hKB : CitedKaasBuhrmanBinomialMedian)
    {q j : ℕ} (hodd : Odd q) (hq : 3415 ≤ q)
    (h2tor : Nat.card (twoTorsion G) ≤ 4)
    (hHasseLo₀ : q + 1 - Nat.sqrt (4 * q) ≤ Fintype.card G)
    (hHasseHi₀ : Fintype.card G ≤ q + 1 + Nat.sqrt (4 * q))
    (hNearCosetFinite : Fintype.card G < 4200 →
      ∀ (a b : ℕ), (q + 7) / 2 ≤ a → a ≤ Fintype.card G / 2 + 6 * Fintype.card G / 100 →
        a - 6 * Fintype.card G / 100 ≤ b → b ≤ Fintype.card G / 2 →
        let m' := b - a / 2 + 3
        let L' := (b - max (Fintype.card G / 4) 102 - 1) / 3
        2 * ((Fintype.card G / 2 : ℕ) : ℝ) * (1 - ((m' : ℝ) / ((b : ℝ) + 1)) ^ 3) ^ L' < 1)
    (A : Finset G) (hA : (q + 7) / 2 ≤ A.card)
    (hj3 : 3 ≤ j) (hjhalf : j ≤ A.card / 2) (t : G) :
    t ∉ restrictedSumset A j ↔ IsIndexTwoCosetAvoiding A j t := by
  have hHasseHi : Fintype.card G ≤ q + 2 + 2 * Nat.sqrt q :=
    hHasseHi₀.trans (by have := sqrt_four_mul_le q; omega)
  have hHasseLo : q - 2 * Nat.sqrt q ≤ Fintype.card G :=
    le_trans (by have := sqrt_four_mul_le q; omega) hHasseLo₀
  have hN3300 : 3300 ≤ Fintype.card G := (hasse_lo_ge_3300 hq).trans hHasseLo₀
  classical
  constructor
  · intro havoid
    have h58 : 58 ≤ Nat.sqrt q := Nat.le_sqrt'.mpr (by omega)
    have hsq : (Nat.sqrt q) ^ 2 ≤ q := Nat.sqrt_le' q
    have hN3300 : 3300 ≤ Fintype.card G := by
      have : 3300 + 2 * Nat.sqrt q ≤ q + 1 := by nlinarith
      omega
    by_cases hNeven : Even (Fintype.card G)
    · -- Case 2: N is even
      let N := Fintype.card G
      let D := 6 * N / 100
      by_cases hnear : ∃ (H : AddSubgroup G) (a : G), H.index = 2 ∧
          A.card - D ≤ (A.filter (fun x => x - a ∈ H)).card
      · -- Near-coset branch
        obtain ⟨H, a, hidx, hBcard_ge⟩ := hnear
        rw [← isIndexTwoCosetAvoiding_translate A j t a]
        let A' := A.image (· - a)
        let t' := t - j • a
        have havoid' : t' ∉ restrictedSumset A' j := by
          rwa [← mem_restrictedSumset_translate A j t a]
        have hinj_sub : Function.Injective (fun x : G => x - a) := fun x y h => by
          have := congrArg (· + a) h; simpa using this
        have hA'card : A'.card = A.card := Finset.card_image_of_injective A hinj_sub
        let B := A'.filter (fun x => x ∈ H)
        have hBcard_eq : B.card = (A.filter (fun x => x - a ∈ H)).card := by
          have h1 : B = (A.filter (fun x => x - a ∈ H)).image (· - a) := by
            ext y
            simp only [B, A', Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
            · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
          rw [h1, Finset.card_image_of_injective _ hinj_sub]
        have hHcard : 2 * Fintype.card H = N := by
          have hmul := H.index_mul_card
          rw [hidx, Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := H)] at hmul
          exact hmul
        have hB_le_H : B.card ≤ Fintype.card H := by
          have hinjB : Function.Injective (fun x : B => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : H)) :=
            fun x y hxy => Subtype.ext (congrArg (fun z : H => z.1) hxy)
          have hle := Fintype.card_le_of_injective _ hinjB
          simpa using hle
        have hA_le_HD : A.card ≤ Fintype.card H + D := by omega
        -- Basic lower bound on B.card: B.card ≥ 0.42 * N
        have hB_ge_42 : 42 * N ≤ 100 * B.card := by
          have h1 : 100 * (q + 7) / 2 ≥ 50 * q + 350 := by omega
          have h2 : 42 * (q + 1 + 2 * Nat.sqrt q) + 6 * (q + 1 + 2 * Nat.sqrt q) ≤ 50 * q + 300 := by
            nlinarith
          have h3 : 2 * ((q + 7) / 2) = q + 7 := by obtain ⟨m, hm⟩ := hodd; omega
          omega
        -- Lift B to B_H : Finset H and extract L' disjoint triples in H for every u ∈ H
        let B_H : Finset H := B.attach.image (fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
        have hBH_card : B_H.card = B.card := by
          dsimp [B_H]
          rw [Finset.card_image_of_injective B.attach
            (fun x y h => Subtype.ext (congrArg (fun z : H => z.1) h)), Finset.card_attach]
        let M_H := max (Fintype.card H / 2) 102
        let L' := (B.card - M_H - 1) / 3
        have htriples : ∀ u : H, ∃ T : Fin L' → Finset H,
            (∀ l, T l ⊆ B_H ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = u) ∧
            Pairwise fun i l => Disjoint (T i) (T l) := by
          intro u
          apply exists_disjoint_triples_of_dense_cover B_H M_H L' u
          · intro i hi
            rw [hBH_card]
            dsimp [L', M_H] at hi ⊢
            omega
          · intro S _ hScard
            have hgt : Fintype.card H < 2 * S.card := by dsimp [M_H] at hScard; omega
            have hHR := hHR3 H (le_trans (twoTorsion_subgroup_card_le H) h2tor) S
              (by
                have h1 : (Fintype.card H : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast hgt
                have h2 : (0 : ℝ) ≤ (Fintype.card H : ℝ) := by positivity
                linarith)
              (by dsimp [M_H] at hScard; omega)
            rw [hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half hgt)]
            trivial
        -- Apply Lemma 2 (ratio branch) in H with m' = B.card - A.card / 2 + 3
        let m' := B.card - A.card / 2 + 3
        have hm'_pos : 0 < m' := by dsimp [m']; omega
        have hm'_le : m' ≤ B_H.card := by rw [hBH_card]; dsimp [m']; omega
        let p'val : ℝ := (m' : ℝ) / ((B_H.card : ℝ) + 1)
        have hp'0 : 0 ≤ p'val := by positivity
        have hp'1 : p'val ≤ 1 := by
          dsimp [p'val]
          rw [div_le_one (by positivity)]
          have : (m' : ℝ) ≤ (B_H.card : ℝ) := by exact_mod_cast hm'_le
          linarith
        let p' : unitInterval := ⟨p'val, hp'0, hp'1⟩
        have hbound_H : 2 * (Fintype.card H : ℝ) * (1 - (p' : ℝ) ^ 3) ^ L' < 1 := by
          by_cases hN4200 : N < 4200
          · have hfin := hNearCosetFinite hN4200 A.card B.card hA (by omega)
              (by omega) (by omega)
            have hHdiv : Fintype.card H = Fintype.card G / 2 := by dsimp [N] at hHcard; omega
            have hH4 : Fintype.card G / 2 / 2 = Fintype.card G / 4 := by omega
            simpa only [p', p'val, hBH_card, L', M_H, m', hHdiv, hH4] using hfin
          · -- Tail N ≥ 4200: p' ≥ 1/3, L' ≥ 233 + (N - 4200)/18, use exp_bound_26_27_233!
            have hN_ge : 4200 ≤ N := by omega
            have hp'_ge : (1 : ℝ) / 3 ≤ (p' : ℝ) := by
              change (1 : ℝ) / 3 ≤ (m' : ℝ) / ((B_H.card : ℝ) + 1)
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              have h1 : B_H.card + 1 ≤ 3 * m' := by rw [hBH_card]; dsimp [m']; omega
              have h2 : ((B_H.card + 1 : ℕ) : ℝ) ≤ (3 * m' : ℕ) := by exact_mod_cast h1
              push_cast at h2
              linarith
            have h1mp : 1 - (p' : ℝ) ^ 3 ≤ 26 / 27 := by
              have h3 : ((1 : ℝ) / 3) ^ 3 ≤ (p' : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp'_ge 3
              linarith
            have hL'_ge : 233 + (N - 4200) / 18 ≤ L' := by
              dsimp [L', M_H]
              have hM_eq : max (Fintype.card H / 2) 102 = Fintype.card H / 2 := by
                rw [max_eq_left (by omega)]
              rw [hM_eq]
              omega
            let k := (N - 4200) / 18
            have hN_le : N ≤ 4218 + 18 * k := by dsimp [k]; omega
            have hexp := exp_bound_26_27_233 k
            have hnat : N * 26 ^ L' < 27 ^ L' := by
              have hpow : 26 ^ L' * 27 ^ (233 + k) ≤ 26 ^ (233 + k) * 27 ^ L' := by
                obtain ⟨d, hd⟩ : ∃ d, L' = (233 + k) + d := ⟨L' - (233 + k), by omega⟩
                have h26 : 26 ^ d ≤ 27 ^ d := Nat.pow_le_pow_left (by decide) d
                calc 26 ^ L' * 27 ^ (233 + k)
                    = 26 ^ (233 + k) * 27 ^ (233 + k) * 26 ^ d := by rw [hd, pow_add]; ring
                  _ ≤ 26 ^ (233 + k) * 27 ^ (233 + k) * 27 ^ d := Nat.mul_le_mul_left _ h26
                  _ = 26 ^ (233 + k) * 27 ^ L' := by rw [hd, pow_add]; ring
              have h1 : N * 26 ^ L' * 27 ^ (233 + k) ≤ (4218 + 18 * k) * 26 ^ (233 + k) * 27 ^ L' := by
                calc N * 26 ^ L' * 27 ^ (233 + k)
                    ≤ (4218 + 18 * k) * 26 ^ L' * 27 ^ (233 + k) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN_le)
                  _ = (4218 + 18 * k) * (26 ^ L' * 27 ^ (233 + k)) := by ring
                  _ ≤ (4218 + 18 * k) * (26 ^ (233 + k) * 27 ^ L') := Nat.mul_le_mul_left _ hpow
                  _ = (4218 + 18 * k) * 26 ^ (233 + k) * 27 ^ L' := by ring
              have h2 : (4218 + 18 * k) * 26 ^ (233 + k) * 27 ^ L' < 27 ^ (233 + k) * 27 ^ L' :=
                Nat.mul_lt_mul_of_pos_right hexp (by positivity)
              exact Nat.lt_of_mul_lt_mul_right (by
                calc N * 26 ^ L' * 27 ^ (233 + k) < 27 ^ (233 + k) * 27 ^ L' := lt_of_le_of_lt h1 h2
                  _ = 27 ^ L' * 27 ^ (233 + k) := by ring)
            have h2H : 2 * (Fintype.card H : ℝ) = (N : ℝ) := by exact_mod_cast hHcard
            calc 2 * (Fintype.card H : ℝ) * (1 - (p' : ℝ) ^ 3) ^ L'
                ≤ (N : ℝ) * ((26 : ℝ) / 27) ^ L' := by
                  rw [h2H]
                  apply mul_le_mul_of_nonneg_left
                  · exact pow_le_pow_left₀ (by have : (p' : ℝ) ^ 3 ≤ 1 := pow_le_one₀ p'.2.1 p'.2.2; linarith) h1mp L'
                  · positivity
              _ < 1 := by
                  have hpos : (0 : ℝ) < (27 : ℝ) ^ L' := by positivity
                  have hr : (N : ℝ) * (26 : ℝ) ^ L' < (27 : ℝ) ^ L' := by exact_mod_cast hnat
                  rw [div_pow, mul_div_assoc', div_lt_one hpos]
                  exact hr
        obtain ⟨R_H, hRHsub, hRHcard, hRHcov⟩ :=
          exists_exactSize_triple_cover_ratio hKB B_H hm'_pos hm'_le p' rfl htriples hbound_H
        have hleft_BH : j - 3 ≤ (B_H \ R_H).card := by
          rw [Finset.card_sdiff_of_subset hRHsub, hBH_card, hRHcard]; dsimp [m']; omega
        -- First show t' ∉ H:
        have ht'_notH : t' ∉ H := by
          intro htH
          obtain ⟨V_H, hVHsub, hVHcard, hVHsum⟩ :=
            exists_restricted_sum_of_triple_cover B_H R_H hRHsub hj3 hleft_BH hRHcov ⟨t', htH⟩
          apply havoid'
          refine ⟨V_H.image Subtype.val, ?_, ?_, ?_⟩
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (hVHsub hy)
            have : z.1 = y.1 := congrArg Subtype.val hz
            rw [← this]; exact (Finset.mem_filter.mp z.2).1
          · rw [Finset.card_image_of_injective _ Subtype.val_injective, hVHcard]
          · rw [Finset.sum_image (fun x _ y _ h => Subtype.val_injective h)]
            simpa using congrArg (fun z : H => z.1) hVHsum
        -- Next show A' ⊆ H:
        have hA'_subH : ∀ x ∈ A', x ∈ H := by
          intro x₀ hx₀
          by_contra hx₀notH
          have htx_H : t' - x₀ ∈ H := sub_mem_of_notMem_index_two hidx hx₀notH ht'_notH
          by_cases hj4 : 4 ≤ j
          · -- j ≥ 4: pick x₀ and (j - 4) elements of B_H \ R_H plus a triple in R_H
            have hleft4 : (j - 1) - 3 ≤ (B_H \ R_H).card := by omega
            obtain ⟨V_H, hVHsub, hVHcard, hVHsum⟩ :=
              exists_restricted_sum_of_triple_cover B_H R_H hRHsub (by omega : 3 ≤ j - 1)
                hleft4 hRHcov ⟨t' - x₀, htx_H⟩
            let V := V_H.image Subtype.val
            have hx₀notV : x₀ ∉ V := by
              intro hmem
              obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
              exact hx₀notH (hy ▸ y.2)
            apply havoid'
            refine ⟨insert x₀ V, ?_, ?_, ?_⟩
            · refine Finset.insert_subset hx₀ ?_
              intro x hx
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (hVHsub hy)
              have : z.1 = y.1 := congrArg Subtype.val hz
              rw [← this]; exact (Finset.mem_filter.mp z.2).1
            · rw [Finset.card_insert_of_notMem hx₀notV,
                Finset.card_image_of_injective _ Subtype.val_injective, hVHcard]
              omega
            · rw [Finset.sum_insert hx₀notV,
                Finset.sum_image (fun x _ y _ h => Subtype.val_injective h)]
              have hval : ∑ y ∈ V_H, (y : G) = t' - x₀ := by
                simpa using congrArg (fun z : H => z.1) hVHsum
              rw [hval]; abel
          · -- j = 3: pigeonhole 2|B| - |H| > 4 ≥ |H[2]| gives distinct b₁, b₂ ∈ B with b₁ + b₂ = t' - x₀
            have hj_eq3 : j = 3 := by omega
            let tgt : H := ⟨t' - x₀, htx_H⟩
            let B_shift : Finset H := B_H.image (fun b => tgt - b)
            have hinj_shift : Function.Injective (fun b : H => tgt - b) := fun x y h => by
              have := congrArg (tgt - ·) h; simpa using this
            have hinter_card : 4 < (B_H ∩ B_shift).card := by
              have hu := Finset.card_union_add_card_inter B_H B_shift
              have hle : (B_H ∪ B_shift).card ≤ Fintype.card H := Finset.card_le_univ _
              have hs : B_shift.card = B_H.card := Finset.card_image_of_injective _ hinj_shift
              omega
            -- Elements b ∈ B_H ∩ B_shift with b = tgt - b (i.e. 2b = tgt) have cardinality ≤ |H[2]| ≤ 4
            let bad := (B_H ∩ B_shift).filter (fun b => b + b = tgt)
            have hbad_le : bad.card ≤ 4 := by
              by_cases hemp : bad = ∅
              · simp [hemp]
              · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
                have hb₀_eq : b₀ + b₀ = tgt := (Finset.mem_filter.mp hb₀).2
                let f : bad → twoTorsion H := fun b =>
                  ⟨b.1 - b₀, by
                    have hb_eq : b.1 + b.1 = tgt := (Finset.mem_filter.mp b.2).2
                    change (b.1 - b₀) + (b.1 - b₀) = 0
                    have : (b.1 - b₀) + (b.1 - b₀) = (b.1 + b.1) - (b₀ + b₀) := by abel
                    rw [this, hb_eq, hb₀_eq, sub_self]⟩
                have hinj_f : Function.Injective f := fun x y h => by
                  have hval : x.1 - b₀ = y.1 - b₀ := congrArg Subtype.val h
                  exact Subtype.ext (by have := congrArg (· + b₀) hval; simpa using this)
                have hle := Nat.card_le_card_of_injective f hinj_f
                rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
                exact hle.trans (le_trans (twoTorsion_subgroup_card_le H) h2tor)
            have hex_good : ∃ b₁ ∈ B_H ∩ B_shift, b₁ + b₁ ≠ tgt := by
              by_contra hall
              push Not at hall
              have heq : bad = B_H ∩ B_shift := Finset.filter_true_of_mem hall
              have := congrArg Finset.card heq
              omega
            obtain ⟨b₁, hb₁, hb₁_ne⟩ := hex_good
            have hb₁_B : b₁ ∈ B_H := (Finset.mem_inter.mp hb₁).1
            have hb₁_sh : b₁ ∈ B_shift := (Finset.mem_inter.mp hb₁).2
            obtain ⟨b₂, hb₂_B, hb₂_eq⟩ := Finset.mem_image.mp hb₁_sh
            have hb12 : b₁ ≠ b₂ := by
              intro h; subst h; apply hb₁_ne
              have := congrArg (· + b₁) hb₂_eq; simpa using this.symm
            have hsum_b : (b₁ : G) + (b₂ : G) = t' - x₀ := by
              have h1 : b₁ + b₂ = tgt := by
                have := congrArg (· + b₂) hb₂_eq; simpa using this.symm
              exact congrArg Subtype.val h1
            have hb1_A' : (b₁ : G) ∈ A' := by
              obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hb₁_B
              have : z.1 = b₁.1 := congrArg Subtype.val hz
              rw [← this]; exact (Finset.mem_filter.mp z.2).1
            have hb2_A' : (b₂ : G) ∈ A' := by
              obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hb₂_B
              have : z.1 = b₂.1 := congrArg Subtype.val hz
              rw [← this]; exact (Finset.mem_filter.mp z.2).1
            have hx0_ne1 : x₀ ≠ (b₁ : G) := fun h => hx₀notH (h ▸ b₁.2)
            have hx0_ne2 : x₀ ≠ (b₂ : G) := fun h => hx₀notH (h ▸ b₂.2)
            have hb12_val : (b₁ : G) ≠ (b₂ : G) := fun h => hb12 (Subtype.ext h)
            apply havoid'
            refine ⟨{x₀, (b₁ : G), (b₂ : G)}, ?_, ?_, ?_⟩
            · intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            · rw [hj_eq3, Finset.card_insert_of_notMem (by simp [hx0_ne1, hx0_ne2]),
                Finset.card_insert_of_notMem (by simp [hb12_val]), Finset.card_singleton]
            · rw [Finset.sum_insert (by simp [hx0_ne1, hx0_ne2]),
                Finset.sum_insert (by simp [hb12_val]), Finset.sum_singleton, hsum_b]
              abel
        exact ⟨H, 0, hidx, fun x hx => by simpa using hA'_subH x hx, by simpa using ht'_notH⟩
      · -- Non-coset branch: extract L = D / 3 disjoint triples and apply Lemma 2 at p = 1/2!
        push Not at hnear
        let L := D / 3
        have htriples : ∀ u : G, ∃ T : Fin L → Finset G,
            (∀ l, T l ⊆ A ∧ (T l).card = 3 ∧ ∑ x ∈ T l, x = u) ∧
            Pairwise fun i l => Disjoint (T i) (T l) := by
          intro u
          apply exists_disjoint_triples_of_dense_cover A (A.card - D - 1) L u
          · intro i hi
            have h1 : 2 * ((q + 7) / 2) = q + 7 := by obtain ⟨m, hm⟩ := hodd; omega
            have h2 : 6 * (q + 1 + 2 * Nat.sqrt q) < 50 * q := by nlinarith
            dsimp [L, D, N] at hi ⊢; omega
          · intro S hSA hScard
            have hnotcoset : ¬ InIndexTwoCoset S := by
              rintro ⟨H, a, hidx, hSmem⟩
              have hsub : S ⊆ A.filter (fun x => x - a ∈ H) := fun x hx =>
                Finset.mem_filter.mpr ⟨hSA hx, hSmem x hx⟩
              have hle := Finset.card_le_card hsub
              have hlt := hnear H a hidx
              omega
            have hS_ge_40 : 2 * N < 5 * S.card := by
              have h1 : 2 * ((q + 7) / 2) = q + 7 := by obtain ⟨m, hm⟩ := hodd; omega
              have h2 : 46 * (q + 1 + 2 * Nat.sqrt q) < 50 * q + 300 := by nlinarith
              omega
            have hHR := hHR3 G h2tor S
              (by
                have : (2 * N : ℝ) < (5 * S.card : ℝ) := by exact_mod_cast hS_ge_40
                dsimp [N] at this; linarith)
              (by omega)
            rw [hHR.resolve_right hnotcoset]
            trivial
        let p_half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
        have hbound := threshold_3415_noncoset_coupling (N := Fintype.card G) hN3300
        obtain ⟨R, hRA, hRcard, hRcov⟩ :=
          exists_exactSize_triple_cover_half A (m := A.card / 2) (L := L) rfl p_half rfl htriples hbound
        have hleft : j - 3 ≤ (A \ R).card := by
          rw [Finset.card_sdiff_of_subset hRA, hRcard]; omega
        obtain ⟨V, hVA, hVcard, hVsum⟩ :=
          exists_restricted_sum_of_triple_cover A R hRA hj3 hleft hRcov t
        exact (havoid ⟨V, hVA, hVcard, hVsum⟩).elim
    · -- Case 1: N is odd
      have hNodd : Odd (Fintype.card G) := Nat.not_even_iff_odd.mp hNeven
      by_cases hj4 : 4 ≤ j
      · have hcov := hHROdd G hNodd (by omega) A
          (by
            have h1 : 2 * ((q + 7) / 2) = q + 7 := by obtain ⟨m, hm⟩ := hodd; omega
            have h2 : Fintype.card G + 3 < 3 * A.card := by nlinarith
            have h3 : (Fintype.card G : ℝ) + 3 < 3 * (A.card : ℝ) := by exact_mod_cast h2
            linarith)
          j hj4 (by omega)
        exact (havoid (by rw [hcov]; trivial)).elim
      · have hj_eq3 : j = 3 := by omega
        subst hj_eq3
        have hHR := hHR3 G h2tor A
          (by
            have h1 : 2 * ((q + 7) / 2) = q + 7 := by obtain ⟨m, hm⟩ := hodd; omega
            have h2 : 2 * Fintype.card G < 5 * A.card := by nlinarith
            have h3 : (2 * Fintype.card G : ℝ) < (5 * A.card : ℝ) := by exact_mod_cast h2
            linarith)
          (by omega)
        have hcov := hHR.resolve_right (not_inIndexTwoCoset_of_odd_card hNodd A)
        exact (havoid (by rw [restrictedSumset_three_eq, hcov]; trivial)).elim
  · exact not_mem_restrictedSumset_of_coset

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
