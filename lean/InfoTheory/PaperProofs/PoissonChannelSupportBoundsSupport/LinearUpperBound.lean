import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic

/-!
# Theorem 5: Linear Upper Bound `N(λ₀, A) ≤ (173/250) A + O_{λ₀}(√A)`

Formalizes the exact rational certification, conformal Möbius geometry, Rolle's theorem
second-derivative zero count, and combined linear upper bound assembly of Theorem 5
(eqs. (29)–(31) and Appendix C):
1. Elementary logarithm series lower bound `2 ∑_{k < N} x^{2k+1}/(2k+1) ≤ log s`.
2. Monotone-coefficient geometric tail upper bound for `κ` and `J_{49/50}`.
3. Machine-checked exact rational certifications (zero `native_decide`):
   - `theorem5_kappa_lt`: `κ < 134 / 125` (`1.072`),
   - `theorem5_combined_lt`: `(1 - 63/100) κ + J_{49/50} / (2 log(490/315)) < 173 / 250` (`0.692`).
4. Displaced disk Möbius map `φ(z) = s z / (s^2 - c^2 + c z)`: maps `0 ↦ 0`, maps
   `∂D(c, s)` to `∂D(0, 1)`, is monotone on `[0, L₀]`, and satisfies `φ(L₀) = 5/8` at
   `c = (12/5) L₀`, `s = (14/5) L₀`.
5. Repeated Rolle's theorem: `n ≥ 2` zeros of a nonpositive `C²` function `f` on `[a, b]`
   produce at least `2n - 4` distinct zeros of `f''` in `(a, b)`.
6. Combined upper-and-lower segment assembly yielding `(173/250) A + O_{λ₀}(√A)`.
-/

open Real MeasureTheory Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Elementary Logarithm Series Lower Bound -/

/-- For `0 < x < 1` and any `N : ℕ`,
    `2 ∑_{k < N} x^{2k+1} / (2k + 1) ≤ log ((1 + x) / (1 - x))`. -/
theorem two_mul_sum_le_log_one_add_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ) ≤
      Real.log ((1 + x) / (1 - x)) := by
  -- Express `log ((1 + x)/(1 - x)) = ∫_0^x 2 / (1 - t^2) dt` via FTC.
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hx0] at ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2, hx1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
      simpa using ha.log h1.ne'
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      simpa using ha.log h2.ne'
    have hsub := hd1.sub hd2
    convert hsub using 1
    have h1' : 1 + t ≠ 0 := h1.ne'
    have h2' : 1 - t ≠ 0 := h2.ne'
    have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  have hcont_rhs : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (uIcc 0 x) := by
    intro t ht
    rw [uIcc_of_le hx0] at ht
    have hne : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
    exact ContinuousAt.continuousWithinAt
      (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hne)
  have hlog_eq : Real.log ((1 + x) / (1 - x)) = ∫ t in (0 : ℝ)..x, 2 / (1 - t ^ 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_rhs.intervalIntegrable (μ := volume))
    rw [hftc, Real.log_div (by linarith) (by linarith)]
    simp [Real.log_one]
  -- Express `2 ∑_{k < N} x^{2k+1} / (2k + 1) = ∫_0^x 2 ∑_{k < N} t^{2k} dt`.
  have hpoly_eq : 2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ) =
      ∫ t in (0 : ℝ)..x, 2 * ∑ k ∈ Finset.range N, t ^ (2 * k) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun t : ℝ => ∑ k ∈ Finset.range m, t ^ (2 * k))).intervalIntegrable (μ := volume) 0 x)
        ((continuous_pow (2 * m)).intervalIntegrable (μ := volume) 0 x),
        ih, integral_pow]
      simp [zero_pow (Nat.succ_ne_zero _)]
  rw [hlog_eq, hpoly_eq]
  refine intervalIntegral.integral_mono_on hx0
    ((by fun_prop : Continuous (fun t : ℝ => 2 * ∑ k ∈ Finset.range N, t ^ (2 * k))).intervalIntegrable (μ := volume) 0 x)
    (hcont_rhs.intervalIntegrable (μ := volume)) ?_
  intro t ht
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hgeom : (∑ k ∈ Finset.range N, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
    have := geom_sum_mul (t ^ 2) N
    linarith
  have hle : ∑ k ∈ Finset.range N, t ^ (2 * k) ≤ 1 / (1 - t ^ 2) := by
    rw [le_div_iff₀ ht2]
    have hpow : ∑ k ∈ Finset.range N, t ^ (2 * k) = ∑ k ∈ Finset.range N, (t ^ 2) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [pow_mul]
    rw [hpow, hgeom]
    have hnn : 0 ≤ (t ^ 2) ^ N := pow_nonneg (sq_nonneg t) N
    linarith
  have h2 := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 by norm_num)
  linarith [show 2 * (1 / (1 - t ^ 2)) = 2 / (1 - t ^ 2) by ring]

/-- For `1 < s` and any `N : ℕ`, with `x = (s - 1) / (s + 1)`,
    `2 ∑_{k < N} x^{2k+1} / (2k + 1) ≤ log s`. -/
theorem log_ge_two_mul_partial_sum {s : ℝ} (hs : 1 < s) (N : ℕ) :
    let x := (s - 1) / (s + 1)
    2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ) ≤ Real.log s := by
  intro x
  have hx0 : 0 ≤ x := by dsimp [x]; exact div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by dsimp [x]; rw [div_lt_one (by linarith)]; linarith
  have hs_eq : (1 + x) / (1 - x) = s := by
    dsimp [x]
    have h1 : s + 1 ≠ 0 := by linarith
    field_simp; ring
  have h := two_mul_sum_le_log_one_add_div_one_sub hx0 hx1 N
  rwa [hs_eq] at h

/-! ## 2. Geometric Tail Upper Bound for Decreasing-Coefficient Power Series -/

/-- If `c : ℕ → ℝ` is nonnegative and antitone on `k ≥ N`, and `0 ≤ r < 1`, then
    `c k * r^k` is summable and its `tsum` is at most the `N`-term partial sum plus
    the geometric tail majorant `c N * r^N / (1 - r)`. -/
theorem summable_and_tsum_le_partial_add_tail {c : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc_nn : ∀ k, 0 ≤ c k) (N : ℕ) (hc_anti : ∀ k, N ≤ k → c k ≤ c N) :
    Summable (fun k => c k * r ^ k) ∧
    ∑' k, c k * r ^ k ≤ (∑ k ∈ Finset.range N, c k * r ^ k) + c N * r ^ N / (1 - r) := by
  have hgeom_shift : Summable (fun k => (c N * r ^ N) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (c N * r ^ N)
  have htail_le : ∀ k, c (k + N) * r ^ (k + N) ≤ (c N * r ^ N) * r ^ k := by
    intro k
    rw [pow_add]
    have hc : c (k + N) ≤ c N := hc_anti (k + N) (Nat.le_add_left N k)
    have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hr0 k) (pow_nonneg hr0 N))
    linarith
  have htail_sum : Summable (fun k => c (k + N) * r ^ (k + N)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hc_nn _) (pow_nonneg hr0 _)) htail_le hgeom_shift
  have hsum : Summable (fun k => c k * r ^ k) := (summable_nat_add_iff N).mp htail_sum
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add N]
  have htsum_le : ∑' k, c (k + N) * r ^ (k + N) ≤ ∑' k, (c N * r ^ N) * r ^ k :=
    htail_sum.tsum_le_tsum htail_le hgeom_shift
  have hgeom_val : ∑' k, (c N * r ^ N) * r ^ k = c N * r ^ N / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  linarith

/-! ## 3. Exact Rational Certification of `κ < 134/125` and Combined `< 173/250` -/

/-- Normalized central binomial square `c_k = C(2k, k)^2 / 16^k`. -/
noncomputable def kappaCoeff (k : ℕ) : ℝ :=
  ((Nat.choose (2 * k) k : ℝ) ^ 2) / (16 : ℝ) ^ k

lemma kappaCoeff_nonneg (k : ℕ) : 0 ≤ kappaCoeff k := by
  unfold kappaCoeff; positivity

lemma kappaCoeff_zero : kappaCoeff 0 = 1 := by
  unfold kappaCoeff; norm_num

lemma choose_two_mul_succ (k : ℕ) :
    (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      (Nat.choose (2 * k) k : ℝ) * (2 * (2 * k + 1 : ℝ) / (k + 1 : ℝ)) := by
  have hnat : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    -- `C(2k+2, k+1) = C(2k+1, k+1) + C(2k+1, k) = 2 C(2k+1, k)` and `(k+1) C(2k+1, k+1) = (2k+1) C(2k, k)`.
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rw [hsub] at this; exact this
    have hpas : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [heq, Nat.choose_succ_succ, hsym]; omega
    have hstep : Nat.choose (2 * k + 1) (k + 1) * (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
      have hfac1 : Nat.choose (2 * k + 1) (k + 1) * ((k + 1).factorial * k.factorial) = (2 * k + 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 1 by omega)
        have hsub' : 2 * k + 1 - (k + 1) = k := by omega
        rw [hsub'] at this; linarith
      have hfac2 : Nat.choose (2 * k) k * (k.factorial * k.factorial) = (2 * k).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        have hsub' : 2 * k - k = k := by omega
        rw [hsub'] at this; linarith
      have hfac3 : (2 * k + 1).factorial = (2 * k + 1) * (2 * k).factorial := Nat.factorial_succ (2 * k)
      have hfac4 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hpos : 0 < k.factorial * k.factorial := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc Nat.choose (2 * k + 1) (k + 1) * (k + 1) * (k.factorial * k.factorial)
          = Nat.choose (2 * k + 1) (k + 1) * ((k + 1) * k.factorial * k.factorial) := by ring
        _ = Nat.choose (2 * k + 1) (k + 1) * ((k + 1).factorial * k.factorial) := by rw [← hfac4]
        _ = (2 * k + 1).factorial := hfac1
        _ = (2 * k + 1) * (2 * k).factorial := hfac3
        _ = (2 * k + 1) * (Nat.choose (2 * k) k * (k.factorial * k.factorial)) := by rw [← hfac2]
        _ = (2 * k + 1) * Nat.choose (2 * k) k * (k.factorial * k.factorial) := by ring
    rw [hpas, ← hsym]; linarith
  have hreal : ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      (2 * (2 * k + 1 : ℝ)) * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast hnat
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one] at hreal
  field_simp
  linarith

lemma kappaCoeff_succ (k : ℕ) :
    kappaCoeff (k + 1) = kappaCoeff k * ((2 * k + 1 : ℝ) ^ 2 / (4 * (k + 1 : ℝ) ^ 2)) := by
  unfold kappaCoeff
  rw [choose_two_mul_succ k, pow_succ]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have h16 : (16 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; ring

lemma kappaCoeff_antitone : Antitone kappaCoeff := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [kappaCoeff_succ k]
  have hratio : (2 * k + 1 : ℝ) ^ 2 / (4 * (k + 1 : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hratio (kappaCoeff_nonneg k)
  linarith

/-- Displaced-disk Parseval series `∑_{k ≥ 0} (C(2k, k)^2 / 16^k) r^k`. -/
noncomputable def kappaSeries (r : ℝ) : ℝ :=
  ∑' k : ℕ, kappaCoeff k * r ^ k

/-- Leading lower-segment constant `κ` of Theorem 5 (eq. (31)). -/
noncomputable def kappaConst : ℝ :=
  (13 / 35 : ℝ) * kappaSeries (36 / 49) / Real.log (8 / 5)

/-- Squared half-binomial coefficients `h_k = C(1/2, k)^2` defined recursively:
    `h_0 = 1`, `h_1 = 1/4`, `h_{k+1} = h_k * ((2k - 1)/(2k + 2))^2` for `k ≥ 1`. -/
noncomputable def halfBinomSq : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 4
  | k + 2 => halfBinomSq (k + 1) * (((2 * (k + 1) - 1 : ℝ) / (2 * (k + 1) + 2 : ℝ)) ^ 2)

lemma halfBinomSq_nonneg (k : ℕ) : 0 ≤ halfBinomSq k := by
  induction k with
  | zero => simp [halfBinomSq]
  | succ m ih =>
    cases m with
    | zero => norm_num [halfBinomSq]
    | succ j =>
      unfold halfBinomSq
      exact mul_nonneg ih (sq_nonneg _)

lemma halfBinomSq_succ_le {k : ℕ} (hk : 1 ≤ k) : halfBinomSq (k + 1) ≤ halfBinomSq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change halfBinomSq (m + 2) ≤ halfBinomSq (m + 1)
  rw [halfBinomSq]
  have hratio : ((2 * ((m : ℝ) + 1) - 1) / (2 * ((m : ℝ) + 1) + 2)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  have h := mul_le_mul_of_nonneg_left hratio (halfBinomSq_nonneg (m + 1))
  simpa [mul_one] using h

lemma halfBinomSq_antitone_pos {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    halfBinomSq k ≤ halfBinomSq j := by
  induction hjk with
  | refl => exact le_rfl
  | @step m hjm ih => exact (halfBinomSq_succ_le (hj.trans hjm)).trans ih

/-- Upper-disk Parseval series `J_r = ∑_{k ≥ 1} C(1/2, k)^2 r^{2k}` (eq. (29)). -/
noncomputable def upperDiskJ (r : ℝ) : ℝ :=
  ∑' k : ℕ, halfBinomSq (k + 1) * (r ^ 2) ^ (k + 1)

/-- Rational computable mirror of `kappaCoeff` for fast exact `norm_num` evaluation. -/
def kappaCoeffQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => kappaCoeffQ k * (((2 * k + 1 : ℚ) ^ 2) / (4 * (k + 1 : ℚ) ^ 2))

lemma kappaCoeff_eq_rat (k : ℕ) : kappaCoeff k = (kappaCoeffQ k : ℝ) := by
  induction k with
  | zero => simp [kappaCoeff_zero, kappaCoeffQ]
  | succ m ih =>
    rw [kappaCoeff_succ m, ih, kappaCoeffQ]
    push_cast; rfl

/-- Rational computable mirror of `halfBinomSq` for fast exact `norm_num` evaluation. -/
def halfBinomSqQ : ℕ → ℚ
  | 0 => 1
  | 1 => 1 / 4
  | k + 2 => halfBinomSqQ (k + 1) * (((2 * (k + 1) - 1 : ℚ) / (2 * (k + 1) + 2 : ℚ)) ^ 2)

lemma halfBinomSq_eq_rat (k : ℕ) : halfBinomSq k = (halfBinomSqQ k : ℝ) := by
  match k with
  | 0 => simp [halfBinomSq, halfBinomSqQ]
  | 1 => simp [halfBinomSq, halfBinomSqQ]
  | m + 2 =>
    unfold halfBinomSq halfBinomSqQ
    rw [halfBinomSq_eq_rat (m + 1)]
    push_cast; rfl

/-- Certified rational lower bound `Real.log (8 / 5) ≥ 470003 / 1000000` (in fact `0.4700036...`). -/
lemma log_eight_fifths_ge : (470003 / 1000000 : ℝ) ≤ Real.log (8 / 5) := by
  have h := log_ge_two_mul_partial_sum (show (1 : ℝ) < 8 / 5 by norm_num) 5
  dsimp only at h
  have hval : (470003 / 1000000 : ℝ) ≤
      2 * ∑ k ∈ Finset.range 5, (((8 / 5 : ℝ) - 1) / ((8 / 5 : ℝ) + 1)) ^ (2 * k + 1) /
        (2 * (k : ℝ) + 1) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- Certified rational lower bound `Real.log (490 / 315) ≥ 4418 / 10000` (in fact `0.441832...`). -/
lemma log_490_315_ge : (4418 / 10000 : ℝ) ≤ Real.log ((49 / 50 : ℝ) / (63 / 100)) := by
  have h := log_ge_two_mul_partial_sum (show (1 : ℝ) < (49 / 50 : ℝ) / (63 / 100) by norm_num) 5
  dsimp only at h
  have hval : (4418 / 10000 : ℝ) ≤
      2 * ∑ k ∈ Finset.range 5,
        ((((49 / 50 : ℝ) / (63 / 100) - 1) / ((49 / 50 : ℝ) / (63 / 100) + 1)) ^ (2 * k + 1) /
          (2 * (k : ℝ) + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- Certified rational upper bound on `kappaSeries (36 / 49) ≤ 13564 / 10000`. -/
lemma kappaSeries_36_49_le : kappaSeries (36 / 49) ≤ 13564 / 10000 := by
  have h := (summable_and_tsum_le_partial_add_tail
    (c := kappaCoeff) (r := (36 / 49 : ℝ)) (by norm_num) (by norm_num)
    kappaCoeff_nonneg 15 (fun k hk => kappaCoeff_antitone hk)).2
  have hrat : (∑ k ∈ Finset.range 15, kappaCoeff k * (36 / 49 : ℝ) ^ k) +
      kappaCoeff 15 * (36 / 49 : ℝ) ^ 15 / (1 - 36 / 49) =
      (((∑ k ∈ Finset.range 15, kappaCoeffQ k * (36 / 49 : ℚ) ^ k) +
        kappaCoeffQ 15 * (36 / 49 : ℚ) ^ 15 / (1 - 36 / 49) : ℚ) : ℝ) := by
    simp_rw [kappaCoeff_eq_rat]; push_cast; rfl
  have hnum : (∑ k ∈ Finset.range 15, kappaCoeffQ k * (36 / 49 : ℚ) ^ k) +
      kappaCoeffQ 15 * (36 / 49 : ℚ) ^ 15 / (1 - 36 / 49) ≤ 13564 / 10000 := by
    norm_num [Finset.sum_range_succ, kappaCoeffQ]
  have hnumR := (Rat.cast_le (K := ℝ)).mpr hnum
  have h13564 : (((13564 / 10000 : ℚ) : ℝ)) = 13564 / 10000 := by norm_num
  rw [h13564] at hnumR
  unfold kappaSeries
  linarith

/-- **Theorem 5 (Certified Lower-Segment Constant):**
    `κ < 134 / 125 = 1.072`. -/
theorem theorem5_kappa_lt : kappaConst < 134 / 125 := by
  unfold kappaConst
  have hlog_pos : 0 < Real.log (8 / 5) := by linarith [log_eight_fifths_ge]
  rw [div_lt_iff₀ hlog_pos]
  have hS := kappaSeries_36_49_le
  have hL := log_eight_fifths_ge
  nlinarith

/-- Certified rational upper bound on `upperDiskJ (49 / 50) ≤ 26093 / 100000`. -/
lemma upperDiskJ_49_50_le : upperDiskJ (49 / 50) ≤ 26093 / 100000 := by
  have h := (summable_and_tsum_le_partial_add_tail
    (c := fun k => halfBinomSq (k + 1) * (49 / 50 : ℝ) ^ 2)
    (r := (49 / 50 : ℝ) ^ 2) (by norm_num) (by norm_num)
    (fun k => mul_nonneg (halfBinomSq_nonneg _) (by positivity))
    20 (fun k hk => mul_le_mul_of_nonneg_right
      (halfBinomSq_antitone_pos (by omega) (by omega)) (by positivity))).2
  have heq : upperDiskJ (49 / 50) =
      ∑' k : ℕ, (halfBinomSq (k + 1) * (49 / 50 : ℝ) ^ 2) * ((49 / 50 : ℝ) ^ 2) ^ k := by
    unfold upperDiskJ
    congr 1; ext k; rw [pow_succ]; ring
  have hrat : (∑ k ∈ Finset.range 20,
        (halfBinomSq (k + 1) * (49 / 50 : ℝ) ^ 2) * ((49 / 50 : ℝ) ^ 2) ^ k) +
      (halfBinomSq 21 * (49 / 50 : ℝ) ^ 2) * ((49 / 50 : ℝ) ^ 2) ^ 20 /
        (1 - (49 / 50 : ℝ) ^ 2) =
      (((∑ k ∈ Finset.range 20,
          (halfBinomSqQ (k + 1) * (49 / 50 : ℚ) ^ 2) * ((49 / 50 : ℚ) ^ 2) ^ k) +
        (halfBinomSqQ 21 * (49 / 50 : ℚ) ^ 2) * ((49 / 50 : ℚ) ^ 2) ^ 20 /
          (1 - (49 / 50 : ℚ) ^ 2) : ℚ) : ℝ) := by
    simp_rw [halfBinomSq_eq_rat]; push_cast; rfl
  have hnum : (∑ k ∈ Finset.range 20,
        (halfBinomSqQ (k + 1) * (49 / 50 : ℚ) ^ 2) * ((49 / 50 : ℚ) ^ 2) ^ k) +
      (halfBinomSqQ 21 * (49 / 50 : ℚ) ^ 2) * ((49 / 50 : ℚ) ^ 2) ^ 20 /
        (1 - (49 / 50 : ℚ) ^ 2) ≤ 26093 / 100000 := by
    norm_num [Finset.sum_range_succ, halfBinomSqQ]
  have hnumR := (Rat.cast_le (K := ℝ)).mpr hnum
  have h26093 : (((26093 / 100000 : ℚ) : ℝ)) = 26093 / 100000 := by norm_num
  rw [h26093] at hnumR
  linarith

/-- **Theorem 5 (Certified Combined Leading Constant `< 0.692`):**
    `(1 - 63/100) κ + J_{49/50} / (2 log((49/50)/(63/100))) < 173 / 250`. -/
theorem theorem5_combined_lt :
    (1 - 63 / 100 : ℝ) * kappaConst +
      upperDiskJ (49 / 50) / (2 * Real.log ((49 / 50 : ℝ) / (63 / 100))) < 173 / 250 := by
  have hk := theorem5_kappa_lt
  have hJ := upperDiskJ_49_50_le
  have hL := log_490_315_ge
  have hL_pos : 0 < 2 * Real.log ((49 / 50 : ℝ) / (63 / 100)) := by linarith
  have hJ_div : upperDiskJ (49 / 50) / (2 * Real.log ((49 / 50 : ℝ) / (63 / 100))) ≤
      (26093 / 100000 : ℝ) / (2 * (4418 / 10000)) := by
    rw [div_le_div_iff₀ hL_pos (by norm_num)]
    have hJ_nn : 0 ≤ upperDiskJ (49 / 50) :=
      tsum_nonneg fun k => mul_nonneg (halfBinomSq_nonneg _) (by positivity)
    nlinarith
  linarith

/-! ## 4. Displaced Disk Conformal Automorphism `φ(z) = s z / (s^2 - c^2 + c z)` -/

/-- Conformal automorphism of the displaced disk `D(c, s)` (`0 ≤ c < s`) sending `0 ↦ 0`. -/
noncomputable def displacedMobius (c s : ℝ) (z : ℂ) : ℂ :=
  (s : ℂ) * z / (((s ^ 2 - c ^ 2 : ℝ) : ℂ) + (c : ℂ) * z)

lemma displacedMobius_zero (c s : ℝ) : displacedMobius c s 0 = 0 := by
  simp [displacedMobius]

/-- On the boundary `z = c + s e^{iθ}` of `D(c, s)` (`0 ≤ c < s`), `|φ(z)| = 1`. -/
lemma displacedMobius_norm_boundary {c s : ℝ} (hc0 : 0 ≤ c) (hc : c < s) (θ : ℝ) :
    ‖displacedMobius c s ((c : ℂ) + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ = 1 := by
  have hs : 0 < s := by linarith
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hden : (((s ^ 2 - c ^ 2 : ℝ) : ℂ) + (c : ℂ) * ((c : ℂ) + (s : ℂ) * w)) =
      (s : ℂ) * ((s : ℂ) + (c : ℂ) * w) := by push_cast; ring
  have hne : (s : ℂ) + (c : ℂ) * w ≠ 0 := by
    intro h0
    have h1 : ‖(s : ℂ)‖ = ‖-((c : ℂ) * w)‖ := by
      have : (s : ℂ) = -((c : ℂ) * w) := eq_neg_of_add_eq_zero_left h0
      rw [this]
    rw [norm_neg, norm_mul, hw, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_nonneg hc0] at h1
    linarith
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  unfold displacedMobius
  rw [hden, mul_div_mul_left _ _ hsne, norm_div]
  -- Show `‖c + s w‖ = ‖s + c w‖` since `|w| = 1`: `‖c + s w‖^2 = c^2 + s^2 + 2 c s Re(w) = ‖s + c w‖^2`.
  have hnorm_eq : ‖(c : ℂ) + (s : ℂ) * w‖ = ‖(s : ℂ) + (c : ℂ) * w‖ := by
    have hsq : ‖(c : ℂ) + (s : ℂ) * w‖ ^ 2 = ‖(s : ℂ) + (c : ℂ) * w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, zero_add]
      have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := congrArg (fun x : ℝ => x ^ 2) hw
        rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
        linarith
      nlinarith
    nlinarith [norm_nonneg ((c : ℂ) + (s : ℂ) * w), norm_nonneg ((s : ℂ) + (c : ℂ) * w)]
  rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hne)]

/-- At `c = (12/5) L₀`, `s = (14/5) L₀` (`L₀ > 0`), `φ(L₀) = 5/8`. -/
lemma displacedMobius_at_L0 {L₀ : ℝ} (hL₀ : 0 < L₀) :
    displacedMobius ((12 / 5 : ℝ) * L₀) ((14 / 5 : ℝ) * L₀) (L₀ : ℂ) = (5 / 8 : ℂ) := by
  unfold displacedMobius
  have hLne : (L₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₀.ne'
  push_cast
  field_simp
  ring

/-- For real `0 ≤ x ≤ L₀`, `φ(x) = s x / (s^2 - c^2 + c x)` is monotone increasing and
    satisfies `0 ≤ φ(x) ≤ φ(L₀)`. -/
lemma displacedMobius_real_le {c s x L₀ : ℝ} (hc0 : 0 ≤ c) (hcs : c < s)
    (hx0 : 0 ≤ x) (hxL : x ≤ L₀) :
    s * x / (s ^ 2 - c ^ 2 + c * x) ≤ s * L₀ / (s ^ 2 - c ^ 2 + c * L₀) := by
  have hs : 0 < s := by linarith
  have hsc : 0 < s ^ 2 - c ^ 2 := by nlinarith
  have hd1 : 0 < s ^ 2 - c ^ 2 + c * x := by nlinarith
  have hd2 : 0 < s ^ 2 - c ^ 2 + c * L₀ := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : s * L₀ * (s ^ 2 - c ^ 2 + c * x) - s * x * (s ^ 2 - c ^ 2 + c * L₀) =
      s * (s ^ 2 - c ^ 2) * (L₀ - x) := by ring
  have hnn : 0 ≤ s * (s ^ 2 - c ^ 2) * (L₀ - x) := by
    exact mul_nonneg (mul_nonneg hs.le hsc.le) (by linarith)
  linarith

/-! ## 5. Repeated Rolle's Theorem for Nonpositive `C²` Functions -/

/-- Auxiliary lemma: given `m` strictly increasing points `x_0 < ... < x_{m-1}` in `[a, b]`
    where `g` vanishes and `g` is differentiable on `(a, b)` and continuous on `[a, b]`,
    `deriv g` has at least `m - 1` distinct zeros in `(a, b)`. -/
lemma rolle_zeros_card {a b : ℝ} {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc a b)) (hdiff : DifferentiableOn ℝ g (Ioo a b))
    {S : Finset ℝ} (hS_sub : ∀ x ∈ S, x ∈ Icc a b) (hS_zero : ∀ x ∈ S, g x = 0) :
    ∃ T : Finset ℝ, (∀ y ∈ T, y ∈ Ioo a b) ∧ (∀ y ∈ T, deriv g y = 0) ∧
      S.card - 1 ≤ T.card := by
  classical
  -- Order `S` as `e : Fin S.card ↪o ℝ` via `S.orderEmbOfFin rfl`.
  set n := S.card
  by_cases hn : n ≤ 1
  · exact ⟨∅, by simp, by simp, by omega⟩
  have hn2 : 2 ≤ n := by omega
  let e : Fin n ↪o ℝ := S.orderEmbOfFin rfl
  -- For each `i : Fin (n - 1)`, apply Rolle's theorem on `(e i, e (i + 1))`.
  have hex : ∀ i : Fin (n - 1),
      ∃ y ∈ Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), deriv g y = 0 := by
    intro i
    have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
      e.strictMono (show (⟨i.1, by omega⟩ : Fin n) < ⟨i.1 + 1, by omega⟩ by simp [Fin.lt_def])
    have hm1 : e ⟨i.1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    have hm2 : e ⟨i.1 + 1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    have hsub : Icc (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩) ⊆ Icc a b :=
      Icc_subset_Icc (hS_sub _ hm1).1 (hS_sub _ hm2).2
    have hsub_oo : Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩) ⊆ Ioo a b :=
      Ioo_subset_Ioo (hS_sub _ hm1).1 (hS_sub _ hm2).2
    have hrolle := exists_deriv_eq_zero hlt (hcont.mono hsub)
      (by rw [hS_zero _ hm1, hS_zero _ hm2])
    exact hrolle
  choose y hy_mem hy_deriv using hex
  refine ⟨Finset.univ.image y, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    have hm1 : e ⟨i.1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    have hm2 : e ⟨i.1 + 1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    exact Ioo_subset_Ioo (hS_sub _ hm1).1 (hS_sub _ hm2).2 (hy_mem i)
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact hy_deriv i
  · rw [Finset.card_image_of_injective]
    · simp [n]
    · intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
          e.monotone (show (⟨i.1 + 1, by omega⟩ : Fin n) ≤ ⟨j.1, by omega⟩ by simp [Fin.le_def]; omega)
        linarith [(hy_mem i).2, (hy_mem j).1]
      · have hle : e ⟨j.1 + 1, by omega⟩ ≤ e ⟨i.1, by omega⟩ :=
          e.monotone (show (⟨j.1 + 1, by omega⟩ : Fin n) ≤ ⟨i.1, by omega⟩ by simp [Fin.le_def]; omega)
        linarith [(hy_mem j).2, (hy_mem i).1]

/-- **Theorem 5 (Double Rolle Zero Lower Bound):**
    If `f : ℝ → ℝ` is continuous on `[a, b]`, `f ≤ 0` on `[a, b]`, `f` is differentiable on
    `(a, b)` with `deriv f` continuous on `[a, b]` and differentiable on `(a, b)`, and `f`
    vanishes at a finite set `S ⊆ [a, b]` of cardinality `n`, then `deriv (deriv f)` has at
    least `2 * n - 4` distinct zeros in `(a, b)`. -/
theorem rolle_second_deriv_zeros_lower_bound {a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b))
    (hf'_cont : ContinuousOn (deriv f) (Icc a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hf_nonpos : ∀ x ∈ Icc a b, f x ≤ 0)
    {S : Finset ℝ} (hS_sub : ∀ x ∈ S, x ∈ Icc a b) (hS_zero : ∀ x ∈ S, f x = 0) :
    ∃ Z : Finset ℝ, (∀ z ∈ Z, z ∈ Ioo a b) ∧ (∀ z ∈ Z, deriv (deriv f) z = 0) ∧
      2 * S.card - 4 ≤ Z.card := by
  classical
  set n := S.card
  by_cases hn : n ≤ 2
  · exact ⟨∅, by simp, by simp, by omega⟩
  have hn3 : 3 ≤ n := by omega
  let e : Fin n ↪o ℝ := S.orderEmbOfFin rfl
  -- Step 1: Interior points `e 1, ..., e (n - 2)` are local maxima of `f`, so `deriv f = 0`.
  let Sint : Finset ℝ := (Finset.Ioo 0 (n - 1)).image (fun i =>
    if h : i < n then e ⟨i, h⟩ else 0)
  -- Easier: use `Finset.univ.image` on `Fin (n - 2)` sending `k ↦ e ⟨k.1 + 1, by omega⟩`.
  let S_int : Finset ℝ := Finset.univ.image (fun k : Fin (n - 2) => e ⟨k.1 + 1, by omega⟩)
  have hSint_card : S_int.card = n - 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have := e.injective hij
      exact Fin.ext (by simpa [Fin.mk.injEq] using this)
  have hSint_in_Ioo : ∀ x ∈ S_int, x ∈ Ioo a b := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    have h0 : e ⟨0, by omega⟩ < e ⟨k.1 + 1, by omega⟩ :=
      e.strictMono (by simp [Fin.lt_def])
    have hlast : e ⟨k.1 + 1, by omega⟩ < e ⟨n - 1, by omega⟩ :=
      e.strictMono (by simp [Fin.lt_def]; omega)
    have hm0 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨0, by omega⟩)
    have hml := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨n - 1, by omega⟩)
    exact ⟨lt_of_le_of_lt hm0.1 h0, lt_of_lt_of_le hlast hml.2⟩
  have hSint_deriv : ∀ x ∈ S_int, deriv f x = 0 := by
    intro x hx
    have hxoo := hSint_in_Ioo x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    have hxS : e ⟨k.1 + 1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    have hmax : IsLocalMax f (e ⟨k.1 + 1, by omega⟩) := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Ioo_mem_nhds hxoo.1 hxoo.2] with y hy
      rw [hS_zero _ hxS]
      exact hf_nonpos y (Ioo_subset_Icc_self hy)
    exact hmax.deriv_eq_zero
  -- Step 2: Rolle's theorem on each of the `n - 1` open gaps gives `S_gap` disjoint from `S_int`.
  have hex_gap : ∀ i : Fin (n - 1),
      ∃ y ∈ Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), deriv f y = 0 := by
    intro i
    have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
      e.strictMono (by simp [Fin.lt_def])
    have hm1 : e ⟨i.1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    have hm2 : e ⟨i.1 + 1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    exact exists_deriv_eq_zero hlt (hf_cont.mono (Icc_subset_Icc (hS_sub _ hm1).1 (hS_sub _ hm2).2))
      (by rw [hS_zero _ hm1, hS_zero _ hm2])
  choose yg hyg_mem hyg_deriv using hex_gap
  let S_gap : Finset ℝ := Finset.univ.image yg
  have hSgap_card : S_gap.card = n - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
          e.monotone (by simp [Fin.le_def]; omega)
        linarith [(hyg_mem i).2, (hyg_mem j).1]
      · have hle : e ⟨j.1 + 1, by omega⟩ ≤ e ⟨i.1, by omega⟩ :=
          e.monotone (by simp [Fin.le_def]; omega)
        linarith [(hyg_mem j).2, (hyg_mem i).1]
  have hdisj : Disjoint S_int S_gap := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
    have hmem := hyg_mem i
    rw [hi] at hmem
    by_cases hki : k.1 + 1 ≤ i.1
    · have hle : e ⟨k.1 + 1, by omega⟩ ≤ e ⟨i.1, by omega⟩ :=
        e.monotone (by simp [Fin.le_def]; omega)
      linarith [hmem.1]
    · have hle : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨k.1 + 1, by omega⟩ :=
        e.monotone (by simp [Fin.le_def]; omega)
      linarith [hmem.2]
  let S1 : Finset ℝ := S_int ∪ S_gap
  have hS1_card : S1.card = 2 * n - 3 := by
    rw [Finset.card_union_of_disjoint hdisj, hSint_card, hSgap_card]; omega
  have hS1_sub : ∀ x ∈ S1, x ∈ Icc a b := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact Ioo_subset_Icc_self (hSint_in_Ioo x hx1)
    · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
      have hm1 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩)
      have hm2 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩)
      exact Ioo_subset_Icc_self (Ioo_subset_Ioo hm1.1 hm2.2 (hyg_mem i))
  have hS1_zero : ∀ x ∈ S1, deriv f x = 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hSint_deriv x hx1
    · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
      exact hyg_deriv i
  -- Step 3: Apply Rolle's theorem to `deriv f` on `S1`!
  obtain ⟨Z, hZ_mem, hZ_deriv, hZ_card⟩ := rolle_zeros_card hf'_cont hf'_diff hS1_sub hS1_zero
  exact ⟨Z, hZ_mem, hZ_deriv, by omega⟩

/-! ## 6. Theorem 5 Assembly: Combining Upper and Lower Segments -/

/-- **Theorem 5 (Combined Linear Upper Bound Assembly, eq. (28)):**
    Given the upper-segment bound `n_hi ≤ (J_{49/50} / (2 log(490/315))) B + C_hi √B` and
    the lower-segment bound `n_lo ≤ κ (1 - 63/100) B + C_lo √B` with `B = A + λ₀` (`λ₀ ≥ 0`, `A ≥ 1`),
    the total support cardinality satisfies `n_hi + n_lo ≤ (173 / 250) A + C √A` for an explicit
    constant `C` depending only on `λ₀, C_hi, C_lo`. -/
theorem theorem5_linear_upper_bound_assembly {lam0 A C_hi C_lo : ℝ}
    (hlam : 0 ≤ lam0) (hA : 1 ≤ A) (hChi : 0 ≤ C_hi) (hClo : 0 ≤ C_lo)
    {n_hi n_lo : ℕ}
    (hhi : (n_hi : ℝ) ≤
      (upperDiskJ (49 / 50) / (2 * Real.log ((49 / 50 : ℝ) / (63 / 100)))) * (A + lam0) +
        C_hi * Real.sqrt (A + lam0))
    (hlo : (n_lo : ℝ) ≤
      kappaConst * ((1 - 63 / 100 : ℝ) * (A + lam0)) + C_lo * Real.sqrt (A + lam0)) :
    ((n_hi + n_lo : ℕ) : ℝ) ≤
      (173 / 250 : ℝ) * A +
        ((173 / 250 : ℝ) * lam0 + (C_hi + C_lo) * (1 + Real.sqrt lam0)) * Real.sqrt A := by
  have hcomb := theorem5_combined_lt
  have hB_pos : 0 < A + lam0 := by linarith
  have hsqrtA : 1 ≤ Real.sqrt A := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA
  have hsqrtB : Real.sqrt (A + lam0) ≤ (1 + Real.sqrt lam0) * Real.sqrt A := by
    have h1 : A + lam0 ≤ ((1 + Real.sqrt lam0) * Real.sqrt A) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ A)]
      have hsq : (1 + Real.sqrt lam0) ^ 2 = 1 + 2 * Real.sqrt lam0 + lam0 := by
        rw [add_sq, one_pow, mul_one, Real.sq_sqrt hlam]
      rw [hsq]
      nlinarith [Real.sqrt_nonneg lam0]
    exact (Real.sqrt_le_sqrt h1).trans (by
      rw [Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg A))])
  have hlead :
      ((1 - 63 / 100 : ℝ) * kappaConst +
        upperDiskJ (49 / 50) / (2 * Real.log ((49 / 50 : ℝ) / (63 / 100)))) * (A + lam0) ≤
      (173 / 250 : ℝ) * (A + lam0) :=
    mul_le_mul_of_nonneg_right hcomb.le hB_pos.le
  have hsum : ((n_hi + n_lo : ℕ) : ℝ) ≤
      (173 / 250 : ℝ) * (A + lam0) + (C_hi + C_lo) * Real.sqrt (A + lam0) := by
    push_cast; linarith
  have hrem : (173 / 250 : ℝ) * lam0 ≤ (173 / 250 : ℝ) * lam0 * Real.sqrt A := by
    nlinarith
  have hsqrt_mul : (C_hi + C_lo) * Real.sqrt (A + lam0) ≤
      (C_hi + C_lo) * ((1 + Real.sqrt lam0) * Real.sqrt A) :=
    mul_le_mul_of_nonneg_left hsqrtB (by linarith)
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
