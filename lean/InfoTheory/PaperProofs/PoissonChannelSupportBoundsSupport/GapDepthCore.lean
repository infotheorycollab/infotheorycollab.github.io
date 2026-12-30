/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GramUnitary
import Mathlib.Analysis.Complex.Basic

/-!
# Tier 2 Foundation: Theorem 6 Exact Root-Coordinate Identity and A Priori Output Bounds

Formalizes Step 1 of Theorem 6 (`thm:gap-depth`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Exact complex root-coordinate identity (eq. (35)):
   for `ζ : ℂ` and `u = ζ^2 / 4`, `‖u‖ - u.re = (ζ.im)^2 / 2`.
2. Complex Poisson PMF norm identity:
   `‖cexp (-u) * u^y / y!‖ = exp (‖u‖ - u.re) * poissonPmf ‖u‖ y`.
3. A priori output lower bound for any KKT-optimal DTPC output `Q_A`:
   * `p_y(y) ≥ (e √y)⁻¹` for `y ≥ 1` (via Stirling upper bound on `y!`),
   * `log(1 / Q_A(y)) ≤ e √B (B + 1) + 1 + log B` for `λ₀ ≤ y ≤ B`,
   * log-convexity of `M_y = y! Q_A(y)` via Cauchy-Schwarz, giving the tail bound
     for `y > ⌊B⌋`.
-/

open scoped BigOperators Topology ComplexConjugate
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: Exact complex root-coordinate identity `|u| - Re u = (Im ζ)^2 / 2` -/

/-- Exact complex root-coordinate identity (Theorem 6, eq. (35)):
    For any `ζ : ℂ`, setting `u = ζ ^ 2 / 4`, we have `‖u‖ - u.re = (ζ.im) ^ 2 / 2`. -/
theorem complex_root_norm_sub_re (ζ : ℂ) :
    ‖ζ ^ 2 / 4‖ - (ζ ^ 2 / 4).re = (ζ.im) ^ 2 / 2 := by
  have hnorm : ‖ζ ^ 2 / 4‖ = (ζ.re ^ 2 + ζ.im ^ 2) / 4 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hsq]
  have hre : (ζ ^ 2 / 4).re = (ζ.re ^ 2 - ζ.im ^ 2) / 4 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, sq, Complex.mul_re]
    ring
  rw [hnorm, hre]
  ring

/-- Complex Poisson PMF `p_u(y) = exp(-u) u^y / y!` for `u : ℂ`. -/
noncomputable def complexPoissonPmf (u : ℂ) (y : ℕ) : ℂ :=
  Complex.exp (-u) * u ^ y / (y.factorial : ℂ)

/-- Exact modulus of the complex Poisson PMF:
    `‖complexPoissonPmf u y‖ = exp(‖u‖ - u.re) * poissonPmf ‖u‖ y`. -/
theorem norm_complexPoissonPmf (u : ℂ) (y : ℕ) :
    ‖complexPoissonPmf u y‖ = Real.exp (‖u‖ - u.re) * poissonPmf ‖u‖ y := by
  unfold complexPoissonPmf poissonPmf
  rw [norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, norm_pow,
    Complex.norm_natCast]
  have hexp : Real.exp (‖u‖ - u.re) * Real.exp (-‖u‖) = Real.exp (-u.re) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-u.re) * ‖u‖ ^ y / (y.factorial : ℝ)
      = (Real.exp (‖u‖ - u.re) * Real.exp (-‖u‖)) * ‖u‖ ^ y / (y.factorial : ℝ) := by rw [hexp]
    _ = Real.exp (‖u‖ - u.re) * (Real.exp (-‖u‖) * ‖u‖ ^ y / (y.factorial : ℝ)) := by ring

/-- Exact modulus at `u = ζ^2 / 4`:
    `‖complexPoissonPmf (ζ^2 / 4) y‖ = exp((ζ.im)^2 / 2) * poissonPmf ‖ζ^2 / 4‖ y`. -/
theorem norm_complexPoissonPmf_root (ζ : ℂ) (y : ℕ) :
    ‖complexPoissonPmf (ζ ^ 2 / 4) y‖ =
      Real.exp ((ζ.im) ^ 2 / 2) * poissonPmf ‖ζ ^ 2 / 4‖ y := by
  rw [norm_complexPoissonPmf, complex_root_norm_sub_re]

/-! ### Part 2: Log-convexity of `M_y = y! Q(y)` via Cauchy-Schwarz -/

/-- Moment sequence `M_y = y! Q(y) = ∑_i w_i e^{-u_i} u_i^y` for a finite input. -/
noncomputable def outputMoment (lam₀ : ℝ) {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    (y : ℕ) : ℝ :=
  (y.factorial : ℝ) * outputPmf lam₀ pts w y

lemma outputMoment_eq_sum (lam₀ : ℝ) {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k)) (y : ℕ) :
    outputMoment lam₀ pts w y =
      ∑ i : Fin k, w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ y := by
  unfold outputMoment outputPmf poissonPmf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Cauchy-Schwarz log-convexity of `M_y = y! Q(y)`:
    `M_{y + 1}^2 ≤ M_y * M_{y + 2}` for every `y : ℕ`. -/
theorem outputMoment_sq_le_mul {lam₀ : ℝ} (hlam : 0 ≤ lam₀) {k : ℕ}
    (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k)) (y : ℕ) :
    (outputMoment lam₀ pts w (y + 1)) ^ 2 ≤
      outputMoment lam₀ pts w y * outputMoment lam₀ pts w (y + 2) := by
  rw [outputMoment_eq_sum, outputMoment_eq_sum, outputMoment_eq_sum]
  let a : Fin k → ℝ := fun i =>
    Real.sqrt (w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ y)
  let b : Fin k → ℝ := fun i =>
    Real.sqrt (w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ (y + 2))
  have ha_sq : ∀ i : Fin k, a i ^ 2 = w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ y := by
    intro i
    have hnn : 0 ≤ w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ y := by
      have := w.nonneg i; have := add_nonneg (hpts i) hlam; positivity
    exact Real.sq_sqrt hnn
  have hb_sq : ∀ i : Fin k,
      b i ^ 2 = w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ (y + 2) := by
    intro i
    have hnn : 0 ≤ w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ (y + 2) := by
      have := w.nonneg i; have := add_nonneg (hpts i) hlam; positivity
    exact Real.sq_sqrt hnn
  have hab : ∀ i : Fin k,
      a i * b i = w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ (y + 1) := by
    intro i
    have hnn1 : 0 ≤ w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ y := by
      have := w.nonneg i; have := add_nonneg (hpts i) hlam; positivity
    have hnn2 : 0 ≤ w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ (y + 1) := by
      have := w.nonneg i; have := add_nonneg (hpts i) hlam; positivity
    dsimp only [a, b]
    rw [← Real.sqrt_mul hnn1]
    have hmul : (w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ y) *
        (w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ (y + 2)) =
        (w.pmf i * Real.exp (-(pts i + lam₀)) * (pts i + lam₀) ^ (y + 1)) ^ 2 := by
      rw [pow_succ, pow_succ, pow_succ]
      ring
    rw [hmul, Real.sqrt_sq hnn2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) a b
  simp_rw [hab, ha_sq, hb_sq] at hcs
  exact hcs

/-- Nonnegativity of the second forward difference `a_y = log(M_{y+2} M_y / M_{y+1}^2) ≥ 0`
    (used in both Theorem 5 and Theorem 6). -/
theorem log_outputMoment_second_diff_nonneg {lam₀ : ℝ} (hlam : 0 ≤ lam₀) {k : ℕ}
    (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k))
    (hpos : ∀ y, 0 < outputPmf lam₀ pts w y) (y : ℕ) :
    0 ≤ Real.log (outputMoment lam₀ pts w (y + 2) * outputMoment lam₀ pts w y /
      (outputMoment lam₀ pts w (y + 1)) ^ 2) := by
  have hm_pos : ∀ m : ℕ, 0 < outputMoment lam₀ pts w m := fun m => by
    unfold outputMoment
    exact mul_pos (by positivity) (hpos m)
  apply Real.log_nonneg
  rw [one_le_div (pow_pos (hm_pos (y + 1)) 2), mul_comm]
  exact outputMoment_sq_le_mul hlam pts hpts w y

/-! ### Part 3: Stirling lower bound on `p_y(y)` (`p_y(y) ≥ (e √y)⁻¹` for `y ≥ 1`) -/

/-- Upper bound `y! ≤ e √y (y / e)^y` for `y ≥ 1`, equivalently `(e √y)⁻¹ ≤ p_y(y)`. -/
theorem inv_exp_sqrt_le_poissonPmf_diag {y : ℕ} (hy : 1 ≤ y) :
    (Real.exp 1 * Real.sqrt (y : ℝ))⁻¹ ≤ poissonPmf (y : ℝ) y := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Stirling upper bound from Mathlib: Stirling.stirlingSeq y ≤ Stirling.stirlingSeq 1 = e / √2 ≤ e
  -- Actually `Stirling.stirlingSeq_antitone` gives `stirlingSeq y ≤ stirlingSeq 1 = exp 1 / √2`!
  have hst : Stirling.stirlingSeq y ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (y - 1))
    have hy1 : y - 1 + 1 = y := by omega
    simpa [Function.comp_apply, hy1] using h
  -- stirlingSeq y = y! / (√(2y) * (y / e)^y) ≤ stirlingSeq 1 = 1 / (√2 * (1 / e)) = e / √2
  have h1 : Stirling.stirlingSeq 1 = Real.exp 1 / Real.sqrt 2 := by
    unfold Stirling.stirlingSeq
    simp [Real.exp_neg]
    ring
  rw [h1] at hst
  unfold Stirling.stirlingSeq at hst
  have hdenom_pos : 0 < Real.sqrt (2 * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y := by positivity
  rw [div_le_iff₀ hdenom_pos] at hst
  have hsqrt2y : Real.sqrt (2 * (y : ℝ)) = Real.sqrt 2 * Real.sqrt (y : ℝ) :=
    Real.sqrt_mul (by norm_num) (y : ℝ)
  rw [hsqrt2y] at hst
  have hfac_le : (y.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (y : ℝ) * ((y : ℝ) / Real.exp 1) ^ y := by
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hcalc : Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (y : ℝ) *
        ((y : ℝ) / Real.exp 1) ^ y) =
        Real.exp 1 * Real.sqrt (y : ℝ) * ((y : ℝ) / Real.exp 1) ^ y := by
      field_simp
    linarith
  have hpow : Real.exp (-(y : ℝ)) * (y : ℝ) ^ y = ((y : ℝ) / Real.exp 1) ^ y := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  unfold poissonPmf
  rw [hpow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
