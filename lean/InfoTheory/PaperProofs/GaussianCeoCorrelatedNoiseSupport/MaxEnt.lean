import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import InfoTheory.Core.Entropy

/-!
# Entropy of a distribution on a `δ`-separated point set

If a finite distribution `P` sits on points `s i` with `|s i - s j| ≥ δ` for `i ≠ j` and
second moment at most `m`, then `H(P) ≤ ½ log₂ (2 π e (m + δ²/12) / δ²)`.

This is the discrete form of the Gaussian maximum-entropy bound applied to the uniformly dithered
variable.  The proof is elementary: compare `P` with the sub-probability vector
`q i = N(0, σ²)(s i - δ/2, s i + δ/2]`, `σ² = m + δ²/12` (Gibbs' inequality), and bound
`log q i` from below with the tangent-line inequality `exp y ≥ exp y₀ (1 + y - y₀)`.
-/

open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- `∫_{s-δ/2}^{s+δ/2} x² dx = δ (s² + δ²/12)`. -/
lemma integral_sq_cell (s δ : ℝ) :
    ∫ x in (s - δ / 2)..(s + δ / 2), x ^ 2 = δ * (s ^ 2 + δ ^ 2 / 12) := by
  rw [integral_pow]; ring

/-- Lower bound for the Gaussian mass of a cell:
`∫_{cell} e^{-x²/(2v)} dx ≥ δ · exp(-(s² + δ²/12)/(2v))`. -/
lemma integral_exp_cell_ge (s δ v : ℝ) (hδ : 0 < δ) (hv : 0 < v) :
    δ * Real.exp (-(s ^ 2 + δ ^ 2 / 12) / (2 * v)) ≤
      ∫ x in (s - δ / 2)..(s + δ / 2), Real.exp (-x ^ 2 / (2 * v)) := by
  set y₀ := -(s ^ 2 + δ ^ 2 / 12) / (2 * v)
  have hle : s - δ / 2 ≤ s + δ / 2 := by linarith
  have hmono : ∫ x in (s - δ / 2)..(s + δ / 2), Real.exp y₀ * (1 + (-x ^ 2 / (2 * v)) - y₀) ≤
      ∫ x in (s - δ / 2)..(s + δ / 2), Real.exp (-x ^ 2 / (2 * v)) := by
    apply intervalIntegral.integral_mono_on hle
    · exact (by fun_prop : Continuous fun x : ℝ =>
        Real.exp y₀ * (1 + (-x ^ 2 / (2 * v)) - y₀)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / (2 * v))).intervalIntegrable _ _
    · intro x _
      have := Real.add_one_le_exp (-x ^ 2 / (2 * v) - y₀)
      have h2 : Real.exp (-x ^ 2 / (2 * v)) = Real.exp y₀ * Real.exp (-x ^ 2 / (2 * v) - y₀) := by
        rw [← Real.exp_add]; ring_nf
      rw [h2]
      have := Real.exp_pos y₀
      nlinarith
  have hcalc : ∫ x in (s - δ / 2)..(s + δ / 2), Real.exp y₀ * (1 + (-x ^ 2 / (2 * v)) - y₀) =
      δ * Real.exp y₀ := by
    have e : (fun x : ℝ => Real.exp y₀ * (1 + (-x ^ 2 / (2 * v)) - y₀)) =
        fun x => Real.exp y₀ * (1 - y₀) + (-(Real.exp y₀ / (2 * v))) * x ^ 2 := by
      funext x; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_sq_cell]
    · simp only [smul_eq_mul, y₀]; field_simp; ring
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun x : ℝ =>
        (-(Real.exp y₀ / (2 * v))) * x ^ 2).intervalIntegrable _ _
  linarith

/-- Gibbs' inequality against a sub-probability vector, in bits. -/
lemma shannonEntropy_le_cross {ι : Type*} [Fintype ι] (P : ProbDist ι) (q : ι → ℝ)
    (hq : ∀ i, 0 < q i) (hsum : ∑ i, q i ≤ 1) :
    shannonEntropy P ≤ ∑ i, P.pmf i * (-log2 (q i)) := by
  unfold shannonEntropy
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ i, negPLogP (P.pmf i) ≤ P.pmf i * (-log2 (q i)) + (q i - P.pmf i) / Real.log 2 := by
    intro i
    unfold negPLogP log2
    split_ifs with hp
    · have hp0 : P.pmf i = 0 := le_antisymm hp (P.nonneg i)
      rw [hp0]; have := hq i; simp only [zero_mul, sub_zero, zero_add]; positivity
    · push_neg at hp
      -- `p log (q/p) ≤ q - p`
      have h1 : Real.log (q i / P.pmf i) ≤ q i / P.pmf i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hq i) hp)
      rw [Real.log_div (hq i).ne' hp.ne'] at h1
      have h2 : P.pmf i * (Real.log (q i) - Real.log (P.pmf i)) ≤ q i - P.pmf i := by
        have h3 := mul_le_mul_of_nonneg_left h1 hp.le
        have e : P.pmf i * (q i / P.pmf i - 1) = q i - P.pmf i := by field_simp
        linarith
      have e3 : (P.pmf i * -(Real.log (q i) / Real.log 2) + (q i - P.pmf i) / Real.log 2) -
          -P.pmf i * (Real.log (P.pmf i) / Real.log 2) =
          ((q i - P.pmf i) - P.pmf i * (Real.log (q i) - Real.log (P.pmf i))) / Real.log 2 := by
        ring
      have h4 := div_nonneg (by linarith : 0 ≤ (q i - P.pmf i) -
        P.pmf i * (Real.log (q i) - Real.log (P.pmf i))) hl2.le
      linarith
  calc ∑ i, negPLogP (P.pmf i) ≤ ∑ i, (P.pmf i * (-log2 (q i)) + (q i - P.pmf i) / Real.log 2) :=
        Finset.sum_le_sum fun i _ => key i
    _ = ∑ i, P.pmf i * (-log2 (q i)) + (∑ i, q i - ∑ i, P.pmf i) / Real.log 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
    _ ≤ ∑ i, P.pmf i * (-log2 (q i)) := by
        rw [P.sum_one]; have : (∑ i, q i - 1) / Real.log 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hl2.le
        linarith

/-- **Discrete maximum-entropy bound on a separated grid.** -/
theorem shannonEntropy_le_of_separated {ι : Type*} [Fintype ι] (P : ProbDist ι) (s : ι → ℝ)
    {δ m : ℝ} (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ |s i - s j|)
    (hm : ∑ i, P.pmf i * s i ^ 2 ≤ m) :
    shannonEntropy P ≤
      (1 / 2) * log2 (2 * Real.pi * Real.exp 1 * ((m + δ ^ 2 / 12) / δ ^ 2)) := by
  have hm0 : 0 ≤ m := le_trans (Finset.sum_nonneg fun i _ =>
    mul_nonneg (P.nonneg i) (sq_nonneg _)) hm
  set v : ℝ := m + δ ^ 2 / 12 with hvdef
  have hv : 0 < v := by positivity
  set vv : ℝ≥0 := ⟨v, hv.le⟩
  have hvv : vv ≠ 0 := by
    intro h
    have hv' : ((vv : ℝ≥0) : ℝ) = v := rfl
    rw [h, NNReal.coe_zero] at hv'
    linarith
  let μ := gaussianReal 0 vv
  let I : ι → Set ℝ := fun i => Set.Ioc (s i - δ / 2) (s i + δ / 2)
  let q : ι → ℝ := fun i => (μ (I i)).toReal
  have hq_eq : ∀ i, q i = (√(2 * π * v))⁻¹ *
      ∫ x in (s i - δ / 2)..(s i + δ / 2), Real.exp (-x ^ 2 / (2 * v)) := by
    intro i
    simp only [q, μ]
    rw [gaussianReal_apply_eq_integral 0 hvv, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg _ _ _),
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_const_mul]
    congr 1; funext x
    have hvv' : ((vv : ℝ≥0) : ℝ) = v := rfl
    simp only [gaussianPDFReal, hvv', sub_zero]
  have hq_ge : ∀ i, (√(2 * π * v))⁻¹ * (δ * Real.exp (-(s i ^ 2 + δ ^ 2 / 12) / (2 * v))) ≤ q i := by
    intro i; rw [hq_eq]
    exact mul_le_mul_of_nonneg_left (integral_exp_cell_ge _ _ _ hδ hv) (by positivity)
  have hq_pos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by positivity) (hq_ge i)
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    simp only [Function.onFun, I]
    rw [Set.Ioc_disjoint_Ioc]
    have := hsep i j hij
    rcases le_total (s i) (s j) with h | h
    · rw [abs_of_nonpos (by linarith)] at this
      simp only [min_le_iff, le_max_iff]
      first | (left; right; linarith) | (right; left; linarith) | (left; left; linarith) | (right; right; linarith)
    · rw [abs_of_nonneg (by linarith)] at this
      simp only [min_le_iff, le_max_iff]
      first | (right; left; linarith) | (left; right; linarith) | (left; left; linarith) | (right; right; linarith)
  have hsum : ∑ i, q i ≤ 1 := by
    have : ∑ i, q i = (μ (⋃ i, I i)).toReal := by
      rw [measure_iUnion hdisj (fun i => measurableSet_Ioc), tsum_fintype,
        ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    rw [this]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  refine (shannonEntropy_le_cross P q hq_pos hsum).trans ?_
  -- `-log₂ q i ≤ -log₂ δ + ½ log₂(2πv) + (s i² + δ²/12)/(2v) · log₂ e`
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : ∀ i, -log2 (q i) ≤
      (Real.log (√(2 * π * v)) - Real.log δ + (s i ^ 2 + δ ^ 2 / 12) / (2 * v)) / Real.log 2 := by
    intro i
    unfold log2
    have h1 := Real.log_le_log (by positivity) (hq_ge i)
    have e : Real.log ((√(2 * π * v))⁻¹ * (δ * Real.exp (-(s i ^ 2 + δ ^ 2 / 12) / (2 * v)))) =
        -Real.log (√(2 * π * v)) + Real.log δ + (-(s i ^ 2 + δ ^ 2 / 12) / (2 * v)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv,
        Real.log_mul hδ.ne' (by positivity), Real.log_exp]
      ring
    rw [e] at h1
    have e2 : -(s i ^ 2 + δ ^ 2 / 12) / (2 * v) = -((s i ^ 2 + δ ^ 2 / 12) / (2 * v)) := by ring
    have key : -Real.log (q i) ≤
        Real.log (√(2 * π * v)) - Real.log δ + (s i ^ 2 + δ ^ 2 / 12) / (2 * v) := by linarith
    rw [show -(Real.log (q i) / Real.log 2) = (-Real.log (q i)) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right key hl2.le
  calc ∑ i, P.pmf i * -log2 (q i)
      ≤ ∑ i, P.pmf i * ((Real.log (√(2 * π * v)) - Real.log δ +
          (s i ^ 2 + δ ^ 2 / 12) / (2 * v)) / Real.log 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (P.nonneg i)
    _ = ((Real.log (√(2 * π * v)) - Real.log δ + δ ^ 2 / 12 / (2 * v)) * ∑ i, P.pmf i +
          (∑ i, P.pmf i * s i ^ 2) / (2 * v)) / Real.log 2 := by
        have hterm : ∀ i, P.pmf i * ((Real.log (√(2 * π * v)) - Real.log δ +
            (s i ^ 2 + δ ^ 2 / 12) / (2 * v)) / Real.log 2) =
            (Real.log (√(2 * π * v)) - Real.log δ + δ ^ 2 / 12 / (2 * v)) * P.pmf i / Real.log 2 +
              P.pmf i * s i ^ 2 / (2 * v) / Real.log 2 := fun i => by ring
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
        simp only [← Finset.sum_div, ← Finset.mul_sum]
        ring
    _ ≤ ((Real.log (√(2 * π * v)) - Real.log δ + δ ^ 2 / 12 / (2 * v)) * 1 +
          m / (2 * v)) / Real.log 2 := by
        rw [P.sum_one]; gcongr
    _ = (1 / 2) * log2 (2 * Real.pi * Real.exp 1 * (v / δ ^ 2)) := by
        unfold log2
        have hsq : Real.log (√(2 * π * v)) = (1 / 2) * Real.log (2 * π * v) := by
          rw [Real.log_sqrt (by positivity)]; ring
        rw [hsq]
        have e2 : Real.log (2 * Real.pi * Real.exp 1 * (v / δ ^ 2)) =
            Real.log (2 * π * v) + 1 - 2 * Real.log δ := by
          rw [show 2 * Real.pi * Real.exp 1 * (v / δ ^ 2) = (2 * π * v) * Real.exp 1 / δ ^ 2 by
            field_simp]
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_exp, Real.log_pow]
          push_cast; ring
        rw [e2]
        have : δ ^ 2 / 12 / (2 * v) + m / (2 * v) = 1 / 2 := by
          rw [hvdef]; field_simp; ring
        have hnum : (1 / 2 * Real.log (2 * π * v) - Real.log δ + δ ^ 2 / 12 / (2 * v)) * 1 +
            m / (2 * v) = (1 / 2) * (Real.log (2 * π * v) + 1 - 2 * Real.log δ) := by
          linarith [this]
        rw [hnum]; ring

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
