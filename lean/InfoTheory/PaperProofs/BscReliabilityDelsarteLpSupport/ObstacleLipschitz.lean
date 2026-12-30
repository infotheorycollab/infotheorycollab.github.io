import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Mul
import Lean.Util.CollectAxioms

/-! # Lipschitz bound for the Salmon obstacle -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter MeasureTheory
open scoped Topology

private theorem norm_factorial_series_le {z C : ℂ} {R : ℝ} (k : ℕ → ℕ)
    (hC : HasSum (fun i => z ^ k i / ((k i).factorial : ℂ)) C)
    (hR : HasSum (fun i => ‖z‖ ^ k i / ((k i).factorial : ℝ)) R) : ‖C‖ ≤ R := by
  have hNorm (i : ℕ) : ‖z ^ k i / ((k i).factorial : ℂ)‖ = ‖z‖ ^ k i / ((k i).factorial : ℝ) := by
    rw [norm_div, norm_pow]
    simp
  have hs : Summable (fun i => ‖z ^ k i / ((k i).factorial : ℂ)‖) := by
    simpa only [hNorm] using hR.summable
  rw [← hC.tsum_eq, ← hR.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr hNorm)

private def hyperbolicMagnitude (z : ℂ) : ℝ := max ‖Complex.cosh z‖ ‖Complex.sinh z‖

private theorem hyperbolicMagnitude_pos (z : ℂ) : 0 < hyperbolicMagnitude z := by
  by_contra! h
  have hC : Complex.cosh z = 0 := norm_eq_zero.mp
    (le_antisymm (le_trans (le_max_left _ _) h) (norm_nonneg _))
  have hS : Complex.sinh z = 0 := norm_eq_zero.mp
    (le_antisymm (le_trans (le_max_right _ _) h) (norm_nonneg _))
  simpa only [hC, hS, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_self, zero_ne_one] using
    Complex.cosh_sq_sub_sinh_sq z

private theorem hyperbolicMagnitude_shift_le (z δ : ℂ) :
    hyperbolicMagnitude (z + δ) ≤ hyperbolicMagnitude z * Real.exp ‖δ‖ := by
  have hC : ‖Complex.cosh δ‖ ≤ Real.cosh ‖δ‖ :=
    norm_factorial_series_le (fun i => 2 * i) (Complex.hasSum_cosh δ) (Real.hasSum_cosh ‖δ‖)
  have hS : ‖Complex.sinh δ‖ ≤ Real.sinh ‖δ‖ :=
    norm_factorial_series_le (fun i => 2 * i + 1) (Complex.hasSum_sinh δ) (Real.hasSum_sinh ‖δ‖)
  have h1 : ‖Complex.cosh z‖ ≤ hyperbolicMagnitude z := le_max_left _ _
  have h2 : ‖Complex.sinh z‖ ≤ hyperbolicMagnitude z := le_max_right _ _
  unfold hyperbolicMagnitude at ⊢
  apply max_le
  · rw [Complex.cosh_add]
    calc
      _ ≤ ‖Complex.cosh z * Complex.cosh δ‖ + ‖Complex.sinh z * Complex.sinh δ‖ := norm_add_le _ _
      _ ≤ hyperbolicMagnitude z * Real.cosh ‖δ‖ + hyperbolicMagnitude z * Real.sinh ‖δ‖ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h1 hC (norm_nonneg _) (hyperbolicMagnitude_pos z).le)
          (mul_le_mul h2 hS (norm_nonneg _) (hyperbolicMagnitude_pos z).le)
      _ = _ := by rw [← mul_add, Real.cosh_add_sinh]; rfl
  · rw [Complex.sinh_add]
    calc
      _ ≤ ‖Complex.sinh z * Complex.cosh δ‖ + ‖Complex.cosh z * Complex.sinh δ‖ := norm_add_le _ _
      _ ≤ hyperbolicMagnitude z * Real.cosh ‖δ‖ + hyperbolicMagnitude z * Real.sinh ‖δ‖ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h2 hC (norm_nonneg _) (hyperbolicMagnitude_pos z).le)
          (mul_le_mul h1 hS (norm_nonneg _) (hyperbolicMagnitude_pos z).le)
      _ = _ := by rw [← mul_add, Real.cosh_add_sinh]; rfl

/-- The obstacle defining the maximal subharmonic minorant in (H1). -/
def salmonObstacle (r : ℝ) (z : ℂ) : ℝ :=
  min |z.re| (r * Real.log 2 + Real.log (hyperbolicMagnitude z))

/-- A translate of the obstacle rises by at most the translation norm. -/
theorem salmonObstacle_shift_le (r : ℝ) (z δ : ℂ) : salmonObstacle r (z + δ) ≤ salmonObstacle r z + ‖δ‖ := by
  have hLog := Real.log_le_log (hyperbolicMagnitude_pos (z + δ)) (hyperbolicMagnitude_shift_le z δ)
  rw [Real.log_mul (hyperbolicMagnitude_pos z).ne' (Real.exp_pos _).ne', Real.log_exp] at hLog
  have hRe : |(z + δ).re| ≤ |z.re| + ‖δ‖ := by
    rw [Complex.add_re]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (Complex.abs_re_le_norm δ))
  unfold salmonObstacle
  rw [← min_add_add_right |z.re| (r * Real.log 2 + Real.log (hyperbolicMagnitude z)) ‖δ‖]
  exact min_le_min hRe (by linarith)

/-- Real-valued subharmonic data on the whole plane, in circle-submean form. -/
structure PlaneSubharmonic (f : ℂ → ℝ) : Prop where
  upper : UpperSemicontinuous f
  integrable : ∀ z r, CircleIntegrable f z r
  submean : ∀ z r, 0 < r → f z ≤ Real.circleAverage f z r

private theorem PlaneSubharmonic.shift_sub_const {f : ℂ → ℝ} (hf : PlaneSubharmonic f)
    (w : ℂ) (a : ℝ) : PlaneSubharmonic (fun z => f (z + w) - a) := by
  have hMap (z : ℂ) (r θ : ℝ) : circleMap z r θ + w = circleMap (z + w) r θ := by
    unfold circleMap
    ring
  have hInt (z : ℂ) (r : ℝ) : CircleIntegrable (fun q => f (q + w)) z r := by
    unfold CircleIntegrable
    simp_rw [hMap]
    exact hf.integrable _ _
  have hAvg (z : ℂ) (r : ℝ) : Real.circleAverage (fun q => f (q + w)) z r = Real.circleAverage f (z + w) r := by
    unfold Real.circleAverage
    simp_rw [hMap]
  refine ⟨?_, ?_, ?_⟩
  · have hu := hf.upper.comp (show Continuous (fun z : ℂ => z + w) from continuous_id.add continuous_const)
    refine upperSemicontinuous_iff.2 fun z y hy => ?_
    have h := hu.upperSemicontinuousAt z (y + a) ((sub_lt_iff_lt_add).mp hy)
    exact h.mono fun q hq => (sub_lt_iff_lt_add).mpr hq
  · intro z r
    exact IntervalIntegrable.sub (hInt z r) (circleIntegrable_const a z r)
  · intro z r hr
    rw [Real.circleAverage_fun_sub (hInt z r) (circleIntegrable_const a z r), hAvg, Real.circleAverage_const]
    exact sub_le_sub_right (hf.submean (z + w) r hr) a

/-- The maximal subharmonic minorant inherits the obstacle's shift bound. -/
theorem salmon_minorant_shift_le {r : ℝ} {V : ℂ → ℝ} (hV : PlaneSubharmonic V)
    (hOb : ∀ z, V z ≤ salmonObstacle r z)
    (hMax : ∀ f : ℂ → ℝ, PlaneSubharmonic f → (∀ z, f z ≤ salmonObstacle r z) → ∀ z, f z ≤ V z)
    (z w : ℂ) : V (z + w) ≤ V z + ‖w‖ := by
  have h := hMax (fun q => V (q + w) - ‖w‖) (hV.shift_sub_const w ‖w‖)
    (fun q => (sub_le_iff_le_add).mpr ((hOb _).trans (salmonObstacle_shift_le r q w))) z
  exact (sub_le_iff_le_add).mp h

/-- The maximal minorant is globally 1-Lipschitz. -/
theorem salmon_minorant_lipschitz {r : ℝ} {V : ℂ → ℝ} (hV : PlaneSubharmonic V)
    (hOb : ∀ z, V z ≤ salmonObstacle r z)
    (hMax : ∀ f : ℂ → ℝ, PlaneSubharmonic f → (∀ z, f z ≤ salmonObstacle r z) → ∀ z, f z ≤ V z) :
    LipschitzWith 1 V := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
  have huv := salmon_minorant_shift_le hV hOb hMax v (u - v)
  have hvu := salmon_minorant_shift_le hV hOb hMax u (v - u)
  rw [show u + (v - u) = v by abel, norm_sub_rev v u] at hvu
  rw [show v + (u - v) = u by abel] at huv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The real-linear functional corresponding to the complex gradient
`Vₓ - i Vᵧ`. -/
def realDifferentialOfComplex (D : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ D)

@[simp]
theorem realDifferentialOfComplex_apply (D v : ℂ) :
    realDifferentialOfComplex D v = (D * v).re := by
  rfl

/-- A 1-Lipschitz real-valued potential has a complex gradient of norm at most one. -/
theorem norm_complexGradient_le_one {V : ℂ → ℝ} {z D : ℂ}
    (hLip : LipschitzWith 1 V) (hD : HasFDerivAt V (realDifferentialOfComplex D) z) :
    ‖D‖ ≤ 1 := by
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hLip
  rw [hD.fderiv, NNReal.coe_one] at h
  have hApp := (realDifferentialOfComplex D).le_opNorm ((starRingEnd ℂ) D)
  have hSqu : ‖D‖ ^ 2 ≤ ‖D‖ := by
    have hEval : ‖realDifferentialOfComplex D ((starRingEnd ℂ) D)‖ = ‖D‖ ^ 2 := by
      rw [realDifferentialOfComplex_apply, Real.norm_eq_abs]
      have heq : D * (starRingEnd ℂ) D = ((‖D‖ ^ 2 : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_pow] using Complex.mul_conj' D
      rw [heq, Complex.ofReal_re, abs_of_nonneg (sq_nonneg ‖D‖)]
    rw [hEval, Complex.norm_conj] at hApp
    exact hApp.trans (mul_le_of_le_one_left (norm_nonneg D) h)
  nlinarith [norm_nonneg D]

/-- The real-axis derivative is the real part of the complex gradient. -/
theorem hasDerivAt_realAxis_of_complexGradient {V : ℂ → ℝ} {W : ℝ → ℝ} {σ : ℝ} {D : ℂ}
    (hσ : 0 < σ) (hEq : ∀ t : ℝ, 0 ≤ t → W t = V (t : ℂ))
    (hD : HasFDerivAt V (realDifferentialOfComplex D) (σ : ℂ)) :
    HasDerivAt W D.re σ := by
  have h : HasFDerivAt (fun t : ℝ => V (t : ℂ))
      ((realDifferentialOfComplex D).comp Complex.ofRealCLM) σ :=
    hD.comp σ Complex.ofRealCLM.hasFDerivAt
  have h' : HasDerivAt (fun t : ℝ => V (t : ℂ)) D.re σ := by
    simpa only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
      realDifferentialOfComplex_apply, mul_one] using h.hasDerivAt
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with t ht
  exact hEq t (le_of_lt ht)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``salmonObstacle_shift_le, ``salmon_minorant_lipschitz, ``norm_complexGradient_le_one,
      ``hasDerivAt_realAxis_of_complexGradient] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
