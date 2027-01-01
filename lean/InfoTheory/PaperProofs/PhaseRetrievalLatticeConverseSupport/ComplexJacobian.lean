module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexOrder

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- A complex linear map has real determinant equal to the square of the modulus
    of its complex determinant. -/
theorem complex_real_linear_det {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] (A : E →ₗ[ℂ] E) :
    (A.restrictScalars ℝ).det = ‖A.det‖ ^ 2 := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- Complex linear change of variables, using the real Jacobian. -/
theorem complex_linear_map_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E →ₗ[ℂ] E) (hA : A.det ≠ 0) :
    μ.map A = ENNReal.ofReal ((‖A.det‖ ^ 2)⁻¹) • μ := by
  have hR : (A.restrictScalars ℝ).det ≠ 0 := by
    rw [complex_real_linear_det]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hA)
  change μ.map (A.restrictScalars ℝ) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hR, complex_real_linear_det,
    abs_of_nonneg (by positivity)]

/-- The real square root of the determinant of a realified Hermitian Gram
    operator equals its complex determinant, viewed as a real number. -/
theorem complex_psd_real_det_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hG : G.PosSemidef) :
    Real.sqrt ((Matrix.mulVecLin G).restrictScalars ℝ).det = G.det.re := by
  have hdet : (Matrix.mulVecLin G).det = G.det := LinearMap.det_toLin' G
  rw [complex_real_linear_det, hdet, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hG.det_nonneg
  have hc : (G.det.re : ℂ) = G.det := by apply Complex.ext <;> simp [← him]
  calc
    ‖G.det‖ = ‖(G.det.re : ℂ)‖ := congrArg norm hc.symm
    _ = G.det.re := by rw [Complex.norm_real, Real.norm_of_nonneg hre]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
