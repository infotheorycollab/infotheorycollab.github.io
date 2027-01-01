import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.CovarianceBilin
import Lean.Util.CollectAxioms

/-! Diagonalize a Gaussian law in an orthonormal basis, allowing singular covariance
and nonzero means. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]

/-- The coordinates in the orthonormal basis of the centered covariance operator are
independent Gaussian variables. Their exact variances are nonnegative eigenvalues. -/
theorem gaussian_covariance_coordinates (μ : Measure E) [IsGaussian μ] {n : ℕ}
    (hn : Module.finrank ℝ E = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (q : Fin n → ℝ), (∀ i, 0 ≤ q i) ∧
      μ.map (fun x i => ⟪b i, x⟫_ℝ) =
        Measure.pi (fun i => gaussianReal (∫ x, ⟪b i, x⟫_ℝ ∂μ) (q i).toNNReal) ∧
      (∀ x, ∑ i, (⟪b i, x⟫_ℝ) ^ 2 = ‖x‖ ^ 2) ∧
      (∑ i, q i) ≤ ∫ x, ‖x‖ ^ 2 ∂μ := by
  let T : E →L[ℝ] E := continuousLinearMapOfBilin (covarianceBilin μ)
  have hsym : T.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ
    rw [← real_inner_comm x (T y)]
    simp only [T, continuousLinearMapOfBilin_apply]
    exact covarianceBilin_comm x y
  let b := hsym.eigenvectorBasis hn
  let q := hsym.eigenvalues hn
  let L := (b.repr.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))).toContinuousLinearMap
  let X (i : Fin n) (x : E) := ⟪b i, x⟫_ℝ
  have hL : (fun x i => X i x) = L := by
    funext x i
    exact (b.repr_apply_apply x i).symm
  have hGaussian : HasGaussianLaw (fun x i => X i x) μ := by
    rw [hL]
    exact IsGaussian.hasGaussianLaw_id.map_of_measurable L L.continuous.measurable
  have hMeasurable (i : Fin n) : AEMeasurable (X i) μ := by
    exact ((measurable_pi_apply i).comp (show Measurable (fun x j => X j x) by
      rw [hL]
      exact L.continuous.measurable)).aemeasurable
  have hCov (i j : Fin n) : cov[X i, X j; μ] = q i * ⟪b i, b j⟫_ℝ := by
    change cov[(fun x => ⟪b i, x⟫_ℝ), (fun x => ⟪b j, x⟫_ℝ); μ] = _
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      ← continuousLinearMapOfBilin_apply]
    change ⟪T.toLinearMap (b i), b j⟫_ℝ = _
    rw [show T.toLinearMap (b i) = q i • b i from hsym.apply_eigenvectorBasis hn i,
      real_inner_smul_left]
  have hvar (i : Fin n) : variance (X i) μ = q i := by
    rw [← covariance_self (hMeasurable i), hCov, (orthonormal_iff_ite.1 b.orthonormal) i i, if_pos rfl,
      mul_one]
  have hind := hGaussian.iIndepFun_of_covariance_eq_zero (fun i j hij => by
    rw [hCov, (orthonormal_iff_ite.1 b.orthonormal) i j, if_neg hij, mul_zero])
  have hParseval (x : E) : ∑ i, (⟪b i, x⟫_ℝ) ^ 2 = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right x
  refine ⟨b, q, ?_, ?_, hParseval, ?_⟩
  · intro i
    rw [← hvar i]
    exact variance_nonneg _ _
  · rw [show μ.map (fun x i => ⟪b i, x⟫_ℝ) = μ.map (fun x i => X i x) from rfl,
      hind.map_fun_eq_pi_map hMeasurable]
    congr 1
    funext i
    rw [(hGaussian.eval i).map_eq_gaussianReal, hvar]
  · have hMem (i : Fin n) : MemLp (X i) 2 μ :=
      IsGaussian.memLp_two_id.const_inner (b i)
    have hInt (i : Fin n) : Integrable (fun x => (X i x) ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hMem i).aestronglyMeasurable).mp (hMem i)
    calc
      _ ≤ ∑ i, ∫ x, (X i x) ^ 2 ∂μ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hvar i]
        exact variance_le_expectation_sq (hMem i).aestronglyMeasurable
      _ = ∫ x, ‖x‖ ^ 2 ∂μ := by
        rw [← integral_finsetSum Finset.univ (fun i _ => hInt i)]
        exact integral_congr_ae (Filter.Eventually.of_forall hParseval)

open Lean in
run_cmd do
  let decl := ``gaussian_covariance_coordinates
  let extra := (← Lean.collectAxioms decl).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
