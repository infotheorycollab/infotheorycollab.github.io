import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCoordinateEntropy
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! The Gaussian-reference relative entropy bound in terms of a covariance determinant. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped MeasureTheory ProbabilityTheory Matrix InnerProductSpace ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn measurable_sqn)

/-- A centered comparison is unnecessary: rotating in a covariance eigenbasis
preserves both the Gaussian reference and the input's uncentered energy. -/
theorem gaussian_kl_ge_covarianceDet {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hX : ∀ i : Fin k, MemLp (fun x : Fin k → ℝ => x i) 2 μ)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (hCov : ∀ i j : Fin k, A i j = cov[fun x : Fin k → ℝ => x i, fun x : Fin k → ℝ => x j; μ])
    (hFin : klDiv μ (awgnNoise k 1) ≠ ∞) :
    (∫ x, sqn x ∂μ) - (k : ℝ) - Real.log A.det ≤ 2 * (klDiv μ (awgnNoise k 1)).toReal := by
  let b := hA.isHermitian.eigenvectorBasis
  let E := EuclideanSpace ℝ (Fin k)
  let T : (Fin k → ℝ) → E := WithLp.toLp 2
  let F : E → (Fin k → ℝ) := WithLp.ofLp
  let R : (Fin k → ℝ) → (Fin k → ℝ) := F ∘ b.repr ∘ T
  let ν := μ.map R
  have hT : Measurable T := (PiLp.continuous_toLp 2 fun _ : Fin k => ℝ).measurable
  have hF : Measurable F := (PiLp.continuous_ofLp 2 fun _ : Fin k => ℝ).measurable
  have hR : Measurable R := hF.comp (b.repr.continuous.measurable.comp hT)
  have hStd : (awgnNoise k 1).map T = stdGaussian E := by
    simpa [awgnNoise, T, E] using (map_pi_eq_stdGaussian (ι := Fin k))
  have hRef : (awgnNoise k 1).map R = awgnNoise k 1 := by
    unfold R
    rw [← Measure.map_map hF (b.repr.continuous.measurable.comp hT),
      ← Measure.map_map b.repr.continuous.measurable hT, hStd, stdGaussian_map,
      ← hStd, Measure.map_map hF hT]
    change (awgnNoise k 1).map id = _
    exact Measure.map_id
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have hDPI : klDiv ν (awgnNoise k 1) ≤ klDiv μ (awgnNoise k 1) := by
    simpa only [ν, hRef] using klDiv_map_le μ (awgnNoise k 1) hR
  have hνFin := (hDPI.trans_lt (lt_top_iff_ne_top.mpr hFin)).ne
  have hRcoord (x : Fin k → ℝ) (i : Fin k) : R x i = ∑ j, (b i) j * x j := by
    change (b.repr (T x)) i = _
    rw [b.repr_apply_apply, PiLp.inner_apply]
    simp [T, Real.inner_apply, mul_comm]
  have hXν (i : Fin k) : MemLp (fun x : Fin k → ℝ => x i) 2 ν := by
    rw [memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hR.aemeasurable]
    change MemLp (fun x => R x i) 2 μ
    simp_rw [hRcoord]
    exact memLp_finsetSum Finset.univ fun j _ => (hX j).const_mul ((b i) j)
  have hVar (i : Fin k) :
      Var[fun x : Fin k → ℝ => x i; ν] = hA.isHermitian.eigenvalues i := by
    let v : Fin k → ℝ := ⇑(b i)
    rw [variance_map (measurable_pi_apply i).aemeasurable hR.aemeasurable]
    change Var[fun x => R x i; μ] = _
    simp_rw [hRcoord]
    have hQ : Var[fun x : Fin k → ℝ => ∑ j, v j * x j; μ] = v ⬝ᵥ (A *ᵥ v) := by
      rw [variance_fun_sum (fun j => (hX j).const_mul (v j))]
      simp only [covariance_const_mul_left, covariance_const_mul_right, ← hCov,
        dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    change Var[fun x : Fin k → ℝ => ∑ j, v j * x j; μ] = _
    rw [hQ, show A *ᵥ v = hA.isHermitian.eigenvalues i • v from
      hA.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
    have hv : v ⬝ᵥ v = 1 := by
      simpa only [v, dotProduct, b.orthonormal.norm_eq_one, one_pow, pow_two, one_mul] using
        (EuclideanSpace.real_norm_sq_eq (b i)).symm
    rw [hv, mul_one]
  have hNorm (x : Fin k → ℝ) : sqn (R x) = sqn x := by
    calc
      _ = ‖b.repr (T x)‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      _ = ‖T x‖ ^ 2 := by rw [b.repr.norm_map]
      _ = _ := EuclideanSpace.real_norm_sq_eq _
  have hEnergy : (∫ x, sqn x ∂ν) = ∫ x, sqn x ∂μ := by
    rw [integral_map hR.aemeasurable measurable_sqn.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hNorm)
  have hDet : Real.log A.det = ∑ i, Real.log (hA.isHermitian.eigenvalues i) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    exact Real.log_prod (s := Finset.univ) (fun i _ => (hA.eigenvalues_pos i).ne')
  have hVarPos (i : Fin k) : 0 < Var[fun x : Fin k → ℝ => x i; ν] := by
    rw [hVar]
    exact hA.eigenvalues_pos i
  have hCompare := gaussian_kl_ge_coordinateVariances ν hXν hVarPos hνFin
  simp_rw [hEnergy, hVar, ← hDet] at hCompare
  exact hCompare.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hFin hDPI) (by norm_num))

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
