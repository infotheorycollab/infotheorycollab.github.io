import InfoTheory.Core.GaussianOperational
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Matrix.PosDef

/-! Nonzero linear functionals of the standard Gaussian have no atoms. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MeasureTheory ProbabilityTheory Matrix InnerProductSpace

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The standard Gaussian assigns an affine hyperplane of a nonzero linear
functional probability zero. -/
theorem awgnNoise_measure_dotProduct_eq_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) (c : ℝ) :
    (awgnNoise k 1) {x | v ⬝ᵥ x = c} = 0 := by
  let E := EuclideanSpace ℝ (Fin k)
  let T : (Fin k → ℝ) → E := WithLp.toLp 2
  let L : StrongDual ℝ E := innerSL ℝ (T v)
  have hT : Measurable T := (PiLp.continuous_toLp 2 fun _ : Fin k => ℝ).measurable
  have hStd : (awgnNoise k 1).map T = stdGaussian E := by
    simpa [awgnNoise, T, E] using (map_pi_eq_stdGaussian (ι := Fin k))
  have hL (x : Fin k → ℝ) : L (T x) = v ⬝ᵥ x := by
    rw [show L (T x) = ⟪T v, T x⟫_ℝ from rfl]
    rw [PiLp.inner_apply]
    simp [T, Real.inner_apply, dotProduct, mul_comm]
  have hNe : L ≠ 0 := by
    intro h
    have h0 : L (T v) = 0 := by simp [h]
    exact hv (dotProduct_self_eq_zero.mp ((hL v).symm.trans h0))
  have hVar : 0 < Var[L; stdGaussian E] := by
    rw [variance_dual_stdGaussian]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hNe)
  let a := ∫ x, L x ∂stdGaussian E
  let b := (Var[L; stdGaussian E]).toNNReal
  have hb : b ≠ 0 := (Real.toNNReal_pos.mpr hVar).ne'
  have hDist : (awgnNoise k 1).map (fun x => v ⬝ᵥ x) = gaussianReal a b := by
    have hEq : (fun x => v ⬝ᵥ x) = L ∘ T := funext fun x => (hL x).symm
    rw [hEq, ← Measure.map_map L.continuous.measurable hT, hStd, IsGaussian.map_eq_gaussianReal]
  have hFun : Measurable (fun x : Fin k → ℝ => v ⬝ᵥ x) := by
    unfold dotProduct
    fun_prop
  have hZero : (gaussianReal a b) {c} = 0 :=
    (gaussianReal_absolutelyContinuous a hb) (measure_singleton (μ := volume) c)
  rw [← hDist, Measure.map_apply hFun (measurableSet_singleton c)] at hZero
  exact hZero

/-- A law absolutely continuous with respect to the standard Gaussian
has positive-definite covariance whenever its second moments are finite. -/
theorem covariance_posDef_of_ac_awgnNoise {k : ℕ} {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (hAc : μ ≪ awgnNoise k 1)
    (hX : ∀ i : Fin k, MemLp (fun x : Fin k → ℝ => x i) 2 μ) :
    (show Matrix (Fin k) (Fin k) ℝ from fun i j =>
      cov[fun x : Fin k → ℝ => x i, fun x : Fin k → ℝ => x j; μ]).PosDef := by
  let A : Matrix (Fin k) (Fin k) ℝ := fun i j =>
    cov[fun x : Fin k → ℝ => x i, fun x : Fin k → ℝ => x j; μ]
  change A.PosDef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (funext fun i => funext fun j => ?_) ?_
  · change A j i = A i j
    exact covariance_comm _ _
  · intro v hv
    let L (x : Fin k → ℝ) := v ⬝ᵥ x
    have hLp : MemLp L 2 μ :=
      memLp_finsetSum Finset.univ fun i _ => (hX i).const_mul (v i)
    have hQ : Var[L; μ] = v ⬝ᵥ (A *ᵥ v) := by
      change Var[fun x : Fin k → ℝ => ∑ j, v j * x j; μ] = _
      rw [variance_fun_sum (fun j => (hX j).const_mul (v j))]
      simp only [covariance_const_mul_left, covariance_const_mul_right, A,
        dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [star_trivial, ← hQ]
    apply lt_of_le_of_ne (variance_nonneg (X := L) (μ := μ))
    intro hZero
    let c := ∫ x, L x ∂μ
    have hEqual : ∀ᵐ x ∂μ, L x = c := ae_eq_integral_of_variance_eq_zero hLp hZero.symm
    have hNull : μ {x | L x = c} = 0 := hAc (awgnNoise_measure_dotProduct_eq_zero hv c)
    have hUnequal : ∀ᵐ x ∂μ, L x ≠ c := by
      rw [ae_iff]
      simpa only [not_not] using hNull
    have hFalse : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hEqual, hUnequal] with x hx hx'
      exact hx' hx
    rw [ae_iff] at hFalse
    simpa using hFalse

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
