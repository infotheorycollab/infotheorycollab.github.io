import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Gaussian halfspace probabilities for finite AWGN constellations. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal RealInnerProductSpace

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

theorem continuous_innerProd_right {n : ℕ} (x : Fin n → ℝ) :
    Continuous (innerProd x) := by
  unfold innerProd
  exact continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (continuous_apply i))

/-- The projection of unit product Gaussian noise along (v) is a centered
Gaussian of variance (|v|^2). -/
theorem awgnRefLaw_map_innerProd {n : ℕ} (v : Fin n → ℝ) :
    (awgnRefLaw n 1).map (innerProd v) = gaussianReal 0 (sqNorm v).toNNReal := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ (toLp 2 v)
  have hL : innerProd v = L ∘ (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    funext z
    simp [L, innerProd, PiLp.inner_apply, mul_comm]
  have hLnorm : ‖L‖ ^ 2 = sqNorm v := by
    rw [show ‖L‖ = ‖toLp 2 v‖ from innerSL_apply_norm ℝ (toLp 2 v),
      EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hL, ← Measure.map_map L.continuous.measurable (by fun_prop)]
  simp only [awgnRefLaw, Real.toNNReal_one, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hLnorm]

/-- An upper halfspace perpendicular to (v) has the tail probability of the
corresponding standardized threshold, when (v) has positive squared norm. -/
theorem awgnRefLaw_real_innerProd_ge {n : ℕ} (v : Fin n → ℝ) (hv : 0 < sqNorm v) (t : ℝ) :
    (awgnRefLaw n 1).real {z | t ≤ innerProd v z} = Q_tail (t / Real.sqrt (sqNorm v)) := by
  let σ := Real.sqrt (sqNorm v)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hScale : (gaussianReal 0 1).map (fun z : ℝ => σ * z) =
      gaussianReal 0 (sqNorm v).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    change σ ^ 2 = ((sqNorm v).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hv.le, Real.sq_sqrt hv.le]
  have hPre : (fun z : ℝ => σ * z) ⁻¹' Ici t = Ici (t / σ) := by
    ext z
    change t ≤ σ * z ↔ t / σ ≤ z
    exact (div_le_iff₀' hσ).symm
  change (awgnRefLaw n 1).real ((innerProd v) ⁻¹' Ici t) = _
  rw [← map_measureReal_apply (continuous_innerProd_right v).measurable measurableSet_Ici,
    awgnRefLaw_map_innerProd, ← hScale, map_measureReal_apply (by fun_prop) measurableSet_Ici, hPre]
  rfl

/-- A positive-variance projection puts zero probability on the boundary of
the halfspace. -/
theorem awgnRefLaw_real_innerProd_gt {n : ℕ} (v : Fin n → ℝ) (hv : 0 < sqNorm v) (t : ℝ) :
    (awgnRefLaw n 1).real {z | t < innerProd v z} = Q_tail (t / Real.sqrt (sqNorm v)) := by
  have hVar : (sqNorm v).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  letI := nullSingletonClass_gaussianReal (μ := 0) hVar
  calc
    _ = ((awgnRefLaw n 1).map (innerProd v)).real (Ioi t) :=
      (map_measureReal_apply (continuous_innerProd_right v).measurable measurableSet_Ioi).symm
    _ = ((awgnRefLaw n 1).map (innerProd v)).real (Ici t) := by
      rw [awgnRefLaw_map_innerProd, measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici]
    _ = _ := by
      rw [map_measureReal_apply (continuous_innerProd_right v).measurable measurableSet_Ici]
      exact awgnRefLaw_real_innerProd_ge v hv t

theorem Q_tail_zero : Q_tail 0 = 1 / 2 := by
  let ν : Measure ℝ := gaussianReal 0 1
  letI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hLeft : ν.real (Iio 0) = ν.real (Ici 0) := by
    calc
      _ = ν.real (Iic 0) := by rw [measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]
      _ = (ν.map (fun x : ℝ => -x)).real (Ici 0) := by
        rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
        congr 1
        ext x
        change x ≤ 0 ↔ 0 ≤ -x
        exact neg_nonneg.symm
      _ = _ := by simp [ν, gaussianReal_map_neg]
  have hSplit := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Ici (a := (0 : ℝ)))
  rw [compl_Ici, hLeft, probReal_univ] at hSplit
  change ν.real (Ici 0) = _
  linarith

/-- The difference of the two log likelihoods at the first codeword plus noise. -/
theorem awgn_score_sub_eq_innerProd {n : ℕ} (x y z : Fin n → ℝ) :
    awgnBlockLLR 1 1 y (x + z) - awgnBlockLLR 1 1 x (x + z) =
      innerProd (y - x) z - sqDist x y / 2 := by
  have h (u : Fin n → ℝ) : awgnBlockLLR 1 1 u (x + z) =
      innerProd u (x + z) - sqNorm u / 2 := by
    simp only [awgnBlockLLR, InfoTheory.PaperProofs.AwgnZeroRateConverse.letterLLR_eq,
      innerProd, sqNorm, Finset.sum_sub_distrib, Finset.sum_div]
  rw [h x, h y]
  unfold innerProd sqNorm sqDist
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The likelihood ordering of two codewords at an output generated by the
first is a halfspace in the centered noise coordinates. -/
theorem awgn_score_le_iff_innerProd_ge {n : ℕ} (x y z : Fin n → ℝ) :
    awgnBlockLLR 1 1 x (x + z) ≤ awgnBlockLLR 1 1 y (x + z) ↔
      sqDist x y / 2 ≤ innerProd (y - x) z := by
  have h := awgn_score_sub_eq_innerProd x y z
  constructor <;> intro hi <;> linarith

theorem awgn_score_lt_iff_innerProd_gt {n : ℕ} (x y z : Fin n → ℝ) :
    awgnBlockLLR 1 1 x (x + z) < awgnBlockLLR 1 1 y (x + z) ↔
      sqDist x y / 2 < innerProd (y - x) z := by
  have h := awgn_score_sub_eq_innerProd x y z
  constructor <;> intro hi <;> linarith

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
