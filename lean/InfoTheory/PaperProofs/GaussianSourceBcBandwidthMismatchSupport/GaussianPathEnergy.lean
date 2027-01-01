import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEntropyDeficit
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEstimators

/-! Energy of a Gaussian channel observation rescaled to unit reference variance. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn out noise_sqn noise_second noise_scale)

/-- The affine Gaussian mixture has the advertised convolution law. -/
theorem gaussianMehler_map_eq_output {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (a b : ℝ) :
    (μ.prod (awgnNoise n 1)).map
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => a • p.1 + b • p.2) =
        out (μ.map (fun u => a • u)) (b ^ 2) := by
  have hA : MeasurePreserving (fun x : Fin n → ℝ => a • x) μ
      (μ.map (fun x => a • x)) := ⟨by fun_prop, rfl⟩
  have hB : MeasurePreserving (fun x : Fin n → ℝ => b • x) (awgnNoise n 1)
      (awgnNoise n (b ^ 2)) := ⟨by fun_prop, by rw [noise_scale _ zero_le_one, mul_one]⟩
  have hProd := hA.prod hB
  unfold out Measure.conv
  rw [← hProd.map_eq, Measure.map_map (by fun_prop) hProd.measurable]
  rfl

/-- The two energy contributions add, since the standard Gaussian noise
has mean zero and is independent of the input. -/
theorem gaussianMehler_energy {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : Integrable sqn μ) (a b : ℝ) :
    (∫ y, sqn y ∂out (μ.map (fun x => a • x)) (b ^ 2)) =
      a ^ 2 * (∫ x, sqn x ∂μ) + b ^ 2 * (n : ℝ) := by
  let ν := awgnNoise n 1
  let X (p : (Fin n → ℝ) × (Fin n → ℝ)) := a • p.1
  let W (p : (Fin n → ℝ) × (Fin n → ℝ)) := b • p.2
  have hX : Measurable X := measurable_fst.const_smul a
  have hW : Measurable W := measurable_snd.const_smul b
  have hX₂ : Integrable (fun p => vecNormSq (X p)) (μ.prod ν) := by
    simp_rw [X, vecNormSq_smul]
    exact ((hμ.const_mul _).comp_fst ν)
  have hW₂ : Integrable (fun p => vecNormSq (W p)) (μ.prod ν) := by
    simp_rw [W, vecNormSq_smul]
    exact (((noise_sqn (n := n) 1).const_mul _).comp_snd μ)
  have hW₀ (i : Fin n) : (∫ p, W p i ∂μ.prod ν) = 0 := by
    simp only [W, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_fun_snd (fun y : Fin n → ℝ => y i)]
    simp only [ν, awgnNoise_integral_coord, smul_zero, mul_zero]
  have hIndep : IndepFun X W (μ.prod ν) :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).comp
      (measurable_const_smul _) (measurable_const_smul _)
  rw [← gaussianMehler_map_eq_output μ a b]
  change (∫ y, sqn y ∂(μ.prod ν).map (X + W)) = _
  rw [integral_map (hX.add hW).aemeasurable GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable]
  change (∫ p, vecNormSq (X p + W p) ∂μ.prod ν) = _
  rw [integral_vecNormSq_add_of_independent hX hW hIndep hX₂ hW₂ hW₀]
  simp_rw [X, W, vecNormSq_smul, integral_const_mul]
  have hνEnergy : (∫ y, vecNormSq y ∂ν) = (n : ℝ) :=
    (noise_second (n := n) zero_le_one).trans (mul_one _)
  simp only [integral_fun_fst (μ := μ) (ν := ν) (fun x : Fin n → ℝ => vecNormSq x),
    integral_fun_snd (μ := μ) (ν := ν) (fun y : Fin n → ℝ => vecNormSq y),
    probReal_univ, one_smul, hνEnergy] <;> rfl

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
