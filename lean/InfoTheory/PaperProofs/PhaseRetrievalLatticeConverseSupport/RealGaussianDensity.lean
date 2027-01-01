import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianLaws

open MeasureTheory Matrix
open scoped ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The Lebesgue density of an invertible image of a real standard Gaussian vector. -/
theorem stdRealGaussianVec_map_invertible_density {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) :
    (stdRealGaussianVec d).map (fun x => A *ᵥ x) =
      volume.withDensity (fun y => ENNReal.ofReal
        ((2 * Real.pi) ^ (-((d : ℝ) / 2)) * |A.det|⁻¹ *
          Real.exp (-(realEnergy (A⁻¹ *ᵥ y) / 2)))) := by
  have hdet : (Matrix.toLin' A).det ≠ 0 := by rwa [LinearMap.det_toLin']
  let e := ((Matrix.toLin' A).equivOfDetNeZero hdet).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he (x : Fin d → ℝ) : e x = A *ᵥ x := rfl
  have hinv (y : Fin d → ℝ) : e.symm y = A⁻¹ *ᵥ y := by
    apply e.injective
    rw [e.apply_symm_apply, he, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  let g (x : Fin d → ℝ) := ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) / 2)) *
      Real.exp (-(realEnergy x / 2)))
  have hg : Measurable g := by unfold g realEnergy; fun_prop
  have hJ : (volume : Measure (Fin d → ℝ)).map e = ENNReal.ofReal |A.det|⁻¹ • volume := by
    change (volume : Measure (Fin d → ℝ)).map (Matrix.toLin' A) = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, LinearMap.det_toLin', abs_inv]
  have hmp : MeasurePreserving e volume (volume.map e) := ⟨e.measurable, rfl⟩
  have hη : Measurable (fun y => g (e.symm y)) := hg.comp e.symm.measurable
  change (stdRealGaussianVec d).map e = _
  ext s hs
  rw [stdRealGaussianVec_eq_withDensity, Measure.map_apply e.measurable hs,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  change ∫⁻ x in e ⁻¹' s, g x ∂volume = _
  have H := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun y => g (e.symm y)) s
  simp only [e.symm_apply_apply] at H
  rw [H, hJ, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hη]
  refine setLIntegral_congr_fun hs fun y _ => ?_
  rw [hinv]
  dsimp [g]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
