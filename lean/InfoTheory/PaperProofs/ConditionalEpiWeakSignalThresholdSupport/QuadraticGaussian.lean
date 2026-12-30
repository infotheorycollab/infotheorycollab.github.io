import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianCharacteristic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real ProbabilityTheory Potential
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q : Measure E} [IsProbabilityMeasure Q]

theorem density_map_equiv (e : E ≃ᵐ E) (f : E → ℝ≥0∞) :
    (volume.withDensity f).map e = (volume.map e).withDensity (f ∘ e.symm) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs, lintegral_map_equiv]
  simp

theorem law_affine_equiv {V W : E → ℝ} (h : Law V Q) (e : E ≃ᵐ E)
    {k : ℝ} (hk : 0 < k) (he : (volume : Measure E).map e = ENNReal.ofReal k • volume)
    (hs : ContDiff ℝ 2 W) (hW : ∀ y, W y = V (e.symm y) - log k) :
    Law W (Q.map e) := by
  refine ⟨hs,?_⟩
  rw [h.density, density_map_equiv, he, withDensity_smul_measure, ← withDensity_smul _ (h.meas.comp e.symm.measurable)]
  congr 1
  ext y
  show ENNReal.ofReal k * ENNReal.ofReal (dens V (e.symm y)) = ENNReal.ofReal (dens W y)
  rw [← ENNReal.ofReal_mul hk.le, dens, dens, hW, neg_sub, exp_sub, exp_log hk, exp_neg,
    div_eq_mul_inv]

theorem complete_square {K : E ≃ₗ[ℝ] E} (hK : K.toLinearMap.IsPositive)
    (a : E) (c : ℝ) (x : E) :
    gaussV K.toLinearMap.toContinuousLinearMap c x + ⟪a,x⟫ =
      (c - (1/2:ℝ) * ⟪a,K.symm a⟫) +
        (1/2:ℝ) * ⟪K (x + K.symm a), x + K.symm a⟫ := by
  have h := hK.isSymmetric x (K.symm a)
  change ⟪K x,K.symm a⟫ = ⟪x,K (K.symm a)⟫ at h
  rw [K.apply_symm_apply, real_inner_comm a x] at h
  change c + (1/2:ℝ) * ⟪K x,x⟫ + ⟪a,x⟫ = _
  rw [map_add, K.apply_symm_apply, inner_add_left, inner_add_right, inner_add_right, h]
  ring

theorem law_quadratic_gaussian {K : E ≃ₗ[ℝ] E} (hK : K.toLinearMap.IsPositive)
    (a : E) (c : ℝ) (h : Law (fun x => gaussV K.toLinearMap.toContinuousLinearMap c x + ⟪a,x⟫) Q) :
    IsGaussian Q := by
  obtain ⟨R,hR,hRK⟩ := factor hK
  let e₁ := MeasurableEquiv.addRight (K.symm a)
  let e₂ := R.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let e := e₁.trans e₂
  let k := |R.toLinearMap.det⁻¹|
  have hk : 0 < k := abs_pos.mpr (inv_ne_zero R.isUnit_det'.ne_zero)
  have hj : (volume : Measure E).map e = ENNReal.ofReal k • volume := by
    rw [show (e : E → E) = e₂ ∘ e₁ from rfl,
      ← Measure.map_map e₂.measurable e₁.measurable]
    change ((volume : Measure E).map (fun x => x + K.symm a)).map R = _
    rw [map_add_right_eq_self]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume R.isUnit_det'.ne_zero
  let c' := c - (1/2:ℝ) * ⟪a,K.symm a⟫ - log k
  have hW (y : E) : gaussV (roundOp 1) c' y =
      gaussV K.toLinearMap.toContinuousLinearMap c (e.symm y) + ⟪a,e.symm y⟫ - log k := by
    rw [complete_square hK]
    have ht : e.symm y + K.symm a = R.symm y := by
      change R.symm y + -(K.symm a) + K.symm a = _
      abel
    rw [ht]
    have hv : K (R.symm y) = R y := by
      have he := LinearMap.congr_fun hRK (R.symm y)
      simpa only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using he.symm
    have hi := hR.isSymmetric y (R.symm y)
    change ⟪R y,R.symm y⟫ = ⟪y,R (R.symm y)⟫ at hi
    rw [hv, hi, R.apply_symm_apply, gaussV, round_form, one_mul]
    try simp only [c']
    ring
  have hs' : ContDiff ℝ 2 (gaussV (roundOp (E := E) 1) c') := by
    unfold gaussV
    exact contDiff_const.add (contDiff_const.mul
      ((form (roundOp (E := E) 1)).contDiff.clm_apply contDiff_id))
  have hround := law_affine_equiv h e hk hj hs' hW
  have hprob : IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  letI := hprob
  have hstd := round_standard hround
  haveI : IsGaussian (Q.map e) := hstd ▸ inferInstance
  have hback : ((Q.map e).map R.symm).map (fun x => x - K.symm a) = Q := by
    have hR' : Measurable (R.symm : E → E) := R.symm.toContinuousLinearEquiv.continuous.measurable
    have hs : Measurable (fun x : E => x - K.symm a) := measurable_id.sub measurable_const
    rw [Measure.map_map hR' e.measurable, Measure.map_map hs (hR'.comp e.measurable)]
    have hc : ((fun x : E => x - K.symm a) ∘ ((R.symm : E → E) ∘ e)) = id := by
      funext x
      change R.symm (R (x + K.symm a)) - K.symm a = x
      rw [R.symm_apply_apply, add_sub_cancel_right]
    rw [hc, Measure.map_id]
  haveI : IsGaussian ((Q.map e).map R.symm) :=
    isGaussian_map_of_measurable (L := R.symm.toLinearMap.toContinuousLinearMap)
      R.symm.toContinuousLinearEquiv.continuous.measurable
  exact hback ▸ inferInstance

open Lean in
run_cmd do
  for n in #[``density_map_equiv, ``law_affine_equiv, ``complete_square, ``law_quadratic_gaussian] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
