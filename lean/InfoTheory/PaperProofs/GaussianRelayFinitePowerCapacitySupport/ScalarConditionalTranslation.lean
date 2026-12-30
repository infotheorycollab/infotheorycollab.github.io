import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayMixedHistory

/-! The fixed Gaussian reference agrees with real conditional differential entropy. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open InfoTheory InfoTheory.Bridge MimoIcConstantDof RdpFisherWassersteinLaw

variable {Γ : Type*} [MeasurableSpace Γ]

private theorem gaussian_reference_density (ν : Measure Γ) [IsProbabilityMeasure ν] :
    ν.prod (gaussianReal 0 1) = (ν.prod (volume : Measure ℝ)).withDensity
      (fun p ↦ ENNReal.ofReal (gaussianPdf1D 1 p.2)) := by
  have hNoise : gaussianReal 0 1 = volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPdf1D 1 y)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    congr 1
    funext y
    simpa only [Real.toNNReal_one] using gaussianPDF_eq_ofReal_gaussianPdf1D (show (0 : ℝ) ≤ 1 by norm_num) y
  rw [hNoise]
  exact prod_withDensity_right (by unfold gaussianPdf1D; fun_prop)

private theorem gaussian_reference_equivalent (ν : Measure Γ) [IsProbabilityMeasure ν] :
    ν.prod (volume : Measure ℝ) ≪ ν.prod (gaussianReal 0 1) ∧
      ν.prod (gaussianReal 0 1) ≪ ν.prod (volume : Measure ℝ) := by
  let V := ν.prod (volume : Measure ℝ)
  let q : Γ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (gaussianPdf1D 1 p.2)
  have hQ : ν.prod (gaussianReal 0 1) = V.withDensity q := gaussian_reference_density ν
  have hq : Measurable q := by unfold q gaussianPdf1D; fun_prop
  rw [hQ]
  refine ⟨Measure.AbsolutelyContinuous.mk ?_, withDensity_absolutelyContinuous V q⟩
  intro S hS hZero
  rw [withDensity_apply _ hS, lintegral_eq_zero_iff hq] at hZero
  have hFalse : ∀ᵐ p ∂V.restrict S, False := hZero.mono fun p hp ↦
    (ENNReal.ofReal_pos.mpr (gaussianPdf1D_pos zero_lt_one p.2)).ne' hp
  simpa [ae_iff] using (ae_restrict_iff' hS).mp hFalse

private theorem gaussian_reference_llr (P : Measure (Γ × ℝ)) [IsProbabilityMeasure P]
    (hAC : P ≪ P.fst.prod (volume : Measure ℝ)) :
    let V := P.fst.prod (volume : Measure ℝ)
    let Q := P.fst.prod (gaussianReal 0 1)
    llr P V =ᵐ[P] fun p ↦ llr P Q p - unitGaussianCost p.2 := by
  intro V Q
  obtain ⟨hVQ, hQV⟩ := gaussian_reference_equivalent P.fst
  have hChain := llr_chain P Q V (hAC.trans hVQ) hQV
  have hRef : llr Q V =ᵐ[P] fun p ↦ -unitGaussianCost p.2 := by
    let q : Γ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (gaussianPdf1D 1 p.2)
    have hq : Measurable q := by unfold q gaussianPdf1D; fun_prop
    rw [show Q = V.withDensity q from gaussian_reference_density P.fst]
    filter_upwards [hAC (llr_withDensity V hq)] with p hp
    rw [hp]
    change Real.log (ENNReal.ofReal (gaussianPdf1D 1 p.2)).toReal = -unitGaussianCost p.2
    rw [ENNReal.toReal_ofReal (gaussianPdf1D_pos zero_lt_one p.2).le, log_gaussianPdf1D zero_lt_one]
    unfold unitGaussianCost
    simp only [mul_one]
    ring
  filter_upwards [hChain, hRef] with p h₁ h₂
  rw [h₁, Pi.add_apply, h₂, sub_eq_add_neg]

/-- Finite conditional Gaussian-reference cost and second moment give the exact
conditional differential entropy relative to Lebesgue measure. -/
theorem conditional_unitGaussian_entropy_eq_entropyRelativeTo
    (P : Measure (Γ × ℝ)) [IsProbabilityMeasure P]
    (hKL : conditionalReferenceKL P (gaussianReal 0 1) ≠ ⊤)
    (hMoment : Integrable (fun p : Γ × ℝ ↦ p.2 ^ 2) P) :
    let V := P.fst.prod (volume : Measure ℝ)
    P ≪ V ∧ Integrable (llr P V) P ∧
      conditionalReferenceEntropy P (gaussianReal 0 1) unitGaussianCost = entropyRelativeTo P V := by
  intro V
  obtain ⟨hPQ, hIntQ⟩ := klDiv_ne_top_iff.mp hKL
  have hPV : P ≪ V := hPQ.trans (gaussian_reference_equivalent P.fst).2
  have hCost : Integrable (fun p : Γ × ℝ ↦ unitGaussianCost p.2) P :=
    integrable_unitGaussianCost (y := Prod.snd) hMoment
  have hLlr := gaussian_reference_llr P hPV
  refine ⟨hPV, (hIntQ.sub hCost).congr hLlr.symm, ?_⟩
  have hCross : (∫ x, unitGaussianCost x ∂P.snd) = ∫ p, unitGaussianCost p.2 ∂P :=
    integral_map measurable_snd.aemeasurable measurable_unitGaussianCost.aestronglyMeasurable
  unfold conditionalReferenceEntropy conditionalReferenceKL entropyRelativeTo
  rw [hCross, toReal_klDiv_of_measure_eq hPQ (by simp), integral_congr_ae hLlr,
    integral_sub hIntQ hCost]
  ring

/-- The same reference divergence is finite if the second moment and the
log density relative to conditional Lebesgue measure are integrable. -/
theorem conditional_unitGaussian_kl_finite_of_entropy
    (P : Measure (Γ × ℝ)) [IsProbabilityMeasure P]
    (hAC : P ≪ P.fst.prod (volume : Measure ℝ))
    (hEnt : Integrable (llr P (P.fst.prod (volume : Measure ℝ))) P)
    (hMoment : Integrable (fun p : Γ × ℝ ↦ p.2 ^ 2) P) :
    conditionalReferenceKL P (gaussianReal 0 1) ≠ ⊤ := by
  have hPQ := hAC.trans (gaussian_reference_equivalent P.fst).1
  have hAdd := hEnt.add (integrable_unitGaussianCost (y := Prod.snd) hMoment)
  refine klDiv_ne_top hPQ (hAdd.congr ?_)
  filter_upwards [gaussian_reference_llr P hAC] with p hp
  change llr P (P.fst.prod volume) p + unitGaussianCost p.2 = llr P (P.fst.prod (gaussianReal 0 1)) p
  rw [hp, sub_add_cancel]

/-- Independent unit Gaussian noise has its usual entropy under any conditioning. -/
theorem conditional_unitGaussian_entropy_of_indep {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Γ) (z : Ω → ℝ)
    (hv : Measurable v) (hz : Measurable z) (hInd : IndepFun v z μ)
    (hNoise : μ.map z = gaussianReal 0 1) :
    let P := μ.map (fun p ↦ (v p, z p))
    conditionalReferenceKL P (gaussianReal 0 1) = 0 ∧
      conditionalReferenceEntropy P (gaussianReal 0 1) unitGaussianCost = (Real.log (2 * Real.pi) + 1) / 2 := by
  intro P
  let Q := gaussianReal 0 1
  let γ := μ.map v
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hLaw : P = γ.prod Q := (hInd.map_prod_eq_prod_map_map hv.aemeasurable hz.aemeasurable).trans
    (congrArg (fun q ↦ γ.prod q) hNoise)
  have hKL : conditionalReferenceKL P Q = 0 := by
    rw [conditionalReferenceKL, hLaw, Measure.fst_prod, klDiv_self]
  refine ⟨hKL, ?_⟩
  have hInt : Integrable (fun y : ℝ ↦ y ^ 2) Q := (memLp_id_gaussianReal 2).integrable_sq
  have hVar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hVar
  have hSecond : ∫ y : ℝ, y ^ 2 ∂Q = 1 := by simpa [Q] using hVar
  change conditionalReferenceEntropy P Q unitGaussianCost = _
  unfold conditionalReferenceEntropy
  rw [hKL, ENNReal.toReal_zero, sub_zero, hLaw, Measure.snd_prod]
  unfold unitGaussianCost
  rw [integral_div, integral_add (integrable_const _) hInt, integral_const, hSecond]
  simp

private def shiftEquiv (b : Γ → ℝ) (hb : Measurable b) : (Γ × ℝ) ≃ᵐ Γ × ℝ where
  toFun p := (p.1, p.2 + b p.1)
  invFun p := (p.1, p.2 - b p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hb.comp measurable_fst))

/-- Shifting a scalar observation by a function of the conditioning variable
preserves its conditional entropy. The two finite second-moment bounds suffice
to derive the shifted reference KL from the original finite KL. -/
theorem conditional_unitGaussian_entropy_translate (P : Measure (Γ × ℝ)) [IsProbabilityMeasure P]
    (b : Γ → ℝ) (hb : Measurable b) (hKL : conditionalReferenceKL P (gaussianReal 0 1) ≠ ⊤)
    (hMoment : Integrable (fun p : Γ × ℝ ↦ p.2 ^ 2) P)
    (hShiftMoment : Integrable (fun p : Γ × ℝ ↦ (p.2 + b p.1) ^ 2) P) :
    let T := P.map (fun p ↦ (p.1, p.2 + b p.1))
    conditionalReferenceKL T (gaussianReal 0 1) ≠ ⊤ ∧
      conditionalReferenceEntropy T (gaussianReal 0 1) unitGaussianCost =
        conditionalReferenceEntropy P (gaussianReal 0 1) unitGaussianCost := by
  intro T
  let e := shiftEquiv b hb
  let V := P.fst.prod (volume : Measure ℝ)
  have hT : T = P.map e := rfl
  have : IsProbabilityMeasure T := hT.symm ▸
    ((Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr (inferInstance : IsProbabilityMeasure P))
  have hFst : T.fst = P.fst := by
    rw [hT, Measure.fst, Measure.map_map measurable_fst e.measurable]
    rfl
  have hPres : V.map e = V := by
    apply Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have heF : Measurable (fun a : Γ × ℝ ↦ f (e a)) := hf.comp e.measurable
    rw [lintegral_map hf e.measurable, show V = P.fst.prod (volume : Measure ℝ) from rfl,
      lintegral_prod _ heF.aemeasurable, lintegral_prod _ hf.aemeasurable]
    apply lintegral_congr
    intro t
    change (∫⁻ y, f (t, y + b t)) = ∫⁻ y, f (t, y)
    have hfSlice : Measurable (fun y : ℝ ↦ f (t, y)) := hf.comp (measurable_const.prodMk measurable_id)
    have h := lintegral_map (μ := (volume : Measure ℝ)) hfSlice (measurable_add_const (b t))
    rw [(measurePreserving_add_right (volume : Measure ℝ) (b t)).map_eq] at h
    exact h.symm
  obtain ⟨hAC, hInt, hEq⟩ := conditional_unitGaussian_entropy_eq_entropyRelativeTo P hKL hMoment
  have hTAC : T ≪ V := by rw [hT, ← hPres]; exact hAC.map e.measurable
  have heScale : V.map e = (1 : ℝ≥0∞) • V := by simpa only [one_smul] using hPres
  have hScale := entropyRelativeTo_map_scale P V V e hAC 1 one_ne_zero ENNReal.one_ne_top
    heScale hInt
  have hScale' : Integrable (llr T V) T ∧ entropyRelativeTo T V = entropyRelativeTo P V := by
    simpa only [hT, ENNReal.toReal_one, Real.log_one, sub_zero] using hScale
  have hTMoment : Integrable (fun p : Γ × ℝ ↦ p.2 ^ 2) T := by
    rw [hT]
    have hm : Measurable (fun p : Γ × ℝ ↦ p.2 ^ 2) := by fun_prop
    exact (integrable_map_measure hm.aestronglyMeasurable e.measurable.aemeasurable).mpr hShiftMoment
  have hTKL := conditional_unitGaussian_kl_finite_of_entropy T
    (by simpa only [hFst] using hTAC) (by simpa only [hFst] using hScale'.1) hTMoment
  have hTEq := (conditional_unitGaussian_entropy_eq_entropyRelativeTo T hTKL hTMoment).2.2
  rw [hFst] at hTEq
  exact ⟨hTKL, hTEq.trans (hScale'.2.trans hEq.symm)⟩

/-- An observation formed by shifting independent unit Gaussian noise has the
noise entropy conditional on the variable that determines the shift. -/
theorem conditional_unitGaussian_entropy_of_indep_shift {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Γ) (z : Ω → ℝ)
    (hv : Measurable v) (hz : Measurable z) (hInd : IndepFun v z μ)
    (hNoise : μ.map z = gaussianReal 0 1) (b : Γ → ℝ) (hb : Measurable b)
    (hShift : Integrable (fun p ↦ (z p + b (v p)) ^ 2) μ) :
    let T := μ.map (fun p ↦ (v p, z p + b (v p)))
    conditionalReferenceKL T (gaussianReal 0 1) ≠ ⊤ ∧
      conditionalReferenceEntropy T (gaussianReal 0 1) unitGaussianCost = (Real.log (2 * Real.pi) + 1) / 2 := by
  intro T
  let P := μ.map (fun p ↦ (v p, z p))
  have hMap : Measurable (fun p ↦ (v p, z p)) := hv.prodMk hz
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hMap.aemeasurable).mpr inferInstance
  obtain ⟨hKL, hEntropy⟩ := conditional_unitGaussian_entropy_of_indep μ v z hv hz hInd hNoise
  have hNoiseSq : Integrable (fun w : ℝ ↦ w ^ 2) (μ.map z) := by
    rw [hNoise]
    exact (memLp_id_gaussianReal 2).integrable_sq
  have hMoment : Integrable (fun p : Γ × ℝ ↦ p.2 ^ 2) P := by
    have hZ := (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hz.aemeasurable).mp hNoiseSq
    have hm : Measurable (fun p : Γ × ℝ ↦ p.2 ^ 2) := measurable_snd.pow_const 2
    exact (integrable_map_measure hm.aestronglyMeasurable hMap.aemeasurable).mpr hZ
  have hShiftP : Integrable (fun p : Γ × ℝ ↦ (p.2 + b p.1) ^ 2) P := by
    have hm : Measurable (fun p : Γ × ℝ ↦ (p.2 + b p.1) ^ 2) :=
      (measurable_snd.add (hb.comp measurable_fst)).pow_const 2
    exact (integrable_map_measure hm.aestronglyMeasurable hMap.aemeasurable).mpr hShift
  have hT : P.map (fun p ↦ (p.1, p.2 + b p.1)) = T := by
    have hm : Measurable (fun p : Γ × ℝ ↦ (p.1, p.2 + b p.1)) :=
      measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
    dsimp only [P]
    rw [Measure.map_map hm hMap]
    rfl
  obtain ⟨hTKL, hTEq⟩ := conditional_unitGaussian_entropy_translate P b hb
    (by change conditionalReferenceKL P (gaussianReal 0 1) ≠ ⊤; rw [hKL]; exact ENNReal.zero_ne_top) hMoment hShiftP
  change conditionalReferenceKL (P.map (fun p ↦ (p.1, p.2 + b p.1))) (gaussianReal 0 1) ≠ ⊤ at hTKL
  change conditionalReferenceEntropy (P.map (fun p ↦ (p.1, p.2 + b p.1))) (gaussianReal 0 1) unitGaussianCost =
    conditionalReferenceEntropy P (gaussianReal 0 1) unitGaussianCost at hTEq
  rw [hT] at hTKL hTEq
  exact ⟨hTKL, hTEq.trans hEntropy⟩

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
