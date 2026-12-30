import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MeshGainEstimate

/-! Averaging the mesh estimate over the physical gain and input laws. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem mesh_gain_integrable (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hi : Integrable id σ) (hs : ∀ᵐ s ∂σ, 0 ≤ s)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (hv : Integrable (fun x => ‖x‖^2) ν) :
    Integrable (complexGainInformationReal ν) σ := by
  have h := complexGainInformation_regular_of_IMMSE hImmse ν hv
  have hm := h.continuous.aestronglyMeasurable (μ := σ) measurableSet_Ici
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hm
  apply (gaussian_gain_log_integrable σ hi hs
    (show 0 ≤ ∫ x, ‖x‖^2 ∂ν from integral_nonneg fun _ => sq_nonneg _)).mono' hm
  filter_upwards [hs] with s hs'
  rw [Real.norm_of_nonneg (h.bounds s hs').1]
  exact (h.bounds s hs').2.1

theorem mesh_coherent_estimate (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    {A η : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (hη : 0 < η) (hη' : η < 1) {e f : ℂ → ℂ}
    (he : Measurable e) (hf : Measurable f)
    (h₁ : Integrable (fun x => ‖x‖^2) (ν.map e))
    (h₂ : Integrable (fun x => ‖x‖^2) (ν.map f))
    (hb : ∀ x, ‖e x - f x‖ ≤ η) :
    fadingAuxiliaryInformation μ ((ν.map e).map (fun x => (x,x))) ≤
      fadingAuxiliaryInformation μ ((ν.map f).map (fun x => (x,x))) +
        ENNReal.ofReal (-Real.log (1-η) + Real.log (1+A*η)) := by
  haveI : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let σ := μ.map (fun g => ‖g‖^2)
  haveI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hs : ∀ᵐ s ∂σ, 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  have hm : 0 ≤ ∫ s, s ∂σ := integral_nonneg_of_ae hs
  have hlog := (gaussian_gain_capacity_le_log_mean σ hi hs hη.le).trans
    (Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_right ha hη.le) _))
  have hp := mesh_gain_integrable hImmse σ hi hs _ h₂
  have hl := gaussian_gain_log_integrable σ hi hs hη.le
  have hm' := integral_mono_ae (mesh_gain_integrable hImmse σ hi hs _ h₁)
    ((hp.sub (integrable_const (Real.log (1-η)))).add hl)
    (hs.mono fun s hs' => mesh_gain_estimate hImmse ν hs' hη hη' he hf h₂ hb)
  simp only [Pi.add_apply] at hm'
  rw [integral_add (hp.sub (integrable_const _)) hl,Pi.sub_def,integral_sub hp (integrable_const _),
    integral_const,probReal_univ,one_smul] at hm'
  rw [fadingInputInformation_eq_integral_of_IMMSE hImmse _ _ hi h₁,
      fadingInputInformation_eq_integral_of_IMMSE hImmse _ _ hi h₂]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith only [hm',hlog]

theorem mesh_coherent_both (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (hv : Integrable (fun x => ‖x‖^2) ν)
    {A η : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (hη : 0 < η) (hη' : η < 1) :
    let B := ENNReal.ofReal (-Real.log (1-η) + Real.log (1+A*η))
    let I := fadingAuxiliaryInformation μ (ν.map (fun x => (x,x)))
    let J := fadingAuxiliaryInformation μ ((ν.map (fadingMeshRound η)).map (fun x => (x,x)))
    I ≤ J+B ∧ J ≤ I+B := by
  have hf := fadingMeshRound_measurable η
  have hg := (fading_norm_decreasing_power ν hv hf (fun x => (fadingMeshRound_norm_bounds hη x).1)).1
  have h₀ : Integrable (fun x => ‖x‖^2) (ν.map id) := by simpa using hv
  have hl := mesh_coherent_estimate hImmse μ ν hi ha hη hη' measurable_id hf h₀ hg
    (fun x => (fadingMeshRound_distance_lt hη x).le)
  have hr := mesh_coherent_estimate hImmse μ ν hi ha hη hη' hf measurable_id hg h₀
    (fun x => by rw [norm_sub_rev];exact (fadingMeshRound_distance_lt hη x).le)
  simpa only [Measure.map_id] using And.intro hl hr

open Lean in
run_cmd do
  for decl in [``mesh_coherent_estimate,``mesh_coherent_both] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
