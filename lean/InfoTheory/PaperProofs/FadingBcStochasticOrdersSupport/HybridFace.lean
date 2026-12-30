import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeCapacity

/-! The exact weak-rate maximum is attained on the operational face.
The constant auxiliary supplies the endpoint for every positive power. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (hi : Integrable id (μ₁.map (fun g => ‖g‖^2)))
    (horder : ∀ t > 0, (∫ s, min s t ∂μ₂.map (fun g => ‖g‖^2)) ≤
      ∫ s, min s t ∂μ₁.map (fun g => ‖g‖^2))

private theorem face_capacity_mem {P : ℝ≥0} (hP : 0 < (P:ℝ))
    {U : Type} [MeasurableSpace U] [StandardBorelSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (hx : κ ∘ₘ ν = circularPowerInput P)
    {r₁ r₂ : ℝ} (ha : 0 ≤ r₁) (hb : 0 ≤ r₂)
    (hw : ENNReal.ofReal r₂ ≤ fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ))
    (ht : ENNReal.ofReal (r₁+r₂) ≤ fadingAuxiliaryInformation μ₁ ((κ ∘ₘ ν).map (fun x => (x,x))))
    (hs : ENNReal.ofReal (r₁+r₂) ≤
      fadingConditionalInformation μ₁ ν κ + fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ)) :
    (r₁,r₂) ∈ fadingBorelUnion μ₁ μ₂ P := by
  have hpow : (∫ z, ‖z‖^2 ∂(κ ∘ₘ ν)) = (P:ℝ) := by rw [hx,circularPowerInput_power]
  have hint : Integrable (fun z => ‖z‖^2) (κ ∘ₘ ν) := by
    by_contra hn
    exact hP.ne ((integral_undef hn).symm.trans hpow)
  exact ⟨U,inferInstance,inferInstance,ν,κ,ha,hb,inferInstance,inferInstance,hint,hpow.le,hw,ht,hs⟩

include hImmse hi horder in
theorem fadingSumFace_attained (P : ℝ≥0) (hP : 0 < (P:ℝ)) :
    let T := fadingSumFaceRates μ₁ P (fadingAverageCapacity μ₁ μ₂ P)
    IsGreatest T (sSup T) ∧ 0 ≤ sSup T := by
  let C := ∫ s, Real.log (1+s*(P:ℝ)) ∂μ₁.map (fun g => ‖g‖^2)
  let ν := Measure.dirac ()
  let κ := Kernel.const Unit (circularPowerInput P)
  have hx : κ ∘ₘ ν = circularPowerInput P := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable]
    simp only [κ, Kernel.const_apply,lintegral_const,measure_univ,mul_one]
  have hn : 0 ≤ C := by
    have hs : ∀ᵐ s ∂μ₁.map (fun g => ‖g‖^2), 0 ≤ s :=
      (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
    exact integral_nonneg_of_ae (hs.mono fun s h =>
      Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg h P.2)))
  have ht : ENNReal.ofReal (C+0) =
      fadingAuxiliaryInformation μ₁ ((κ ∘ₘ ν).map (fun x => (x,x))) := by
    rw [add_zero,hx,circularPowerInput_coherent P μ₁ hi]
  have hs : ENNReal.ofReal (C+0) = fadingConditionalInformation μ₁ ν κ := by
    rw [ht,hx,fadingConditionalInformation]
    simp only [κ,Kernel.const_apply,lintegral_const,measure_univ,mul_one]
  have hb := face_capacity_mem μ₁ μ₂ hP ν κ hx hn le_rfl (by simp) ht.le
    (hs.le.trans le_self_add)
  let T := fadingAverageCapacity μ₁ μ₂ P
  have hm : (C,0) ∈ T := by
    obtain ⟨ha,_,hc⟩ := fading_capacity_region μ₁ μ₂ hImmse hi horder hP
    unfold T
    rw [ha,← hc]
    exact subset_closure hb
  have h₀ : (0:ℝ) ∈ fadingSumFaceRates μ₁ P T := ⟨le_rfl,by rw [sub_zero]; exact hm⟩
  have ht' : IsClosed T := isClosed_closure
  have hc : IsClosed (fadingSumFaceRates μ₁ P T) :=
    isClosed_Ici.inter (ht'.preimage (show Continuous (fun x : ℝ => (C-x,x)) by fun_prop))
  have hn' : T ⊆ {r : ℝ × ℝ | 0 ≤ r.1} :=
    closure_minimal (fun _ h => h.1) (isClosed_le continuous_const continuous_fst)
  have hb' : BddAbove (fadingSumFaceRates μ₁ P T) :=
    ⟨C,fun _ h => sub_nonneg.mp (hn' h.2)⟩
  exact ⟨⟨hc.csSup_mem ⟨_,h₀⟩ hb',fun _ h => le_csSup hb' h⟩,le_csSup hb' h₀⟩

include hImmse hi horder in
theorem fadingSumFace_dominates (P : ℝ≥0) (hP : 0 < (P:ℝ))
    (hi₂ : Integrable id (μ₂.map (fun g => ‖g‖^2)))
    {U : Type} [MeasurableSpace U] [StandardBorelSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (hx : κ ∘ₘ ν = circularPowerInput P)
    (hbetter : fadingAuxiliaryInformation μ₁ (ν ⊗ₘ κ) < fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ)) :
    (fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ)).toReal ≤
      sSup (fadingSumFaceRates μ₁ P (fadingAverageCapacity μ₁ μ₂ P)) := by
  have hint : Integrable (fun z => ‖z‖^2) (κ ∘ₘ ν) := by
    by_contra hn
    have hpow : (∫ z, ‖z‖^2 ∂(κ ∘ₘ ν)) = (P:ℝ) := by rw [hx,circularPowerInput_power]
    exact hP.ne ((integral_undef hn).symm.trans hpow)
  have hcmp := fading_moreCapable_of_truncation_order hImmse μ₁ μ₂ hi hi₂ horder _ hint
  obtain ⟨x,y,hx',hy,he,hface,hw,ht,hs⟩ :=
    circular_auxiliary_sumFace ν κ μ₁ μ₂ hi P hx hcmp hbetter
  have hb := face_capacity_mem μ₁ μ₂ hP ν κ hx hx' hy.le hw ht hs
  obtain ⟨ha,_,hc⟩ := fading_capacity_region μ₁ μ₂ hImmse hi horder hP
  rw [← he]
  apply (fadingSumFace_attained μ₁ μ₂ hImmse hi horder P hP).1.2
  refine ⟨hy.le,?_⟩
  rw [← hface,add_sub_cancel_right,ha,← hc]
  exact subset_closure hb

open Lean in
run_cmd do
  for decl in [``fadingSumFace_attained,``fadingSumFace_dominates] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
