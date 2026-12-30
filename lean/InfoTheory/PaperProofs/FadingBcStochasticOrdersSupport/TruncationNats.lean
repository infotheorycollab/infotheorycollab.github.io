import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationAverage

/-! Lemma 3(1) for arbitrary conditioning kernels and the unconditioned input. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type*} [MeasurableSpace U]

theorem fading_norm_decreasing_power (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hv : Integrable (fun x => ‖x‖^2) ν)
    {f : ℂ → ℂ} (hf : Measurable f) (hn : ∀ x, ‖f x‖ ≤ ‖x‖) :
    Integrable (fun x => ‖x‖^2) (ν.map f) ∧
      (∫ x, ‖x‖^2 ∂ν.map f) ≤ ∫ x, ‖x‖^2 ∂ν := by
  have hm : Measurable (fun x : ℂ => ‖x‖^2) := by fun_prop
  have hs (x : ℂ) : ‖f x‖^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hn x) _
  have hi : Integrable (fun x => ‖f x‖^2) ν := hv.mono'
    (hm.comp hf).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs x)
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mpr hi,?_⟩
  rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
  exact integral_mono hi hv hs

theorem fading_conditional_log_bound (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (ν : Measure U) [IsProbabilityMeasure ν]
    (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (hv : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν))
    {A P : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (ha₀ : 0 ≤ A) (hp : (∫ x, ‖x‖^2 ∂(κ ∘ₘ ν)) ≤ P) :
    fadingConditionalInformation μ ν κ ≤ ENNReal.ofReal (Real.log (1+A*P)) := by
  have h := fading_information_log_mean hImmse μ (κ ∘ₘ ν) hi hv ha
  rw [fading_information_chain] at h
  have ht : 0 ≤ ∫ x, ‖x‖^2 ∂(κ ∘ₘ ν) := integral_nonneg fun _ => sq_nonneg _
  exact (le_add_self.trans h).trans (ENNReal.ofReal_le_ofReal
    (Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left hp ha₀) _)))

theorem fading_information_difference_nats {I J : ℝ≥0∞} {B : ℝ}
    (hi : I ≠ ∞) (hj : J ≠ ∞) (hb : 0 ≤ B)
    (h : I ≤ J + ENNReal.ofReal B ∧ J ≤ I + ENNReal.ofReal B) :
    |I.toReal - J.toReal| ≤ B := by
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hj,ENNReal.ofReal_ne_top⟩) h.1
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hi,ENNReal.ofReal_ne_top⟩) h.2
  rw [ENNReal.toReal_add hj ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hb] at h₁
  rw [ENNReal.toReal_add hi ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hb] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Lemma 3(1) with an arbitrary conditioning variable. -/
theorem fading_conditional_truncation (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (ν : Measure U) [IsProbabilityMeasure ν]
    (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (hv : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν))
    {A L P : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (ha₀ : 0 ≤ A) (hL : Real.sqrt (2*P) < L)
    (hp : (∫ x, ‖x‖^2 ∂(κ ∘ₘ ν)) ≤ P) :
    let q := P/L^2
    |(fadingConditionalInformation μ ν κ).toReal -
      (fadingConditionalInformation μ ν (κ.map (fadingTruncate L))).toReal| ≤
      Real.binEntropy q + q*Real.log (1+A*(P/q)) := by
  have hL₀ := (Real.sqrt_nonneg _).trans_lt hL
  have hP := (integral_nonneg (fun x : ℂ => sq_nonneg ‖x‖)).trans hp
  have hq : P/L^2 ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < L^2)).mpr
    linarith only [(Real.sqrt_lt (by positivity : 0 ≤ 2*P) hL₀.le).mp hL]
  haveI := Kernel.IsMarkovKernel.map κ (fadingTruncate_measurable L)
  obtain ⟨ht,hpow⟩ := fading_norm_decreasing_power (κ ∘ₘ ν) hv (fadingTruncate_measurable L)
    (fun x => (fadingTruncate_norm_le hL₀.le x).trans (min_le_right _ _))
  rw [Measure.map_comp _ _ (fadingTruncate_measurable L)] at ht hpow
  have h₁ := fading_conditional_log_bound hImmse μ ν κ hi hv ha ha₀ hp
  have h₂ := fading_conditional_log_bound hImmse μ ν _ hi ht ha ha₀ (hpow.trans hp)
  rcases hP.eq_or_lt with he|hP'
  · subst P
    simp at h₁ h₂
    simp [h₁,h₂]
  refine fading_information_difference_nats (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂) ?_
    (fading_truncation_average hImmse μ ν κ hi hv ha ha₀ hL₀ hP' hp rfl hq)
  exact add_nonneg (Real.binEntropy_nonneg (by positivity) (by linarith))
    (mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))

/-- Lemma 3(1) for the input marginal. -/
theorem fading_marginal_truncation (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (hv : Integrable (fun x => ‖x‖^2) ν)
    {A L P : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (ha₀ : 0 ≤ A) (hL : Real.sqrt (2*P) < L)
    (hp : (∫ x, ‖x‖^2 ∂ν) ≤ P) :
    let q := P/L^2
    |(fadingAuxiliaryInformation μ (ν.map (fun x => (x,x)))).toReal -
      (fadingAuxiliaryInformation μ ((ν.map (fadingTruncate L)).map (fun x => (x,x)))).toReal| ≤
      Real.binEntropy q + q*Real.log (1+A*(P/q)) := by
  have h := fading_conditional_truncation hImmse μ (Measure.dirac ()) (Kernel.const Unit ν)
    hi (by simpa using hv) ha ha₀ hL (by simpa using hp)
  simpa only [fadingConditionalInformation,lintegral_dirac,
    Kernel.map_apply _ (fadingTruncate_measurable L),Kernel.const_apply] using h

open Lean in
run_cmd do
  for decl in [``fading_norm_decreasing_power,``fading_conditional_log_bound,
      ``fading_information_difference_nats,``fading_conditional_truncation,
      ``fading_marginal_truncation] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
