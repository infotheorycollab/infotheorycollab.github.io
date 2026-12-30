import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SinePhysical
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridSplit
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridFace
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridSurplus

/-! A constant weak-rate gap on the exact operational sum-capacity face. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "σ" => Measure.map (fun g : ℂ => ‖g‖^2)

private theorem sine_information_real (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {u ε : ℝ} (hu : 0 < u) (he : 0 ≤ ε) (he' : ε < 1) (K : ℝ≥0) :
    let I := (fadingAuxiliaryInformation μ (sineAuxiliary ε u K)).toReal
    ε^2/4 * (∫ s, sineMoment u K s ∂(σ μ)) ≤ I ∧
      I ≤ ε^2/(4*(1-ε^2)) * (∫ s, sineMoment u K s ∂(σ μ)) := by
  obtain ⟨hl,hh⟩ := sineAuxiliary_information μ hu he he' K
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  have hs : ∀ᵐ s ∂(σ μ), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  have hn : 0 ≤ ∫ s, sineMoment u K s ∂(σ μ) :=
    integral_nonneg_of_ae (hs.mono fun s h => (sineMoment_bounds hu K.2 h).1)
  have hd : 0 < 1-ε^2 := by nlinarith
  have hl' := ENNReal.toReal_mono hne hl
  have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hl'
  rw [ENNReal.toReal_ofReal (by positivity)] at hh'
  exact ⟨hl',hh'⟩

variable (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (hi : Integrable id (σ μ₁))
    (horder : ∀ t > 0, (∫ s, min s t ∂(σ μ₂)) ≤ ∫ s, min s t ∂(σ μ₁))

include hImmse hi horder in
private theorem hybrid_high_power (hi₂ : Integrable id (σ μ₂))
    {u ε : ℝ} (hu : 0 < u) (he : 0 ≤ ε) (he' : ε < 1)
    (P K : ℝ≥0) (hP : 0 < (P:ℝ)) (hK : K ≤ P)
    (hgap : ((∫ s, Real.log (1+s*(P:ℝ)) ∂(σ μ₁)) - (∫ s, Real.log (1+s*(K:ℝ)) ∂(σ μ₁))) +
          ε^2/(4*(1-ε^2)) * (∫ s, sineMoment u K s ∂(σ μ₁)) <
      ((∫ s, Real.log (1+s*(P:ℝ)) ∂(σ μ₂)) - (∫ s, Real.log (1+s*(K:ℝ)) ∂(σ μ₂))) +
          ε^2/4 * (∫ s, sineMoment u K s ∂(σ μ₂))) :
    (∫ s, Real.log (1+s*(P:ℝ)) ∂(σ μ₂)) - (∫ s, Real.log (1+s*(K:ℝ)) ∂(σ μ₂)) ≤
      sSup (fadingSumFaceRates μ₁ P (fadingAverageCapacity μ₁ μ₂ P)) := by
  let J := sineAuxiliary ε u K
  have he₀ : ε ∈ Icc (0:ℝ) 1 := ⟨he,he'.le⟩
  haveI : IsProbabilityMeasure J := sineAuxiliary_probability he₀ u K
  have hj : J.snd = circularPowerInput K := sineAuxiliary_snd he₀ u K
  have hx := hybridAuxiliaryLaw_input (P-K) K J hj
  have h₁ := hybridAuxiliaryLaw_split μ₁ hi (P-K) K J hj
  have h₂ := hybridAuxiliaryLaw_split μ₂ hi₂ (P-K) K J hj
  dsimp only at h₁ h₂
  rw [tsub_add_cancel_of_le hK] at hx h₁ h₂
  have hlt := lt_of_le_of_lt (add_le_add_right (sine_information_real μ₁ hu he he' K).2 _) hgap
  have hlt' := hlt.trans_le (add_le_add_right (sine_information_real μ₂ hu he he' K).1 _)
  let ν := hybridAuxiliaryLaw (P-K) J
  haveI : IsProbabilityMeasure ν := by unfold ν hybridAuxiliaryLaw; infer_instance
  have hstrict : fadingAuxiliaryInformation μ₁ (ν ⊗ₘ hybridKernel J.condKernel) <
      fadingAuxiliaryInformation μ₂ (ν ⊗ₘ hybridKernel J.condKernel) := by
    by_contra! hrev
    have h := ENNReal.toReal_mono h₁.2 hrev
    unfold ν at h
    rw [h₁.1,h₂.1] at h
    exact hlt'.not_ge h
  refine le_trans ?_ (fadingSumFace_dominates μ₁ μ₂ hImmse hi horder P hP hi₂ ν _ hx hstrict)
  unfold ν
  rw [h₂.1]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

include hImmse hi horder in
/-- Theorem 6. The same finite C₀ works for every positive power. Both
operational constraints attain the maximum and have identical faces.
The exact value of C₀ is C₂(K) at a fixed inner power K≥1. -/
theorem fading_unbounded_gap
    (hs₂ : ∀ᵐ s ∂(σ μ₂), 0 < s)
    (hl : Integrable (fun s : ℝ => max (Real.log (1/s)) 0) (σ μ₂))
    (hfail : ¬ ∀ u > 0, (∫ s, reverseProbe u s ∂(σ μ₂)) ≤ ∫ s, reverseProbe u s ∂(σ μ₁)) :
    ∃ C₀ : ℝ, (∃ K : ℝ, 1 ≤ K ∧ C₀ = ∫ s, Real.log (1+s*K) ∂(σ μ₂)) ∧
      ∀ P : ℝ, 0 < P →
        let T := fadingSumFaceRates μ₁ P (fadingAverageCapacity μ₁ μ₂ P)
        T = fadingSumFaceRates μ₁ P (fadingPeakCapacity μ₁ μ₂ P) ∧
        IsGreatest T (sSup T) ∧ (∫ s, Real.log (1+s*P) ∂(σ μ₂)) - C₀ ≤ sSup T := by
  haveI (μ : Measure ℂ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (σ μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hn (μ : Measure ℂ) : ∀ᵐ s ∂(σ μ), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  have hi₂ := (integrable_and_mean_of_truncation_order _ _ (hn μ₁) (hn μ₂) hi horder).1
  push Not at hfail
  obtain ⟨u,hu,hgap⟩ := hfail
  obtain ⟨ε,he,he',hk⟩ := fading_hybrid_surplus _ _ (hn μ₁) hs₂ hi hi₂ hl hu hgap
  obtain ⟨K,hK,hbig⟩ := hk.exists
  have hk₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨_,⟨K,hK,rfl⟩,fun P hp => ?_⟩
  obtain ⟨ha,hb,_⟩ := fading_capacity_region μ₁ μ₂ hImmse hi horder hp
  have ht := fadingSumFace_attained μ₁ μ₂ hImmse hi horder ⟨P,hp.le⟩ hp
  refine ⟨congrArg (fadingSumFaceRates μ₁ P) (ha.trans hb.symm),ht.1,?_⟩
  rcases le_or_gt P K with h|h
  · refine le_trans (sub_nonpos.mpr ?_) ht.2
    apply integral_mono_ae (gaussian_gain_log_integrable _ hi₂ (hn μ₂) hp.le)
      (gaussian_gain_log_integrable _ hi₂ (hn μ₂) hk₀)
    filter_upwards [hn μ₂] with s hs
    exact Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left h hs) 1)
  · exact hybrid_high_power μ₁ μ₂ hImmse hi horder hi₂ hu he.le he'
      ⟨P,hp.le⟩ ⟨K,hk₀⟩ hp h.le (hbig P h)

open Lean in
run_cmd do
  let decl := ``fading_unbounded_gap
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
