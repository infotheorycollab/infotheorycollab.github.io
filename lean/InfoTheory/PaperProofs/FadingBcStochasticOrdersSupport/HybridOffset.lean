import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridGap

/-! The upper offset does not require log-integrability of the first gain. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "σ" => Measure.map (fun g : ℂ => ‖g‖^2)

private theorem log_cloud_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (hs : ∀ᵐ s ∂μ, 0 ≤ s) {P : ℝ} (hp : 1 ≤ P) :
    (∫ s, Real.log (1+s*P) ∂μ) ≤ Real.log P + ∫ s, s ∂μ := by
  have hp' := zero_lt_one.trans_le hp
  have hid : Integrable (fun s => s) μ := hi
  have hm : (∫ s, Real.log (1+s*P) ∂μ) ≤ ∫ s, Real.log P + s ∂μ := by
    apply integral_mono_ae (gaussian_gain_log_integrable μ hi hs hp'.le)
      ((integrable_const _).add hid)
    filter_upwards [hs] with s h
    have h1 := Real.log_le_log (show 0 < 1+s*P by positivity)
      (show 1+s*P ≤ P*(1+s) by linarith)
    rw [Real.log_mul hp'.ne' (by positivity)] at h1
    change _ ≤ Real.log P + s
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+s by positivity)]
  rwa [integral_add (integrable_const _) hid,integral_const,probReal_univ,one_smul] at hm

private theorem log_cloud_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (hs : ∀ᵐ s ∂μ, 0 < s)
    (hl : Integrable (fun s : ℝ => max (Real.log (1/s)) 0) μ) {P : ℝ} (hp : 0 < P) :
    Real.log P - (∫ s, max (Real.log (1/s)) 0 ∂μ) ≤ ∫ s, Real.log (1+s*P) ∂μ := by
  have hm : (∫ s, Real.log P - max (Real.log (1/s)) 0 ∂μ) ≤ ∫ s, Real.log (1+s*P) ∂μ := by
    apply integral_mono_ae ((integrable_const _).sub hl)
      (gaussian_gain_log_integrable μ hi (hs.mono fun _ h => h.le) hp.le)
    filter_upwards [hs] with s h
    have h1 := Real.log_le_log (mul_pos h hp) (le_add_of_nonneg_left zero_le_one)
    rw [Real.log_mul h.ne' hp.ne'] at h1
    change Real.log P - max (Real.log (1/s)) 0 ≤ _
    rw [one_div,Real.log_inv]
    linarith [le_max_left (-Real.log s) 0]
  rwa [integral_sub (integrable_const _) hl,integral_const,probReal_univ,one_smul] at hm

/-- Explicit meaning of the full degree of freedom on the operational sum face. -/
theorem fading_sum_face_log_offset (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (hi : Integrable id (σ μ₁))
    (horder : ∀ t > 0, (∫ s, min s t ∂(σ μ₂)) ≤ ∫ s, min s t ∂(σ μ₁))
    (hs₂ : ∀ᵐ s ∂(σ μ₂), 0 < s)
    (hl : Integrable (fun s : ℝ => max (Real.log (1/s)) 0) (σ μ₂))
    (hfail : ¬ ∀ u > 0, (∫ s, reverseProbe u s ∂(σ μ₂)) ≤ ∫ s, reverseProbe u s ∂(σ μ₁)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : ℝ, 1 ≤ P →
      |sSup (fadingSumFaceRates μ₁ P (fadingAverageCapacity μ₁ μ₂ P)) - Real.log P| ≤ B := by
  haveI (μ : Measure ℂ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (σ μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hn (μ : Measure ℂ) : ∀ᵐ s ∂(σ μ), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  have hi₂ := (integrable_and_mean_of_truncation_order _ _ (hn μ₁) (hn μ₂) hi horder).1
  obtain ⟨C,_,h⟩ := fading_unbounded_gap μ₁ μ₂ hImmse hi horder hs₂ hl hfail
  let M := ∫ s, s ∂(σ μ₁)
  let L := ∫ s, max (Real.log (1/s)) 0 ∂(σ μ₂)
  refine ⟨max M (L+C),le_max_of_le_left (integral_nonneg_of_ae (hn μ₁)),fun P hp => ?_⟩
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨_,ht,hlow⟩ := h P hp'
  have hn' : fadingAverageCapacity μ₁ μ₂ P ⊆ {r : ℝ × ℝ | 0 ≤ r.1} :=
    closure_minimal (fun _ hr => hr.1) (isClosed_le continuous_const continuous_fst)
  have hhi : sSup (fadingSumFaceRates μ₁ P (fadingAverageCapacity μ₁ μ₂ P)) ≤
      ∫ s, Real.log (1+s*P) ∂(σ μ₁) := sub_nonneg.mp (hn' ht.1.2)
  apply abs_le.mpr
  constructor
  · have hL := le_max_right M (L+C)
    unfold L at hL ⊢
    linarith only [hL,hlow,log_cloud_lower _ hi₂ hs₂ hl hp']
  · have hM := le_max_left M (L+C)
    unfold M at hM ⊢
    linarith only [hM,hhi,log_cloud_upper _ hi (hn μ₁) hp]

open Lean in
run_cmd do
  let decl := ``fading_sum_face_log_offset
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
