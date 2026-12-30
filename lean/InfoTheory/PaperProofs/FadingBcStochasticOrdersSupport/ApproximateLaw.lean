import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PhysicalRates
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MeshNats

/-! The actual common kernel after clipping and toward-zero rounding. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem grid_law {U : Type*} [MeasurableSpace U]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    {P τ : ℚ} (hp : 0 < P) (ht : 0 < τ)
    (hv : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν))
    (hP : (∫ x, ‖x‖^2 ∂(κ ∘ₘ ν)) ≤ P) :
    ∃ R : Kernel U ℂ, IsMarkovKernel R ∧
      (∀ᵐ x ∂(R ∘ₘ ν), x ∈ fadingMeshAlphabet (gridScale τ) (gridRadius P τ)) ∧
      (∫ x, ‖x‖^2 ∂(R ∘ₘ ν)) ≤ P ∧
      ∀ {r : Bool} (μ : Measure ℂ) [IsProbabilityMeasure μ], CanonicalTableReceiver r μ →
        |inputNats μ (κ ∘ₘ ν) - inputNats μ (R ∘ₘ ν)| ≤ 2*τ ∧
        |rowNats μ ν κ - rowNats μ ν R| ≤ 2*τ := by
  let L := (gridRadius P τ:ℝ)
  let η := (gridScale τ:ℝ)
  obtain ⟨hl,hl'⟩ := gridRadius_bound hp ht
  obtain ⟨he,he',he''⟩ := gridScale_bound ht
  have hl₀ : 0 ≤ L := (Real.sqrt_nonneg _).trans hl.le
  let T := κ.map (fadingTruncate L)
  let R := T.map (fadingMeshRound η)
  have hm := fadingTruncate_measurable L
  have hn := fadingMeshRound_measurable η
  haveI : IsMarkovKernel T := Kernel.IsMarkovKernel.map κ hm
  haveI : IsMarkovKernel R := Kernel.IsMarkovKernel.map T hn
  obtain ⟨hi,_⟩ := fading_norm_decreasing_power (κ ∘ₘ ν) hv hm
    (fun x => (fadingTruncate_norm_le hl₀ x).trans (min_le_right _ _))
  obtain ⟨hs,_,hc⟩ := fadingMeshRound_truncate_law (κ ∘ₘ ν) he hl₀ hv hP
  rw [← Measure.map_map hn hm,Measure.map_comp _ _ hm,Measure.map_comp _ _ hn] at hs hc
  refine ⟨R,inferInstance,hs,hc,?_⟩
  intro r μ hμ h
  rw [two_mul]
  constructor
  · have ha := (fading_marginal_truncation hImmse μ _ h.integrable hv h.mean.le
      zero_le_one hl hP).trans hl'
    have hb := (fading_marginal_mesh hImmse μ _ h.integrable hi h.mean.le
      zero_le_one he he').trans he''
    rw [Measure.map_comp _ _ hm] at ha
    rw [Measure.map_comp _ _ hm, Measure.map_comp _ _ hn] at hb
    exact (abs_sub_le _ _ _).trans (add_le_add ha hb)
  · rw [Measure.map_comp _ _ hm] at hi
    have ha := (fading_conditional_truncation hImmse μ ν κ h.integrable hv h.mean.le
      zero_le_one hl hP).trans hl'
    have hb := (fading_conditional_mesh hImmse μ ν T h.integrable hi h.mean.le
      zero_le_one he he').trans he''
    exact (abs_sub_le _ _ _).trans (add_le_add ha hb)

open Lean in
run_cmd do
  for decl in [``grid_law] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
