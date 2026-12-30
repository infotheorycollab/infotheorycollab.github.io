import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteInputRealization
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SimplexAverage

/-! Finite auxiliary preserving the input marginal and two channel statistics. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem fading_mesh_cardinality_nats {U : Type*} [MeasurableSpace U]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hi₁ : Integrable id (μ₁.map (fun g => ‖g‖^2)))
    (hi₂ : Integrable id (μ₂.map (fun g => ‖g‖^2)))
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (M : Finset ℂ) {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L)
    (hs : ∀ᵐ x ∂(κ ∘ₘ ν), x ∈ M) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : MeasurableSpace ι) (_ : MeasurableSingletonClass ι),
      Fintype.card ι ≤ M.card + 1 ∧
      ∃ (ρ : Measure ι) (R : Kernel ι ℂ), IsProbabilityMeasure ρ ∧ IsMarkovKernel R ∧
        R ∘ₘ ρ = κ ∘ₘ ν ∧
        (fadingConditionalInformation μ₁ ρ R).toReal = (fadingConditionalInformation μ₁ ν κ).toReal ∧
        (fadingConditionalInformation μ₂ ρ R).toReal = (fadingConditionalInformation μ₂ ν κ).toReal := by
  classical
  haveI : Nonempty M := by obtain ⟨x,hx⟩ := hs.exists; exact ⟨⟨x,hx⟩⟩
  let p := fun u (i : M) => (κ u).real {(i:ℂ)}
  have hm : Measurable p := measurable_pi_lambda fun (i : M) =>
    (κ.measurable_coe (measurableSet_singleton (i:ℂ))).ennreal_toReal
  have hp : ∀ᵐ u ∂ν, p u ∈ stdSimplex ℝ M ∧ fadingFiniteLaw M (p u) = κ u :=
    (Measure.ae_ae_of_ae_comp hs).mono fun u hu => fadingFiniteLaw_recover M (κ u) hu
  obtain ⟨ι,hι,hn,q,w,hq,hw,hw₁,hj,h₁,h₂⟩ :=
    simplex_average ν hm (hp.mono fun _ h => h.1)
      (finiteInputNats_continuous hImmse μ₁ hi₁ M hL)
      (finiteInputNats_continuous hImmse μ₂ hi₂ M hL)
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  obtain ⟨ρ,R,hρ,hR,hs',hq',hinfo⟩ := fadingFiniteLaw_realize hImmse M hL q w hq hw hw₁
  refine ⟨ι,hι,inferInstance,inferInstance,by simpa using hn,ρ,R,hρ,hR,?_,?_,?_⟩
  · have he : (fun j : M => (R ∘ₘ ρ).real {(j:ℂ)}) =
        (fun j : M => (κ ∘ₘ ν).real {(j:ℂ)}) := by
      funext j
      rw [hq',hj,fadingFiniteLaw_input_average]
    exact (fadingFiniteLaw_recover M _ hs').2.symm.trans
      ((congrArg (fadingFiniteLaw M) he).trans (fadingFiniteLaw_recover M _ hs).2)
  · exact (hinfo μ₁ hi₁).trans (h₁.trans
      (fadingFiniteLaw_information_average hImmse μ₁ hi₁ ν κ M hL hp).symm)
  · exact (hinfo μ₂ hi₂).trans (h₂.trans
      (fadingFiniteLaw_information_average hImmse μ₂ hi₂ ν κ M hL hp).symm)

open Lean in
run_cmd do
  let decl := ``fading_mesh_cardinality_nats
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
