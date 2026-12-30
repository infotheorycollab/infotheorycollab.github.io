import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridSound
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridAlphabet

/-! The full union of the computed polygons lies in the physical finite-auxiliary union. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem grid_inclusion (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : CanonicalTableReceiver false μ₁) (h₂ : CanonicalTableReceiver true μ₂)
    {P τ : ℚ} (hp : 0 < P) (ht : 0 < τ) :
    let L := gridRadius P τ
    let X := rationalAlphabet (gridScale τ) L
    (⋃ u ∈ (range (X.card + 2)).biUnion (gridPolys X P L τ), fadingPoly u) ⊆
      fadingFiniteUnion μ₁ μ₂ P := by
  intro L X z hz
  obtain ⟨u,hu,hz⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hu
  unfold gridPolys at hk
  obtain ⟨⟨w,p⟩,hg,rfl⟩ := mem_image.mp hk
  obtain ⟨hL,_,e,he⟩ := grid_alphabet hp ht
  exact grid_sound hImmse μ₁ μ₂ h₁ h₂ hL (b := fun i : X => i.val) e he ht hg hz

open Lean in
run_cmd do
  for decl in [``grid_inclusion] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
