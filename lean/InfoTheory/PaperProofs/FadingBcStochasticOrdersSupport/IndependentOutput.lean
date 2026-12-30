import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CoherentInformation

/-! Independent appended outputs preserve the full KL mutual information. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem jointInformation_independent_output {U Y N : Type*}
    [MeasurableSpace U] [MeasurableSpace Y] [MeasurableSpace N]
    (J : Measure (U × Y)) [IsProbabilityMeasure J]
    (ν : Measure N) [IsProbabilityMeasure ν] :
    jointInformation ((J.prod ν).map
      (MeasurableEquiv.prodAssoc : (U × Y) × N ≃ᵐ U × (Y × N))) =
      jointInformation J := by
  let e : (U × Y) × N ≃ᵐ U × (Y × N) := MeasurableEquiv.prodAssoc
  let R := (J.prod ν).map e
  have hf : R.fst = J.fst := by
    unfold R Measure.fst
    rw [Measure.map_map measurable_fst e.measurable,
      show Prod.fst ∘ e = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst]
    change (J.prod ν).fst.fst = J.fst
    rw [Measure.fst_prod]
  have hs : R.snd = J.snd.prod ν := by
    unfold R Measure.snd
    rw [Measure.map_map measurable_snd e.measurable,
      show Prod.snd ∘ e = Prod.map Prod.snd id from rfl,
      ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
  change klDiv R (R.fst.prod R.snd) = klDiv J (J.fst.prod J.snd)
  rw [hf,hs, ← Measure.prodAssoc_prod, show R = (J.prod ν).map e from rfl,
    flash_klDiv_map_equiv _ _ e]
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

open Lean in
run_cmd do
  let result := ``jointInformation_independent_output
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
