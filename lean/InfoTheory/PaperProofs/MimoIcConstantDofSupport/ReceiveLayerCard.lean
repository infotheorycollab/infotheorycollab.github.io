import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTimeFlatten
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open scoped Classical BigOperators

theorem card_layerTimeIndex (w : ℕ → ℕ) (n L : ℕ) :
    Fintype.card (layerTimeIndex w n L) = n * (∑ t : Fin L, w t.val) := by
  simp [layerTimeIndex, Fintype.card_sigma, Finset.mul_sum, mul_comm]

open Lean in
run_cmd do
  for decl in #[``card_layerTimeIndex] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
