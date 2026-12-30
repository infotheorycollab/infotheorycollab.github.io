import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PhysicalRates

/-! Exact identification and energy control for the rational procedure alphabet. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem grid_alphabet {P τ : ℚ} (hp : 0 < P) (ht : 0 < τ) :
    let L := gridRadius P τ
    let η := gridScale τ
    let X := rationalAlphabet η L
    let M := fadingMeshAlphabet η L
    (∀ i : M, ‖(i:ℂ)‖ ≤ (L:ℝ)) ∧
      (∀ i : X, tableEnergy i ≤ L^2) ∧
      ∃ e : X ≃ M, ∀ i : X, (e i:ℂ) = tableSymbol i := by
  intro L η X M
  have hL : 0 ≤ L := by
    have h : 0 ≤ (L:ℝ) := (Real.sqrt_nonneg _).trans (gridRadius_bound hp ht).1.le
    exact_mod_cast h
  have hη : 0 < η := by
    have h : 0 < (η:ℝ) := (gridScale_bound ht).1
    exact_mod_cast h
  refine ⟨?_,?_,tableAlphabet_equiv (rationalAlphabet_exact hη hL)⟩
  · intro i
    have h := i.property
    unfold M fadingMeshAlphabet at h
    exact (mem_filter.mp h).2
  · intro i
    have h := i.property
    unfold X rationalAlphabet at h
    exact (mem_filter.mp h).2

open Lean in
run_cmd do
  for decl in [``grid_alphabet] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
