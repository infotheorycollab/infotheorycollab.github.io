import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridInformation

/-! A seven-unit error on each information produces at most 27 units of distance to the shrunken polygon. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem grid_cover_error {τ : ℚ} (ht : 0 < τ)
    {I J : Type} [Fintype I] [Fintype J] {b : I → Fin 2 → ℚ} {w : J → ℚ} {p : J → I → ℚ}
    {A D C E : ℝ} {z : ℝ × ℝ}
    (hz : 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ D-E ∧ z.1+z.2 ≤ A ∧ z.1+z.2 ≤ C+(D-E))
    (ha : |A - (estimateTotal false b τ w p:ℝ)| ≤ 7*τ)
    (hc : |C - (estimateRows false b τ w p:ℝ)| ≤ 7*τ)
    (hd : |D - (estimateTotal true b τ w p:ℝ)| ≤ 7*τ)
    (he : |E - (estimateRows true b τ w p:ℝ)| ≤ 7*τ) :
    ∃ y ∈ fadingPoly (tablePoly b τ w p), dist z y ≤ 27*τ := by
  obtain ⟨hx,hy,h₁,h₂,h₃⟩ := hz
  refine innerPoly_cover (a := estimateTotal false b τ w p)
    (b := estimateTotal true b τ w p - estimateRows true b τ w p)
    (c := estimateRows false b τ w p) ht hx hy ?_ ?_ ?_
  · linarith only [h₂,(abs_le.mp ha).2]
  · rw [Rat.cast_sub]
    linarith only [h₁,(abs_le.mp hd).2,(abs_le.mp he).1]
  · rw [Rat.cast_sub]
    linarith only [h₃,(abs_le.mp hc).2,(abs_le.mp hd).2,(abs_le.mp he).1]

open Lean in
run_cmd do
  for decl in [``grid_cover_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
