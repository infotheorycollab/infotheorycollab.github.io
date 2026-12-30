import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridInformation

/-! One shared rational table approximates both statistics at either receiver. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem grid_approximation (hImmse : GuoShamaiVerduVectorIMMSE2005)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {b : I → Fin 2 → ℚ} {w : J → ℝ} {p : J → I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (hp : ∀ j i, 0 ≤ p j i) (hp' : ∀ j, ∑ i, p j i = 1)
    {P B τ : ℚ} (hB : 0 ≤ B) (ht : 0 < τ) (hb : ∀ i, tableEnergy (b i) ≤ B)
    (hc : ∑ i, tableMix w p i * (tableEnergy (b i):ℝ) ≤ P) :
    let D := simplexPrecision (tableOrder (Fintype.card I) τ) (Fintype.card I) (Fintype.card J) B τ
    ∃ (a : J → ℚ) (q : J → I → ℚ), (a,q) ∈ tableGrid I J D b P ∧
      ∀ {r : Bool} (μ : Measure ℂ) [IsProbabilityMeasure μ], CanonicalTableReceiver r μ →
        |tableInfo μ (tableMix w p) b - (estimateTotal r b τ a q:ℝ)| ≤ 5*τ ∧
        |(∑ j, w j * tableInfo μ (p j) b) - (estimateRows r b τ a q:ℝ)| ≤ 5*τ := by
  intro D
  obtain ⟨a,q,hg,ha,hq⟩ := tableGrid_round hw hw' hp hp' b hc (show 0 < D from Nat.succ_pos _)
  refine ⟨a,q,hg,?_⟩
  intro r μ hμ h
  obtain ⟨⟨ha',hq'⟩,_⟩ := tableGrid_mem.mp hg
  obtain ⟨ha₀,ha₁⟩ := simplexGrid_valid ha'
  have hq₀ := fun j => (simplexGrid_valid (hq' j)).1
  have hq₁ := fun j => (simplexGrid_valid (hq' j)).2
  obtain ⟨h₁,h₂⟩ := gridInformation hImmse μ h b ht ha₀ ha₁ hq₀ hq₁
  obtain ⟨h₃,h₄⟩ := tableInfo_change hImmse μ h b
    (a := fun j => (a j:ℝ)) (q := fun j i => (q j i:ℝ)) hw hw'
    (fun j => by exact_mod_cast ha₀ j) (by exact_mod_cast ha₁) hp hp'
    (fun j i => by exact_mod_cast hq₀ j i) (fun j => by exact_mod_cast hq₁ j)
    hB ht hb (D := D) rfl ha hq
  rw [show 5*(τ:ℝ) = 3*τ+2*τ by ring]
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add h₃ h₁),(abs_sub_le _ _ _).trans (add_le_add h₄ h₂)⟩

open Lean in
run_cmd do
  for decl in [``grid_approximation] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
