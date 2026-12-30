import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RoundedRates

/-! Uniform arithmetic error for both table statistics of one canonical receiver. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I J : Type} [Fintype I] [Fintype J]

def estimateTotal (r : Bool) (b : I → Fin 2 → ℚ) (τ : ℚ) (w : J → ℚ) (p : J → I → ℚ) :=
  tableEstimate r b τ (tableMix w p)

def estimateRows (r : Bool) (b : I → Fin 2 → ℚ) (τ : ℚ) (w : J → ℚ) (p : J → I → ℚ) :=
  ∑ j, w j * tableEstimate r b τ (p j)

theorem gridInformation (hImmse : GuoShamaiVerduVectorIMMSE2005) {r : Bool}
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : CanonicalTableReceiver r μ)
    (b : I → Fin 2 → ℚ) {τ : ℚ} (ht : 0 < τ)
    {w : J → ℚ} {p : J → I → ℚ} (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (hp : ∀ j i, 0 ≤ p j i) (hp' : ∀ j, ∑ i, p j i = 1) :
    let a := fun j => (w j:ℝ)
    let q := fun j i => (p j i:ℝ)
    |tableInfo μ (tableMix a q) b - (estimateTotal r b τ w p:ℝ)| ≤ 2*τ ∧
    |(∑ j, a j * tableInfo μ (q j) b) - (estimateRows r b τ w p:ℝ)| ≤ 2*τ := by
  have hm : ∀ i, 0 ≤ tableMix w p i :=
    fun i => sum_nonneg fun j _ => mul_nonneg (hw j) (hp j i)
  have h := tableEstimate_bound hImmse μ hμ b ht hm (tableMix_total hw' hp')
  rw [tableMix_cast] at h
  exact ⟨h,tableEstimate_conditional hImmse μ hμ b ht hw hw' hp hp'⟩

open Lean in
run_cmd do
  for decl in [``estimateTotal,``estimateRows,``gridInformation] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
