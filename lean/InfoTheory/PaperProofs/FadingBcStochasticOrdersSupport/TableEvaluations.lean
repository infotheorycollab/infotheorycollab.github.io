import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalProcedure

/-! All four computed information values have an explicit arithmetic
error. The power test uses the same rational marginal as the rates. -/

open MeasureTheory Finset
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I J : Type} [Fintype I] [Fintype J]

def tableEstimate (r : Bool) (b : I → Fin 2 → ℚ) (τ : ℚ) (p : I → ℚ) : ℚ :=
  rationalTableRate r p b (tableOrder (Fintype.card I) τ) τ

theorem tableEstimate_bound (hImmse : GuoShamaiVerduVectorIMMSE2005) {r : Bool}
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : CanonicalTableReceiver r μ)
    (b : I → Fin 2 → ℚ) {τ : ℚ} (ht : 0 < τ)
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) :
    |tableInfo μ (fun i => (p i:ℝ)) b - (tableEstimate r b τ p:ℝ)| ≤ 2*τ := by
  refine (rationalTableRate_error hImmse μ hμ p hp hp' b
    (N := tableOrder (Fintype.card I) τ) (Nat.succ_pos _) ht).trans ?_
  rw [two_mul]
  exact add_le_add (tableOrder_bound _ ht) le_rfl

theorem tableEstimate_conditional (hImmse : GuoShamaiVerduVectorIMMSE2005) {r : Bool}
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : CanonicalTableReceiver r μ)
    (b : I → Fin 2 → ℚ) {τ : ℚ} (ht : 0 < τ)
    {w : J → ℚ} {p : J → I → ℚ} (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (hp : ∀ j i, 0 ≤ p j i) (hp' : ∀ j, ∑ i, p j i = 1) :
    |(∑ j, (w j:ℝ) * tableInfo μ (fun i => (p j i:ℝ)) b) -
      ((∑ j, w j * tableEstimate r b τ (p j) : ℚ):ℝ)| ≤ 2*τ := by
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu : ∑ j, (w j:ℝ) = 1 := by exact_mod_cast hw'
  calc
    _ ≤ ∑ j, (w j:ℝ) * (2*τ) := by
      refine sum_le_sum fun j _ => ?_
      have hwj : 0 ≤ (w j:ℝ) := by exact_mod_cast hw j
      rw [← mul_sub,abs_mul,abs_of_nonneg hwj]
      exact mul_le_mul_of_nonneg_left (tableEstimate_bound hImmse μ hμ b ht (hp j) (hp' j)) hwj
    _ = _ := by rw [← sum_mul,hu,one_mul]

theorem tableMix_cast (w : J → ℚ) (p : J → I → ℚ) :
    (fun i => ((tableMix w p i:ℚ):ℝ)) =
      tableMix (fun j => (w j:ℝ)) (fun j i => (p j i:ℝ)) := by
  funext i
  simp [tableMix]

open Lean in
run_cmd do
  for decl in [``tableEstimate,``tableEstimate_bound,``tableEstimate_conditional,``tableMix_cast] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
