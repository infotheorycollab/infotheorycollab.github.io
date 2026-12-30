import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.AlphabetTransfer

/-! Every real table on a rational alphabet gives a physical finite auxiliary. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem table_realize (hImmse : GuoShamaiVerduVectorIMMSE2005)
    {I J : Type} [Fintype I] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {M : Finset ℂ} {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L)
    {b : I → Fin 2 → ℚ} (e : I ≃ M) (he : ∀ i, (e i:ℂ) = tableSymbol (b i))
    {w : J → ℝ} {p : J → I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (hp : ∀ j i, 0 ≤ p j i) (hp' : ∀ j, ∑ i, p j i = 1) :
    ∃ (ρ : Measure J) (R : Kernel J ℂ), IsProbabilityMeasure ρ ∧ IsMarkovKernel R ∧
      R ∘ₘ ρ = fadingTableLaw (tableMix w p) (tableSymbol ∘ b) ∧
      ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ],
        Integrable id (μ.map (fun g => ‖g‖^2)) →
        (fadingConditionalInformation μ ρ R).toReal = ∑ j, w j * tableInfo μ (p j) b := by
  let q := fun j (i : M) => p j (e.symm i)
  have hq (j) : q j ∈ stdSimplex ℝ M := by
    refine ⟨fun i => hp _ _,?_⟩
    exact (e.symm.sum_comp (p j)).trans (hp' j)
  obtain ⟨ρ,R,hρ,hR,hs,hm,hi⟩ := fadingFiniteLaw_realize hImmse M hL q w hq hw hw'
  have hv (j i) : p j i = q j (e i) := by simp [q]
  refine ⟨ρ,R,hρ,hR,?_,?_⟩
  · have h (i) : tableMix w p i = (R ∘ₘ ρ).real {(e i:ℂ)} := by
      rw [hm]
      exact sum_congr rfl fun j _ => congrArg (w j * ·) (hv j i)
    exact ((tableInput_reindex e he h).trans (fadingFiniteLaw_recover M _ hs).2).symm
  · intro μ hμ hμ'
    rw [hi μ hμ']
    exact sum_congr rfl fun j _ => congrArg (w j * ·) (tableInfo_reindex e he (hv j) μ).symm

open Lean in
run_cmd do
  for decl in [``table_realize] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
