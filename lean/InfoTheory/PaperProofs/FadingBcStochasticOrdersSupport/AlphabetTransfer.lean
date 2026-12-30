import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RoundedRates
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MeshCardinality

/-! Identify a rational input alphabet with the corresponding complex symbols. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I] {M : Finset ℂ}

theorem tableAlphabet_equiv {X : Finset (Fin 2 → ℚ)}
    (h : X.image tableSymbol = M) :
    ∃ e : X ≃ M, ∀ i : X, (e i:ℂ) = tableSymbol i := by
  classical
  subst M
  let f : X → X.image tableSymbol := fun i =>
    ⟨tableSymbol i,mem_image.mpr ⟨i,i.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ he => Subtype.ext (tableSymbol_injective (congrArg Subtype.val he))
    · rintro ⟨x,hx⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨⟨i,hi⟩,rfl⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

theorem tableInput_reindex {b : I → Fin 2 → ℚ} (e : I ≃ M)
    (he : ∀ i, (e i:ℂ) = tableSymbol (b i))
    {p : I → ℝ} {q : M → ℝ} (h : ∀ i, p i = q (e i)) :
    fadingTableLaw p (tableSymbol ∘ b) = fadingFiniteLaw M q := by
  ext s _
  rw [fadingFiniteLaw_apply]
  simp only [fadingTableLaw,Measure.sum_apply_of_countable,tsum_fintype,
    Measure.smul_apply,smul_eq_mul]
  exact Fintype.sum_equiv e _ _ fun i => by simp only [h i, he i, Function.comp_apply]

theorem tableInfo_reindex {b : I → Fin 2 → ℚ} (e : I ≃ M)
    (he : ∀ i, (e i:ℂ) = tableSymbol (b i))
    {p : I → ℝ} {q : M → ℝ} (h : ∀ i, p i = q (e i)) (μ : Measure ℂ) :
    tableInfo μ p b = finiteInputNats μ M q := by
  rw [tableInfo,finiteInputNats,tableInput_reindex e he h]

open Lean in
run_cmd do
  for decl in [``tableAlphabet_equiv,``tableInput_reindex,``tableInfo_reindex] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
