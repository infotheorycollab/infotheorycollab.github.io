import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.AlphabetTransfer

/-! Extract the table itself after connected simplex compression and relabel both indices. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem table_extract {U : Type*} [MeasurableSpace U]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hi₁ : Integrable id (μ₁.map (fun g => ‖g‖^2)))
    (hi₂ : Integrable id (μ₂.map (fun g => ‖g‖^2)))
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    {I : Type} [Fintype I] {M : Finset ℂ} {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L)
    {b : I → Fin 2 → ℚ} (e : I ≃ M) (he : ∀ i, (e i:ℂ) = tableSymbol (b i))
    (hs : ∀ᵐ x ∂(κ ∘ₘ ν), x ∈ M) :
    ∃ k ≤ Fintype.card I + 1, ∃ (w : Fin k → ℝ) (p : Fin k → I → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j i, 0 ≤ p j i) ∧ (∀ j, ∑ i, p j i = 1) ∧
      κ ∘ₘ ν = fadingTableLaw (tableMix w p) (tableSymbol ∘ b) ∧
      (fadingConditionalInformation μ₁ ν κ).toReal = ∑ j, w j * tableInfo μ₁ (p j) b ∧
      (fadingConditionalInformation μ₂ ν κ).toReal = ∑ j, w j * tableInfo μ₂ (p j) b := by
  classical
  haveI : Nonempty M := by obtain ⟨x,hx⟩ := hs.exists; exact ⟨⟨x,hx⟩⟩
  let r := fun u (i : M) => (κ u).real {(i:ℂ)}
  have hm : Measurable r := measurable_pi_lambda fun (i : M) =>
    (κ.measurable_coe (measurableSet_singleton (i:ℂ))).ennreal_toReal
  have hr : ∀ᵐ u ∂ν, r u ∈ stdSimplex ℝ M ∧ fadingFiniteLaw M (r u) = κ u :=
    (Measure.ae_ae_of_ae_comp hs).mono fun u hu => fadingFiniteLaw_recover M (κ u) hu
  obtain ⟨J,hJ,hn,q,a,hq,ha,ha',hmix,h₁,h₂⟩ :=
    simplex_average ν hm (hr.mono fun _ h => h.1)
      (finiteInputNats_continuous hImmse μ₁ hi₁ M hL)
      (finiteInputNats_continuous hImmse μ₂ hi₂ M hL)
  let f := (Fintype.equivFin J).symm
  let w := fun j => a (f j)
  let p := fun j i => q (f j) (e i)
  have hv (μ : Measure ℂ) : (∑ j, w j * tableInfo μ (p j) b) =
      ∑ j, a j * finiteInputNats μ M (q j) := by
    exact Fintype.sum_equiv f _ _ fun j => congrArg (w j * ·)
      (tableInfo_reindex e he (p := p j) (q := q (f j)) (fun _ => rfl) μ)
  refine ⟨Fintype.card J,by rw [Fintype.card_congr e];exact hn,w,p,fun _ => ha _,
    (f.sum_comp a).trans ha',fun j i => (hq (f j)).1 (e i),
    fun j => (e.sum_comp (q (f j))).trans (hq (f j)).2,?_,?_,?_⟩
  · have h (i) : tableMix w p i = (κ ∘ₘ ν).real {(e i:ℂ)} := by
      rw [fadingFiniteLaw_input_average]
      exact (f.sum_comp (fun j => a j * q j (e i))).trans (hmix (e i))
    exact ((tableInput_reindex e he h).trans (fadingFiniteLaw_recover M _ hs).2).symm
  · rw [hv,h₁,fadingFiniteLaw_information_average hImmse μ₁ hi₁ ν κ M hL hr]
  · rw [hv,h₂,fadingFiniteLaw_information_average hImmse μ₂ hi₂ ν κ M hL hr]

open Lean in
run_cmd do
  for decl in [``table_extract] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
