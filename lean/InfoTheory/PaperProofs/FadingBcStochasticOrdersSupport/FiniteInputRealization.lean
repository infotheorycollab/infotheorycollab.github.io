import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteInputMoments

/-! Realization of weighted simplex points as an actual finite auxiliary. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem fadingFiniteLaw_realize (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (M : Finset ℂ) {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L)
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (q : ι → M → ℝ) (w : ι → ℝ) (hq : ∀ i, q i ∈ stdSimplex ℝ M)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    ∃ (ρ : Measure ι) (R : Kernel ι ℂ), IsProbabilityMeasure ρ ∧ IsMarkovKernel R ∧
      (∀ᵐ x ∂(R ∘ₘ ρ), x ∈ M) ∧
      (∀ j : M, (R ∘ₘ ρ).real {(j:ℂ)} = ∑ i, w i * q i j) ∧
      ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ],
        Integrable id (μ.map (fun g => ‖g‖^2)) →
        (fadingConditionalInformation μ ρ R).toReal = ∑ i, w i * finiteInputNats μ M (q i) := by
  let ρ := Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac i
  haveI : IsProbabilityMeasure ρ := by
    constructor
    simp [ρ,Measure.sum_apply_of_countable,tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hw₁]
  let R : Kernel ι ℂ := ⟨fun i => fadingFiniteLaw M (q i),measurable_of_countable _⟩
  haveI : IsMarkovKernel R := ⟨fun i => fadingFiniteLaw_probability M (hq i)⟩
  have he (i) : ρ.real {i} = w i := by
    rw [measureReal_def,show ρ {i} = ENNReal.ofReal (w i) from Measure.sum_smul_dirac_singleton,
      ENNReal.toReal_ofReal (hw i)]
  refine ⟨ρ,R,inferInstance,inferInstance,?_,?_,?_⟩
  · exact Measure.ae_comp_of_ae_ae M.measurableSet
      (.of_forall fun i => fadingFiniteLaw_supported M (q i))
  · intro j
    rw [fadingFiniteLaw_input_average,integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (he i) (fadingFiniteLaw_singleton M (hq i) j)
  · intro μ hμ hi
    rw [fadingFiniteLaw_information_average hImmse μ hi ρ R M hL (p := q)
      (.of_forall fun i => ⟨hq i,rfl⟩),integral_fintype Integrable.of_finite]
    simp only [he,smul_eq_mul]

open Lean in
run_cmd do
  let decl := ``fadingFiniteLaw_realize
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
