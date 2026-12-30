import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalInformationChain
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.NLetterModel

/-! Averaging conditional entropies with the independent time retained. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open MimoIcConstantDof

private theorem integral_uniformFin {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∫ i, f i ∂(uniformFin hn).toMeasure = (n : ℝ)⁻¹ * ∑ i, f i := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  simp [uniformFin, smul_eq_mul]

/-- When uniform time is kept in the conditioning variable, the conditional
reference entropy is exactly the mean of the individual conditional entropies. -/
theorem conditional_reference_entropy_time_average_finite {Ω Γ Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [StandardBorelSpace Γ] [Nonempty Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Fin n → Ω → Γ) (y : Fin n → Ω → Y)
    (hv : ∀ i, Measurable (v i)) (hy : ∀ i, Measurable (y i))
    (Q : Measure Y) [IsProbabilityMeasure Q] (c : Y → ℝ) (hc : Measurable c)
    (hInt : ∀ i, Integrable (fun p ↦ c (y i p)) μ)
    (hKL : ∀ i, conditionalReferenceKL (μ.map (fun p ↦ (v i p, y i p))) Q ≠ ⊤) :
    let ν := (uniformFin hn).toMeasure.prod μ
    let P := ν.map (fun p ↦ ((p.1, v p.1 p.2), y p.1 p.2))
    conditionalReferenceKL P Q ≠ ⊤ ∧ conditionalReferenceEntropy P Q c =
      (n : ℝ)⁻¹ * ∑ i, conditionalReferenceEntropy (μ.map (fun p ↦ (v i p, y i p))) Q c := by
  intro ν P
  let γ := (uniformFin hn).toMeasure
  let κ : Kernel (Fin n) (Γ × Y) :=
    Kernel.ofFunOfCountable (fun i ↦ μ.map (fun p ↦ (v i p, y i p)))
  have hκ (i : Fin n) : κ i = μ.map (fun p ↦ (v i p, y i p)) := rfl
  have : IsMarkovKernel κ := ⟨fun i ↦ by
    rw [hκ]
    exact (Measure.isProbabilityMeasure_map_iff ((hv i).prodMk (hy i)).aemeasurable).mpr inferInstance⟩
  let g : Fin n × Ω → Fin n × Γ × Y := fun p ↦ (p.1, v p.1 p.2, y p.1 p.2)
  have hg : Measurable g := measurable_fst.prodMk
    (measurable_from_prod_countable_right (fun i ↦ (hv i).prodMk (hy i)))
  have hProd : ν.map g = γ ⊗ₘ κ := by
    ext S hS
    rw [Measure.map_apply hg hS, show ν = γ.prod μ from rfl, Measure.prod_apply (hg hS),
      Measure.compProd_apply hS]
    apply lintegral_congr
    intro i
    rw [hκ, Measure.map_apply ((hv i).prodMk (hy i)) (measurable_prodMk_left hS)]
    rfl
  have hLaw : P = (γ ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm := by
    rw [← hProd, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hg]
    rfl
  have hAverage : conditionalReferenceKL P Q = ∫⁻ i, conditionalReferenceKL (κ i) Q ∂γ := by
    rw [hLaw, conditionalReferenceKL_eq_mean_of_kernel]
  constructor
  · rw [hAverage, lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr (fun i _ ↦ ENNReal.mul_ne_top
      (by rw [hκ]; exact hKL i) (measure_ne_top _ _))
  have hReal : (conditionalReferenceKL P Q).toReal =
      (n : ℝ)⁻¹ * ∑ i, (conditionalReferenceKL (κ i) Q).toReal := by
    rw [hAverage, ← integral_toReal (measurable_of_countable _).aemeasurable
      (ae_of_all _ fun i ↦ lt_top_iff_ne_top.mpr ((hκ i).symm ▸ hKL i)), integral_uniformFin]
  have hCostMeas : Measurable (fun p : Fin n × Ω ↦ c (y p.1 p.2)) :=
    hc.comp (measurable_from_prod_countable_right hy)
  have hCostInt : Integrable (fun p : Fin n × Ω ↦ c (y p.1 p.2)) ν :=
    (integrable_prod_iff hCostMeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hInt, Integrable.of_finite⟩
  have hCost : (∫ z, c z ∂P.snd) = (n : ℝ)⁻¹ * ∑ i, ∫ z, c z ∂(κ i).snd := by
    rw [show P = ν.map (fun p ↦ ((p.1, v p.1 p.2), y p.1 p.2)) from rfl,
      Measure.snd_map_prodMk₀
        (measurable_fst.prodMk (measurable_from_prod_countable_right hv)).aemeasurable
        (measurable_from_prod_countable_right hy).aemeasurable,
      integral_map (measurable_from_prod_countable_right hy).aemeasurable hc.aestronglyMeasurable,
      integral_prod _ hCostInt, integral_uniformFin]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hκ, Measure.snd_map_prodMk₀ (hv i).aemeasurable (hy i).aemeasurable,
      integral_map (hy i).aemeasurable hc.aestronglyMeasurable]
  unfold conditionalReferenceEntropy
  rw [hCost, hReal, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hκ]

/-- When uniform time is kept in the conditioning variable, the conditional
reference entropy is exactly the mean of the individual conditional entropies. -/
theorem conditional_reference_entropy_time_average {Ω Γ Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [StandardBorelSpace Γ] [Nonempty Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Fin n → Ω → Γ) (y : Fin n → Ω → Y)
    (hv : ∀ i, Measurable (v i)) (hy : ∀ i, Measurable (y i))
    (Q : Measure Y) [IsProbabilityMeasure Q] (c : Y → ℝ) (hc : Measurable c)
    (hInt : ∀ i, Integrable (fun p ↦ c (y i p)) μ)
    (hKL : ∀ i, conditionalReferenceKL (μ.map (fun p ↦ (v i p, y i p))) Q ≠ ⊤) :
    let ν := (uniformFin hn).toMeasure.prod μ
    let P := ν.map (fun p ↦ ((p.1, v p.1 p.2), y p.1 p.2))
    conditionalReferenceEntropy P Q c =
      (n : ℝ)⁻¹ * ∑ i, conditionalReferenceEntropy (μ.map (fun p ↦ (v i p, y i p))) Q c := by
  exact (conditional_reference_entropy_time_average_finite hn μ v y hv hy Q c hc hInt hKL).2

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
