import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CommonBlockBounds

/-! Uniform time sharing with an auxiliary chosen conditionally on the
time index. All information identities hold also at infinite information. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {m : ℕ} [NeZero m] {U : Type*} [MeasurableSpace U]

theorem fadingUniform_mean (f : Fin m → ℝ≥0∞) :
    (∫⁻ i, f i ∂fadingUniform m) = (∑ i, f i) / m := by
  have h (i : Fin m) : fadingUniform m {i} = (m : ℝ≥0∞)⁻¹ := by
    unfold fadingUniform
    rw [InfoTheory.Bridge.toMeasure_singleton]
    have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m
    simp [InfoTheory.ProbDist.uniform, one_div, ENNReal.ofReal_inv_of_pos hm]
  rw [lintegral_fintype, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [h]

/-- Averaging over time and the auxiliary yields the uniform mixture of
the given symbol marginals. -/
theorem fadingTime_input (κ : Kernel (Fin m) U) [IsMarkovKernel κ]
    (P : Kernel (Fin m × U) ℂ) [IsMarkovKernel P]
    (X : Kernel (Fin m) ℂ) (hX : ∀ i, P.sectR i ∘ₘ κ i = X i) :
    P ∘ₘ (fadingUniform m ⊗ₘ κ) = X ∘ₘ fadingUniform m := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.lintegral_compProd (P.measurable_coe hs), Measure.bind_apply hs (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro i
  have h := congrArg (fun ν : Measure ℂ => ν s) (hX i)
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)] at h
  exact h

/-- Time sharing preserves the mean conditional information. -/
theorem fadingTime_conditional (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin m) U) [IsMarkovKernel κ]
    (P : Kernel (Fin m × U) ℂ) [IsMarkovKernel P] :
    (∑ i, fadingConditionalInformation μ (κ i) (P.sectR i)) / m =
      fadingConditionalInformation μ (fadingUniform m ⊗ₘ κ) P := by
  rw [← fadingUniform_mean]
  unfold fadingConditionalInformation
  rw [Measure.lintegral_compProd (measurable_fading_symbol_information μ P)]
  rfl

/-- Dropping the time index from the conditioning raises the input
information, by the coherent channel chain rule. -/
theorem fadingTime_total (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (X : Kernel (Fin m) ℂ) [IsMarkovKernel X] :
    (∑ i, jointInformation (X i ⊗ₘ fadingReceiverKernel μ)) / m ≤
      fadingAuxiliaryInformation μ ((X ∘ₘ fadingUniform m).map (fun x => (x,x))) := by
  rw [← fadingUniform_mean, fading_information_chain]
  refine le_trans ?_ le_add_self
  unfold fadingConditionalInformation
  exact le_of_eq (lintegral_congr fun i => (fadingInputInformation_eq_joint μ (X i)).symm)

/-- Absorbing the time index into the auxiliary raises the auxiliary
information. The reference output is the true mixture output law. -/
theorem fadingTime_auxiliary [StandardBorelSpace U] (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin m) U) [IsMarkovKernel κ]
    (P : Kernel (Fin m × U) ℂ) [IsMarkovKernel P] :
    (∑ i, fadingAuxiliaryInformation μ (κ i ⊗ₘ P.sectR i)) / m ≤
      fadingAuxiliaryInformation μ ((fadingUniform m ⊗ₘ κ) ⊗ₘ P) := by
  let W := fadingReceiverKernel μ ∘ₖ P
  let R := W ∘ₘ (fadingUniform m ⊗ₘ κ)
  have h := DirtyPaperWiretapCapacity.channelReference_chain W (fadingUniform m ⊗ₘ κ) R
  rw [show W ∘ₘ (fadingUniform m ⊗ₘ κ) = R from rfl, klDiv_self, zero_add] at h
  have hm : Measurable (fun z => klDiv (W z) R) :=
    measurable_coherentKernelKL W (Kernel.const (Fin m × U) R)
  rw [Measure.lintegral_compProd hm] at h
  rw [← fadingUniform_mean]
  unfold fadingAuxiliaryInformation
  rw [Measure.parallelComp_comp_compProd]
  refine le_trans ?_ (le_of_eq h)
  apply lintegral_mono
  intro i
  change jointInformation ((Kernel.id ∥ₖ fadingReceiverKernel μ) ∘ₘ (κ i ⊗ₘ P.sectR i)) ≤
    ∫⁻ u, klDiv ((fadingReceiverKernel μ ∘ₖ P.sectR i) u) R ∂κ i
  rw [Measure.parallelComp_comp_compProd, DirtyPaperWiretapCapacity.channelReference_chain]
  exact le_add_self

/-- The uniform symbol mixture satisfies the standard real-valued power
constraint whenever the summed extended moments obey the block cap. -/
theorem fadingTime_power (X : Kernel (Fin m) ℂ) [IsMarkovKernel X]
    {p : ℝ} (hp : 0 ≤ p)
    (h : (∑ i, ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂X i) ≤ ENNReal.ofReal ((m : ℝ)*p)) :
    Integrable (fun x => ‖x‖^2) (X ∘ₘ fadingUniform m) ∧
    (∫ x, ‖x‖^2 ∂(X ∘ₘ fadingUniform m)) ≤ p := by
  have hm : Measurable (fun x : ℂ => ‖x‖^2) := by fun_prop
  have hn : 0 ≤ᵐ[X ∘ₘ fadingUniform m] (fun x => ‖x‖^2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg ‖x‖
  have hle : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂(X ∘ₘ fadingUniform m)) ≤ ENNReal.ofReal p := by
    have hg : Measurable (fun x : ℂ => ENNReal.ofReal (‖x‖^2)) := ENNReal.measurable_ofReal.comp hm
    rw [Measure.lintegral_bind X.aemeasurable hg.aemeasurable,
      fadingUniform_mean, ENNReal.div_le_iff' (by exact_mod_cast (NeZero.ne m)) (by simp)]
    rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hp)

open Lean in
run_cmd do
  for result in #[``fadingUniform_mean, ``fadingTime_input, ``fadingTime_conditional,
      ``fadingTime_total, ``fadingTime_auxiliary, ``fadingTime_power] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
