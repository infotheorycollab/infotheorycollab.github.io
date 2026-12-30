import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BlockKernels
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! Information subadditivity for arbitrary word laws on the physical
memoryless coherent channel. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem klDiv_probability_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (P Q : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (μ.prod P) (ν.prod Q) = klDiv μ ν + klDiv P Q := by
  have h := klDiv_compProd_eq_add μ ν (Kernel.const X P) (Kernel.const X Q)
  simp only [Measure.compProd_const] at h
  have hswap := flash_klDiv_map_equiv (μ.prod P) (μ.prod Q)
    (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X)
  change klDiv ((μ.prod P).map Prod.swap) ((μ.prod Q).map Prod.swap) = _ at hswap
  simp only [Measure.prod_swap] at hswap
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left] at hswap
  rwa [← hswap] at h

/-- Relative entropy is exactly additive on finite products of
probability measures, including infinite values. -/
theorem finite_product_klDiv {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) = ∑ i, klDiv (P i) (Q i) := by
  induction n with
  | zero =>
    rw [← flash_klDiv_map_equiv _ _
      (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit),
      (measurePreserving_pi_empty P).map_eq, (measurePreserving_pi_empty Q).map_eq, klDiv_self]
    simp
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    rw [← flash_klDiv_map_equiv _ _ E,
      show (Measure.pi P).map E = (P 0).prod (Measure.pi fun i => P i.succ) from
        (measurePreserving_piFinSuccAbove P 0).map_eq,
      show (Measure.pi Q).map E = (Q 0).prod (Measure.pi fun i => Q i.succ) from
        (measurePreserving_piFinSuccAbove Q 0).map_eq,
      klDiv_probability_prod, ih, Fin.sum_univ_succ]

/-- The first sum-rate bound uses the actual memoryless block information,
which is bounded by the sum of actual coherent single-letter informations
even for dependent, continuously distributed symbols. -/
theorem fadingWord_information_le_sum {n : ℕ} (ν : Measure (Fin n → ℂ))
    [IsProbabilityMeasure ν] (μ : Fin n → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)] :
    jointInformation (ν ⊗ₘ fadingWordReceiverKernel μ) ≤
      ∑ i : Fin n, jointInformation ((ν.map (fun x => x i)) ⊗ₘ fadingReceiverKernel (μ i)) := by
  let K := fadingWordReceiverKernel μ
  let P (i : Fin n) := ν.map (fun x => x i)
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  let Q (i : Fin n) := fadingReceiverKernel (μ i) ∘ₘ P i
  let J := ν ⊗ₘ K
  let R := Measure.pi Q
  have hcompare := MimoIcConstantDof.jointMutualInformation_add_klDiv_output J R
  change jointInformation J + klDiv J.snd R = klDiv J (J.fst.prod R) at hcompare
  unfold J at hcompare
  rw [Measure.fst_compProd, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral] at hcompare
  simp only [Kernel.const_apply] at hcompare
  have hm (i : Fin n) : Measurable (fun x => klDiv (fadingReceiverKernel (μ i) x) (Q i)) := by
    simpa only [Kernel.const_apply] using
      measurable_coherentKernelKL (fadingReceiverKernel (μ i)) (Kernel.const ℂ (Q i))
  calc
    _ ≤ ∫⁻ x, klDiv (K x) R ∂ν := by
      rw [← hcompare]
      exact le_self_add
    _ = ∫⁻ x, ∑ i, klDiv (fadingReceiverKernel (μ i) (x i)) (Q i) ∂ν := by
      apply lintegral_congr
      intro x
      rw [show K = fadingWordReceiverKernel μ from rfl, fadingWordReceiverKernel_apply,
        show R = Measure.pi Q from rfl, finite_product_klDiv]
    _ = ∑ i : Fin n, ∫⁻ x, klDiv (fadingReceiverKernel (μ i) (x i)) (Q i) ∂ν :=
      lintegral_finsetSum _ fun i _ => (hm i).comp (measurable_pi_apply i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← lintegral_map (hm i) (measurable_pi_apply i)]
      change (∫⁻ x, klDiv (fadingReceiverKernel (μ i) x) (Q i) ∂P i) = _
      rw [fading_relativeInformation_chain, show fadingReceiverKernel (μ i) ∘ₘ P i = Q i from rfl,
        klDiv_self, zero_add, fadingInputInformation_eq_joint]

open Lean in
run_cmd do
  for result in #[``finite_product_klDiv, ``fadingWord_information_le_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
