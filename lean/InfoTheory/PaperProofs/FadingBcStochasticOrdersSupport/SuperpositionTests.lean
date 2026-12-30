import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CodingThresholds
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport

/-! Three likelihood tests for a superposition code with complex inputs. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type} [MeasurableSpace U]

/-- The same-cloud rival uses a fresh input conditionally independent of
the strong receiver's observation given the transmitted cloud. -/
theorem fadingSameCloud_klDiv (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U ℂ) [IsMarkovKernel P] :
    let W := fadingReceiverKernel μ
    klDiv (ρ ⊗ₘ (P ⊗ₖ Kernel.prodMkLeft U W)) (ρ ⊗ₘ (P ×ₖ (W ∘ₖ P))) =
      fadingConditionalInformation μ ρ P := by
  intro W
  rw [GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
  apply lintegral_congr
  intro u
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft, Kernel.prod_apply,
    fadingInputInformation_eq_joint, jointInformation, Measure.fst_compProd, Measure.snd_compProd]
  rfl

/-- Exponential growth below the test divergence or no competing
codewords. A zero-rate inactive test is valid at zero divergence. -/
def fadingRivalCount (k : ℕ → ℕ) (I : ℝ≥0∞) : Prop :=
  (∀ᶠ n in atTop, k n = 0) ∨
    ∃ R : ℝ, ENNReal.ofReal R < I ∧ ∀ᶠ n in atTop, (k n : ℝ) ≤ Real.exp ((n : ℝ)*R)

/-- The error budget of one test includes true-word failure and a union
bound over its competitors. -/
def fadingAccepts {X : Type} [MeasurableSpace X] (P Q : Measure X)
    (n k : ℕ) (ε : ℝ) : Prop :=
  ∃ S : Set (Fin n → X), MeasurableSet S ∧
    (Measure.pi (fun _ : Fin n => P)).real Sᶜ +
      (k : ℝ) * (Measure.pi (fun _ : Fin n => Q)).real S < ε

/-- Simultaneous single-letter tests for wrong cloud at the weak decoder,
wrong satellite in the same cloud, and wrong cloud at the strong decoder.
No independence between different competitors is assumed by the tests. -/
theorem fading_superposition_tests (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U ℂ) [IsMarkovKernel P]
    (kw ks ka : ℕ → ℕ)
    (hw : fadingRivalCount kw (fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ P)))
    (hs : fadingRivalCount ks (fadingConditionalInformation μ₁ ρ P))
    (ha : fadingRivalCount ka (fadingAuxiliaryInformation μ₁ ((P ∘ₘ ρ).map (fun x => (x,x)))))
    {ε : ℝ} (hε : 0 < ε) :
    let W := fadingReceiverKernel μ₁
    let V := fadingReceiverKernel μ₂ ∘ₖ P
    let ν := P ∘ₘ ρ
    ∀ᶠ n : ℕ in atTop,
      fadingAccepts (ρ ⊗ₘ V) (ρ.prod (V ∘ₘ ρ)) n (kw n) ε ∧
      fadingAccepts (ρ ⊗ₘ (P ⊗ₖ Kernel.prodMkLeft U W)) (ρ ⊗ₘ (P ×ₖ (W ∘ₖ P))) n (ks n) ε ∧
      fadingAccepts (ν ⊗ₘ W) (ν.prod (W ∘ₘ ν)) n (ka n) ε := by
  intro W V ν
  rw [fadingAuxiliaryInformation, Measure.parallelComp_comp_compProd,
    jointInformation, Measure.fst_compProd, Measure.snd_compProd] at hw
  rw [← fadingSameCloud_klDiv] at hs
  rw [fadingInputInformation_eq_joint, jointInformation, Measure.fst_compProd,
    Measure.snd_compProd] at ha
  exact (fading_iid_competitor_test _ _ kw hw hε).and
    ((fading_iid_competitor_test _ _ ks hs hε).and (fading_iid_competitor_test _ _ ka ha hε))

open Lean in
run_cmd do
  for result in #[``fadingSameCloud_klDiv, ``fadingRivalCount,
      ``fadingAccepts, ``fading_superposition_tests] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
