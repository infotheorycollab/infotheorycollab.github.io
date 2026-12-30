import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! The integral form of conditional divergence when the conditional density is explicit. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (llr_withDensity)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The joint divergence with a common first marginal is the average conditional
divergence when the first kernel has a jointly measurable density relative to the second. -/
theorem klDiv_compProd_eq_integral_of_density {O E : Type*}
    [MeasurableSpace O] [MeasurableSpace E] (ν : Measure O) [IsProbabilityMeasure ν]
    (κ η : Kernel O E) [IsMarkovKernel κ] [IsMarkovKernel η]
    (d : O → E → ℝ≥0∞) (hd : Measurable (Function.uncurry d))
    (hκ : κ = η.withDensity d) (hFin : klDiv (ν ⊗ₘ κ) (ν ⊗ₘ η) ≠ ⊤) :
    (∀ᵐ a ∂ν, klDiv (κ a) (η a) ≠ ⊤) ∧
      (klDiv (ν ⊗ₘ κ) (ν ⊗ₘ η)).toReal = ∫ a, (klDiv (κ a) (η a)).toReal ∂ν := by
  let J := ν ⊗ₘ κ
  let R := ν ⊗ₘ η
  let g (p : O × E) := Real.log (d p.1 p.2).toReal
  have : IsSFiniteKernel (η.withDensity d) := hκ ▸ (inferInstance : IsSFiniteKernel κ)
  have hJoint : J = R.withDensity (Function.uncurry d) := by
    change ν ⊗ₘ κ = _
    rw [hκ]
    exact Measure.compProd_withDensity hd
  obtain ⟨hAC, hLog⟩ := klDiv_ne_top_iff.1 hFin
  have hJointLog : llr J R =ᵐ[J] g := by
    apply hAC
    rw [hJoint]
    exact llr_withDensity R hd
  have hg : Integrable g J := hLog.congr hJointLog
  have hFibre :
      ∀ᵐ a ∂ν, klDiv (κ a) (η a) ≠ ⊤ ∧
        (klDiv (κ a) (η a)).toReal = ∫ z, g (a, z) ∂(κ a) := by
    filter_upwards [(Measure.integrable_compProd_iff hg.aestronglyMeasurable).1 hg |>.1] with a ha
    have hdA : Measurable (d a) := hd.comp measurable_prodMk_left
    have hκA : κ a = (η a).withDensity (d a) := by
      conv_lhs => rw [hκ, Kernel.withDensity_apply _ hd]
    have hACA : κ a ≪ η a := hκA.symm ▸ withDensity_absolutelyContinuous _ _
    have hCellLog : llr (κ a) (η a) =ᵐ[κ a] fun z => g (a, z) := by
      apply hACA
      rw [hκA]
      exact llr_withDensity (η a) hdA
    refine ⟨klDiv_ne_top hACA (ha.congr hCellLog.symm), ?_⟩
    rw [toReal_klDiv_of_measure_eq hACA (by simp), integral_congr_ae hCellLog]
  refine ⟨hFibre.mono fun _ h => h.1, ?_⟩
  change (klDiv J R).toReal = _
  rw [toReal_klDiv_of_measure_eq hAC (by simp), integral_congr_ae hJointLog,
    Measure.integral_compProd hg, integral_congr_ae (hFibre.mono fun _ h => h.2)]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
