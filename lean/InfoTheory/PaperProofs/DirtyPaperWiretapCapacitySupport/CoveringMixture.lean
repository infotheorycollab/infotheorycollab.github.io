import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCoveringMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Identification of the physical bin output with the soft-covering mixture. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The likelihood average is the output law from a uniform bin index. -/
theorem coveredOutput_eq_kernel_mixture {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {m : ℕ} (hpos : 0 < m) (uniform : Measure (Fin m)) [IsProbabilityMeasure uniform]
    (hU : ∀ j, uniform {j} = (m : ℝ≥0∞)⁻¹)
    (ν : Measure V) (L : V × U → ℝ) (hm : Measurable L)
    (hn : ∀ y x, 0 ≤ L (y,x)) (K : Kernel U V) [IsMarkovKernel K]
    (hK : ∀ x, K x = ν.withDensity (fun y => ENNReal.ofReal (L (y,x)))) (w : Fin m → U) :
    (uniform ⊗ₘ K.comap w (measurable_of_countable w)).map Prod.snd =
      coveredOutput ν L w := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
    lintegral_fintype, coveredOutput, withDensity_apply _ hs]
  have hrows (i : Fin m) : (K.comap w (measurable_of_countable w)) i (Prod.mk i ⁻¹' (Prod.snd ⁻¹' s)) =
      ∫⁻ y in s, ENNReal.ofReal (L (y,w i)) ∂ν := by
    rw [Kernel.comap_apply, hK, show Prod.mk i ⁻¹' (Prod.snd ⁻¹' s) = s from rfl,
      withDensity_apply _ hs]
  simp_rw [hU,hrows,mul_comm _ ((m:ℝ≥0∞)⁻¹)]
  rw [← Finset.mul_sum]
  have hL (i : Fin m) : Measurable (fun y => ENNReal.ofReal (L (y,w i))) :=
    (hm.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [← lintegral_finsetSum _ (fun i _ => hL i), ← lintegral_const_mul _ (by
    exact Finset.measurable_sum _ fun i _ => hL i)]
  apply lintegral_congr
  intro y
  unfold sampleMean
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun i _ => hn y (w i)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hpos)]
  simp

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``coveredOutput_eq_kernel_mixture
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "coveredOutput_eq_kernel_mixture depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
