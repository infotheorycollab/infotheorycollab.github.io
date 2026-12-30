import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryGaussian
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! The conditional law of the centered innovation from a fresh Gaussian probe. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private def relayProbeCenteredMap {F : Type*} {n : ℕ} (m : F → V n) (u : ℝ)
    (p : F × V n × V n) : V n :=
  u • (p.2.1 - m p.1) + p.2.2

private theorem measurable_relayProbeCenteredMap {F : Type*} [MeasurableSpace F] {n : ℕ}
    {m : F → V n} (hm : Measurable m) (u : ℝ) :
    Measurable (relayProbeCenteredMap m u) :=
  ((measurable_const (a := u)).smul ((measurable_fst.comp measurable_snd).sub (hm.comp measurable_fst))).add
    (measurable_snd.comp measurable_snd)

/-- Draw the posterior input and independent fresh noise, then subtract the
state-dependent center from the resulting Gaussian probe. -/
noncomputable def relayProbeInnovationKernel {F : Type*} [MeasurableSpace F] {n : ℕ}
    (κ : Kernel F (V n)) (m : F → V n) (u : ℝ) : Kernel F (V n) :=
  (Kernel.id ×ₖ (κ ×ₖ Kernel.const F (gam n 1))).map (relayProbeCenteredMap m u)

theorem relayProbeInnovationKernel_isMarkov {F : Type*} [MeasurableSpace F] {n : ℕ}
    (κ : Kernel F (V n)) [IsMarkovKernel κ] {m : F → V n} (hm : Measurable m) (u : ℝ) :
    IsMarkovKernel (relayProbeInnovationKernel κ m u) :=
  Kernel.IsMarkovKernel.map _ (measurable_relayProbeCenteredMap hm u)

theorem relayProbeInnovationKernel_apply {F : Type*} [MeasurableSpace F] {n : ℕ}
    (κ : Kernel F (V n)) [IsMarkovKernel κ] {m : F → V n} (hm : Measurable m)
    (u : ℝ) (f : F) :
    relayProbeInnovationKernel κ m u f =
      ((κ f).prod (gam n 1)).map (fun p => u • (p.1 - m f) + p.2) := by
  rw [relayProbeInnovationKernel, Kernel.map_apply _ (measurable_relayProbeCenteredMap hm u),
    Kernel.prod_apply, Kernel.id_apply, Kernel.prod_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_relayProbeCenteredMap hm u) measurable_prodMk_left]
  rfl

/-- Applying the innovation kernel gives the same state and innovation law as
adding a fresh independent Gaussian to the actual state and input law. -/
theorem relayProbeInnovation_jointLaw {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) (u : ℝ) :
    ((ρ ⊗ₘ κ).prod (gam n 1)).map (fun p => (p.1.1, u • (p.1.2 - m p.1.1) + p.2)) =
      ρ ⊗ₘ relayProbeInnovationKernel κ m u := by
  let A (p : (F × V n) × V n) := (p.1.1, u • (p.1.2 - m p.1.1) + p.2)
  have hA : Measurable A :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_const (a := u)).smul ((measurable_snd.comp measurable_fst).sub
        (hm.comp (measurable_fst.comp measurable_fst)))).add measurable_snd)
  letI := relayProbeInnovationKernel_isMarkov κ hm u
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have hGA : Measurable (fun p => G (A p)) := hG.comp hA
  rw [lintegral_map hG hA, lintegral_prod _ hGA.aemeasurable,
    Measure.lintegral_compProd hGA.lintegral_prod_right', Measure.lintegral_compProd hG]
  refine lintegral_congr fun s => ?_
  let B (p : V n × V n) := u • (p.1 - m s) + p.2
  have hB : Measurable B :=
    ((measurable_const (a := u)).smul (measurable_fst.sub measurable_const)).add measurable_snd
  have hGB : Measurable (fun p => G (s, B p)) := hG.comp (measurable_const.prodMk hB)
  have hGs : Measurable (fun g : V n => G (s, g)) := hG.comp measurable_prodMk_left
  rw [relayProbeInnovationKernel_apply κ hm u, lintegral_map hGs hB, lintegral_prod _ hGB.aemeasurable]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
