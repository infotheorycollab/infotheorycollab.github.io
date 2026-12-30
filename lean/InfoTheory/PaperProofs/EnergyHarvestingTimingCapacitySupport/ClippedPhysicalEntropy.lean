import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCausalLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableCausalEntropy

/-! Finite-mean conditional output rows for the physical side of the coupling. -/

noncomputable section

open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace MeasurableCausalLaw

variable {q : ℝ} {α : Type*} [MeasurableSpace α]

/-- The actual conditional law of transmission time given one auxiliary value. -/
def conditionalOutputDist (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) (a : α) : DistN where
  p := causalWaitMass q (L.wait a)
  zero_eq := by
    unfold causalWaitMass
    have hz (g : ℕ) : (if L.wait a g = 0 then geomPMF q g else 0) = 0 := by
      by_cases hg : g = 0
      · simp [hg, geomPMF]
      · have hp := L.wait_ge a g (Nat.pos_of_ne_zero hg)
        simp [show L.wait a g ≠ 0 by omega]
    simp only [hz, tsum_zero]
  nonneg := causalWaitMass_nonneg hq0 hq1 _
  hasSum_one := causalWaitMass_hasSum hq0 hq1 _

/-- The physical conditional rows have finite mean almost surely, and both
the conditional mean and conditional entropy are integrable. -/
theorem conditionalOutputDist_integrable (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ᵐ a ∂(L.auxiliaryLaw : Measure α), (L.conditionalOutputDist hq0 hq1 a).FiniteMean) ∧
      Integrable (fun a => (L.conditionalOutputDist hq0 hq1 a).mean) (L.auxiliaryLaw : Measure α) ∧
      Integrable (fun a => (L.conditionalOutputDist hq0 hq1 a).entropy) (L.auxiliaryLaw : Measure α) := by
  let D := L.conditionalOutputDist hq0 hq1
  let f (t : ℕ) (a : α) := (t : ℝ) * (D a).p t
  have hf0 (t : ℕ) (a : α) : 0 ≤ f t a := mul_nonneg (Nat.cast_nonneg _) ((D a).nonneg t)
  have hfI (t : ℕ) : Integrable (f t) (L.auxiliaryLaw : Measure α) :=
    (L.integrable_causalWaitMass hq0 hq1 t).const_mul (t : ℝ)
  have hEq (t : ℕ) : (∫ a, f t a ∂(L.auxiliaryLaw : Measure α)) = (t : ℝ) * L.output t := by
    unfold f
    rw [integral_const_mul]
    rfl
  have hfSum : Summable (fun t => ∫ a, f t a ∂(L.auxiliaryLaw : Measure α)) := by
    simp_rw [hEq]
    exact L.finiteMean
  obtain ⟨hInt, hAE⟩ := integrable_and_ae_summable_of_nonneg hf0 hfI hfSum
  refine ⟨hAE, hInt, ?_⟩
  have hc : Continuous (negMulLog : ℝ → ℝ) := by unfold negMulLog; exact Real.continuous_mul_log.neg
  have hm : Measurable (fun a => (D a).entropy) :=
    Measurable.tsum (fun t => hc.measurable.comp (L.measurable_causalWaitMass t))
  apply (hInt.const_mul (Real.log 2)).mono' hm.aestronglyMeasurable
  filter_upwards [hAE] with a ha
  have he0 : 0 ≤ (D a).entropy := tsum_nonneg (fun t => negMulLog_nonneg ((D a).nonneg t) ((D a).le_one t))
  rw [Real.norm_of_nonneg he0]
  exact (D a).entropy_le_log2_mul_mean ha

end MeasurableCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``MeasurableCausalLaw.conditionalOutputDist_integrable
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "MeasurableCausalLaw.conditionalOutputDist_integrable depends on disallowed axioms: {extra}"
