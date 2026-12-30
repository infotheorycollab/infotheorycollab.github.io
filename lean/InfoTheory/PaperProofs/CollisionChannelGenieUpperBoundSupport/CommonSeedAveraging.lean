import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Lean.Util.CollectAxioms

/-! Averaging fixed-seed throughput over independent common randomness. -/

open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω Υ Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ] [MeasurableSpace Ξ]

/-- For an independent common seed and packet field, the integral over any
seed event uses the same packet law for every seed. The resulting section
integral represents the conditional expectation given the common seed. -/
theorem independentCommonSeed_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure Υ) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (seed : Ω → Υ) (field : Ω → Ξ) (hseed : Measurable seed) (hfield : Measurable field)
    (hseedLaw : P.map seed = μ) (hfieldLaw : P.map field = ν)
    (hindep : IndepFun seed field P) (gain : Υ × Ξ → ℝ)
    (hgain : StronglyMeasurable gain) (hint : Integrable gain (μ.prod ν)) :
    Integrable (fun ω => gain (seed ω, field ω)) P ∧
      (∀ A : Set Υ, MeasurableSet A →
        (∫ ω in seed ⁻¹' A, gain (seed ω, field ω) ∂P) =
          ∫ u in A, ∫ x, gain (u, x) ∂ν ∂μ) ∧
      (condExp ((inferInstance : MeasurableSpace Υ).comap seed) P
          (fun ω => gain (seed ω, field ω))) =ᵐ[P]
        (fun ω => ∫ x, gain (seed ω, x) ∂ν) := by
  let pair := fun ω => (seed ω, field ω)
  have hpair : Measurable pair := hseed.prodMk hfield
  have hpairLaw : P.map pair = μ.prod ν := by
    simpa only [pair, hseedLaw, hfieldLaw] using
      hindep.map_prod_eq_prod_map_map hseed.aemeasurable hfield.aemeasurable
  have hsource : Integrable (fun ω => gain (seed ω, field ω)) P := by
    have hi : Integrable gain (P.map pair) := by rwa [hpairLaw]
    exact hi.comp_measurable hpair
  have hset (A : Set Υ) (hA : MeasurableSet A) :
      (∫ ω in seed ⁻¹' A, gain (seed ω, field ω) ∂P) =
        ∫ u in A, ∫ x, gain (u, x) ∂ν ∂μ := by
    have hpre : pair ⁻¹' (A ×ˢ (univ : Set Ξ)) = seed ⁻¹' A := by
      ext ω
      simp [pair]
    have hle : (μ.restrict A).prod ν ≤ μ.prod ν := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact Measure.restrict_le_self
    calc
      _ = ∫ z in A ×ˢ (univ : Set Ξ), gain z ∂(P.map pair) := by
        rw [setIntegral_map (hA.prod MeasurableSet.univ) hgain.aestronglyMeasurable
          hpair.aemeasurable, hpre]
      _ = ∫ z, gain z ∂(μ.restrict A).prod ν := by
        rw [hpairLaw, Measure.restrict_prod_eq_prod_univ]
      _ = _ := integral_prod gain (hint.mono_measure hle)
  refine ⟨hsource, hset, ?_⟩
  let sectionMean := fun u => ∫ x, gain (u, x) ∂ν
  have hsection : StronglyMeasurable sectionMean := hgain.integral_prod_right'
  have hsourceMean : Integrable (sectionMean ∘ seed) P := by
    have hi : Integrable sectionMean (P.map seed) := by
      rw [hseedLaw]
      exact hint.integral_prod_left
    exact hi.comp_measurable hseed
  have hm : (inferInstance : MeasurableSpace Υ).comap seed ≤
      (inferInstance : MeasurableSpace Ω) := hseed.comap_le
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hsource
    (fun _ _ _ => hsourceMean.integrableOn) ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩ _
    calc
      (∫ ω in seed ⁻¹' A, sectionMean (seed ω) ∂P) =
          ∫ u in A, sectionMean u ∂(P.map seed) :=
        (setIntegral_map hA hsection.aestronglyMeasurable hseed.aemeasurable).symm
      _ = ∫ u in A, sectionMean u ∂μ := by rw [hseedLaw]
      _ = _ := (hset A hA).symm
  · exact (hsection.comp_measurable (comap_measurable seed)).aestronglyMeasurable

/-- The throughput cap from admissible fixed-seed policies holds for their
independent common-randomness mixture. Joint measurability and the pathwise
one-success-per-slot bound supply integrability. Admissibility may fail on
a seed-null set. -/
theorem commonSeed_expected_successes_le (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure Υ) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (seed : Ω → Υ) (field : Ω → Ξ) (hseed : Measurable seed) (hfield : Measurable field)
    (hseedLaw : P.map seed = μ) (hfieldLaw : P.map field = ν)
    (hindep : IndepFun seed field P) (T : ℕ) (c : ℝ)
    (successes : Υ × Ξ → ℕ) (hJ : Measurable successes)
    (hT : ∀ z, successes z ≤ T)
    (admissible : Υ → Prop) (hadmissible : ∀ᵐ u ∂μ, admissible u)
    (hfixed : ∀ u, admissible u → (∫ x, (successes (u, x) : ℝ) ∂ν) ≤ c * T) :
    Integrable (fun ω => (successes (seed ω, field ω) : ℝ)) P ∧
      (∫ ω, (successes (seed ω, field ω) : ℝ) ∂P) ≤ c * T := by
  let gain := fun z => (successes z : ℝ)
  have hgain : StronglyMeasurable gain :=
    ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp hJ).stronglyMeasurable
  have hi : Integrable gain (μ.prod ν) := by
    apply Integrable.of_bound hgain.aestronglyMeasurable (T : ℝ)
    apply Filter.Eventually.of_forall
    intro z
    change ‖(successes z : ℝ)‖ ≤ (T : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (hT z)
  obtain ⟨hsource, hset, _⟩ := independentCommonSeed_integral P μ ν seed field
    hseed hfield hseedLaw hfieldLaw hindep gain hgain hi
  have hmean : (fun u => ∫ x, gain (u, x) ∂ν) ≤ᵐ[μ] fun _ => c * T :=
    hadmissible.mono fun u hu => hfixed u hu
  refine ⟨hsource, ?_⟩
  calc
    _ = ∫ u, ∫ x, gain (u, x) ∂ν ∂μ := by
      simpa only [gain, preimage_univ, Measure.restrict_univ] using
        hset (univ : Set Υ) MeasurableSet.univ
    _ ≤ c * T := by
      simpa only [integral_const, probReal_univ, one_smul] using
        (integral_mono_ae hi.integral_prod_left (integrable_const (c * (T : ℝ))) hmean)

open Lean Elab Command in
run_cmd do
  for n in [``independentCommonSeed_integral, ``commonSeed_expected_successes_le] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
