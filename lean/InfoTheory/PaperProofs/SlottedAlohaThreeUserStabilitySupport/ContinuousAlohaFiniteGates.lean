import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Fintype.Pi
import Lean.Util.CollectAxioms

/-! A finite gate profile obtained by applying finitely many thresholds
to the same uniform mark. -/

open MeasureTheory Set unitInterval
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The accept/reject bits for all possible finite states, evaluated at
one uniform mark. -/
def alohaCTGateProfile {S : Type*} (threshold : S → I) (u : I) : S → Bool :=
  fun s => if u ≤ threshold s then true else false

private theorem measurable_gate_profile {S : Type*} (threshold : S → I) :
    Measurable (alohaCTGateProfile threshold) := by
  refine measurable_pi_iff.mpr fun s => ?_
  exact Measurable.ite (measurableSet_Iic (a := threshold s)) measurable_const measurable_const

/-- The pushforward of a single uniform mark as a finite law of gate
profiles. -/
def alohaCTGateLaw {S : Type*} [Fintype S] (threshold : S → I) : PMF (S → Bool) :=
  let μ := (volume : Measure I).map (alohaCTGateProfile threshold)
  letI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_gate_profile threshold).aemeasurable).mpr inferInstance
  μ.toPMF

/-- Every positive-mass profile can be realized by a single uniform
threshold mark. -/
theorem aloha_ct_gate_support_realized {S : Type*} [Fintype S] (threshold : S → I)
    {g : S → Bool} (hg : g ∈ (alohaCTGateLaw threshold).support) :
    ∃ u : I, alohaCTGateProfile threshold u = g := by
  by_contra hn
  have hne : alohaCTGateLaw threshold g ≠ 0 := hg
  apply hne
  rw [alohaCTGateLaw, Measure.toPMF_apply,
    Measure.map_apply (measurable_gate_profile threshold) (measurableSet_singleton _)]
  have hpre : alohaCTGateProfile threshold ⁻¹' {g} = ∅ := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false]
    exact iff_false_intro (fun h => hn ⟨u, h⟩)
  rw [hpre, measure_empty]

/-- Each profile bit is set with exactly its prescribed threshold
probability. -/
theorem aloha_ct_gate_probability {S : Type*} [Fintype S] (threshold : S → I) (s : S) :
    (alohaCTGateLaw threshold).toMeasure.real {g | g s = true} = (threshold s : ℝ) := by
  let A : Set (S → Bool) := {g | g s = true}
  have hA : MeasurableSet A := by
    simpa only [A, Set.preimage, Set.mem_singleton_iff] using
      (measurable_pi_apply s : Measurable (fun g : S → Bool => g s)) (measurableSet_singleton true)
  have hpre : alohaCTGateProfile threshold ⁻¹' A = Iic (threshold s) := by
    ext u
    by_cases hu : u ≤ threshold s <;> simp [alohaCTGateProfile, A, hu]
  change (alohaCTGateLaw threshold).toMeasure.real A = _
  rw [alohaCTGateLaw, Measure.toPMF_toMeasure, measureReal_def, Measure.map_apply (measurable_gate_profile threshold) hA,
    hpre, unitInterval.volume_Iic, ENNReal.toReal_ofReal (threshold s).2.1]

/-- Expectation through a particular bit uses the exact Bernoulli
weights, even though the whole gate profile is drawn using a shared mark. -/
theorem aloha_ct_gate_expectation {S : Type*} [Fintype S] [DecidableEq S] (threshold : S → I) (s : S)
    (a b : ℝ) :
    (∑ g, ((alohaCTGateLaw threshold) g).toReal * (if g s then a else b)) =
      (threshold s : ℝ) * a + (1 - (threshold s : ℝ)) * b := by
  classical
  let D := alohaCTGateLaw threshold
  let μ := D.toMeasure
  let A : Set (S → Bool) := {g | g s = true}
  have hA : MeasurableSet A := by
    simpa only [A, Set.preimage, Set.mem_singleton_iff] using
      (measurable_pi_apply s : Measurable (fun g : S → Bool => g s)) (measurableSet_singleton true)
  have hAprob : μ.real A = (threshold s : ℝ) := aloha_ct_gate_probability threshold s
  have hAcompl : μ.real Aᶜ = 1 - (threshold s : ℝ) := by
    rw [probReal_compl_eq_one_sub hA, hAprob]
  have hAarea : (μ.restrict A).real Set.univ = μ.real A := by simp [measureReal_def, Measure.restrict_apply]
  have hAcarea : (μ.restrict Aᶜ).real Set.univ = μ.real Aᶜ := by simp [measureReal_def, Measure.restrict_apply]
  have hFun : (fun g : S → Bool => if g s then a else b) = A.piecewise (fun _ => a) (fun _ => b) := by
    funext g
    cases hg : g s <;> simp [A, hg, Set.piecewise]
  calc
    _ = ∫ g, (if g s then a else b) ∂μ := (PMF.integral_eq_sum D _).symm
    _ = (threshold s : ℝ) * a + (1 - (threshold s : ℝ)) * b := by
      rw [hFun, integral_piecewise hA (integrable_const _) (integrable_const _), integral_const,
        integral_const, smul_eq_mul, smul_eq_mul]
      rw [hAarea, hAcarea, hAprob, hAcompl]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_gate_support_realized, ``aloha_ct_gate_probability, ``aloha_ct_gate_expectation] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
