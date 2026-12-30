import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.NUserFKG
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Lean.Util.CollectAxioms

/-! The finite busy-state law obtained from actual random queues. -/

open MeasureTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The busy indicator of each ordinary queue. -/
def alohaQueueBusy {m : ℕ} (q : Fin m → ℕ) : Fin m → Bool :=
  fun j => decide (0 < q j)

/-- The mass of a busy vector in the pushforward of the queue-state law. -/
def alohaBusyMass {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω)
    (Q : Ω → Fin m → ℕ) (b : Fin m → Bool) : ℝ :=
  (μ.map (alohaQueueBusy ∘ Q)).real {b}

private theorem alohaQueueBusy_measurable (m : ℕ) : Measurable (alohaQueueBusy (m := m)) :=
  Measurable.of_discrete

/-- Occupancy pushforward gives a normalized finite probability vector. -/
theorem aloha_busy_mass_probability {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : Ω → Fin m → ℕ} (hQ : Measurable Q) :
    (∀ b, 0 ≤ alohaBusyMass μ Q b) ∧ (∑ b, alohaBusyMass μ Q b) = 1 := by
  have hB := (alohaQueueBusy_measurable m).comp hQ
  letI : IsProbabilityMeasure (μ.map (alohaQueueBusy ∘ Q)) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  simp only [alohaBusyMass, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Integrating a real function of occupancy agrees exactly with averaging
it against the finite pushforward masses. -/
theorem aloha_busy_expectation {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : Ω → Fin m → ℕ} (hQ : Measurable Q)
    (f : (Fin m → Bool) → ℝ) :
    (∫ ω, f (alohaQueueBusy (Q ω)) ∂μ) = ∑ b, alohaBusyMass μ Q b * f b := by
  have hB := (alohaQueueBusy_measurable m).comp hQ
  letI : IsProbabilityMeasure (μ.map (alohaQueueBusy ∘ Q)) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  have hf : Measurable f := Measurable.of_discrete
  calc
    _ = ∫ b, f b ∂(μ.map (alohaQueueBusy ∘ Q)) :=
      (integral_map_of_stronglyMeasurable (μ := μ) hB hf.stronglyMeasurable).symm
    _ = _ := by
      rw [integral_fintype (Integrable.of_finite : Integrable f (μ.map (alohaQueueBusy ∘ Q)))]
      rfl

/-- The probability that user `j` is silent conditioned on the busy indicators. -/
def alohaBusySilence {m : ℕ} (p : Fin m → ℝ) (b : Fin m → Bool) (j : Fin m) : ℝ :=
  if b j then 1 - p j else 1

/-- The avoidance moment indexed by a set of ordinary users. -/
def alohaBusyMoment {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) (Q : Ω → Fin m → ℕ)
    (p : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∫ ω, ∏ j ∈ S, alohaBusySilence p (alohaQueueBusy (Q ω)) j ∂μ

/-- The FKG lattice condition on actual queue occupancies implies
supermodularity of the logarithmic avoidance moments. -/
theorem aloha_busy_fkg_log_supermodular {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Q : Ω → Fin m → ℕ} (hQ : Measurable Q)
    (p : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hFKG : SatisfiesFKGLattice (alohaBusyMass μ Q))
    (hpos : 0 < alohaBusyMoment μ Q p Finset.univ)
    (S T : Finset (Fin m)) :
    Real.log (alohaBusyMoment μ Q p S) + Real.log (alohaBusyMoment μ Q p T) ≤
      Real.log (alohaBusyMoment μ Q p (S ∪ T)) + Real.log (alohaBusyMoment μ Q p (S ∩ T)) := by
  have he (U : Finset (Fin m)) : alohaBusyMoment μ Q p U =
      ∑ b, alohaBusyMass μ Q b * ∏ j ∈ U, alohaBusySilence p b j :=
    aloha_busy_expectation μ hQ (fun b => ∏ j ∈ U, alohaBusySilence p b j)
  simp only [he] at hpos ⊢
  exact thm6_part3_fkg_implies_supermodular p hp (alohaBusyMass μ Q) hFKG
    (aloha_busy_mass_probability μ hQ).2 hpos S T

open Lean Elab Command in
run_cmd do
  for n in [``aloha_busy_mass_probability, ``aloha_busy_expectation, ``aloha_busy_fkg_log_supermodular] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
