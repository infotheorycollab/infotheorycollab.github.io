import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Lean.Util.CollectAxioms

/-! Zero-rate queues stay empty in the stationary law reached from the empty state. -/

open MeasureTheory Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The queue-state distribution, as a probability measure with its weak topology. -/
def alohaQueueLaw {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Ω → Fin m → ℕ) :
    ProbabilityMeasure (Fin m → ℕ) := ⟨μ.map Q, inferInstance⟩

/-- An empty queue with nonnegative, zero-mean arrivals stays empty
under the departure-first queue update. -/
theorem aloha_zero_arrivals_empty_from_empty {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q A D : ℕ → Ω → ℕ) (hinit : ∀ᵐ ω ∂μ, Q 0 ω = 0)
    (hupdate : ∀ t, ∀ᵐ ω ∂μ, Q (t + 1) ω = Q t ω - D t ω + A t ω)
    (hint : ∀ t, Integrable (fun ω => (A t ω : ℝ)) μ)
    (hmean : ∀ t, (∫ ω, (A t ω : ℝ) ∂μ) = 0) (t : ℕ) :
    ∀ᵐ ω ∂μ, Q t ω = 0 := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    have hnonneg : 0 ≤ᵐ[μ] (fun ω => (A t ω : ℝ)) :=
      ae_of_all _ fun _ => Nat.cast_nonneg _
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint t)).1 (hmean t)
    filter_upwards [ih, hupdate t, hz] with ω hQ hnext hA
    change (A t ω : ℝ) = 0 at hA
    have hAt : A t ω = 0 := by exact_mod_cast hA
    simp [hnext, hQ, hAt]

/-- The same coordinate is empty in any weak limit of the empty-start
queue-state distributions. -/
theorem aloha_zero_arrivals_empty_in_limit {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Q A D : ℕ → Ω → Fin m → ℕ) (Qlim : Ξ → Fin m → ℕ)
    (hQ : ∀ t, Measurable (Q t)) (hQlim : Measurable Qlim) (j : Fin m)
    (hinit : ∀ᵐ ω ∂μ, Q 0 ω j = 0)
    (hupdate : ∀ t, ∀ᵐ ω ∂μ, Q (t + 1) ω j = Q t ω j - D t ω j + A t ω j)
    (hint : ∀ t, Integrable (fun ω => (A t ω j : ℝ)) μ)
    (hmean : ∀ t, (∫ ω, (A t ω j : ℝ) ∂μ) = 0)
    (hlim : Tendsto (fun t => alohaQueueLaw μ (Q t)) atTop (𝓝 (alohaQueueLaw ν Qlim))) :
    ∀ᵐ z ∂ν, Qlim z j = 0 := by
  let E : Set (Fin m → ℕ) := {q | q j ≠ 0}
  have hmE : MeasurableSet E := MeasurableSet.of_discrete
  have hE : IsClopen E := ⟨isClosed_discrete _, isOpen_discrete _⟩
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
    (E := E) (by simp [hE])
  have hzero (t : ℕ) : (alohaQueueLaw μ (Q t) : Measure (Fin m → ℕ)) E = 0 := by
    change (μ.map (Q t)) E = 0
    rw [Measure.map_apply (hQ t) hmE]
    exact ae_iff.mp (aloha_zero_arrivals_empty_from_empty μ (fun s ω => Q s ω j)
      (fun s ω => A s ω j) (fun s ω => D s ω j) hinit hupdate hint hmean t)
  simp only [hzero] at he
  have hz : (alohaQueueLaw ν Qlim : Measure (Fin m → ℕ)) E = 0 :=
    tendsto_nhds_unique he tendsto_const_nhds
  change (ν.map Qlim) E = 0 at hz
  rw [Measure.map_apply hQlim hmE] at hz
  exact ae_iff.mpr hz

open Lean Elab Command in
run_cmd do
  for n in [``aloha_zero_arrivals_empty_from_empty, ``aloha_zero_arrivals_empty_in_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
