import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialWindowPolicy
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialFixedSeedBound
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialZeroRate
import Lean.Util.CollectAxioms

/-! Transfer from finite padded spatial windows to the seeded packet capacity. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω Ξ Υ η : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [MeasurableSpace Υ] [MeasurableSpace η]

/-- The homogeneous time intensity of the packet arrivals. -/
def packetArrivalIntensity (rate : ℝ≥0) : Measure ℝ :=
  (rate : ℝ≥0∞) • volume

/-- The positive unused margin beyond the last slot makes the ambient
time-window law finite with a nonzero fresh exterior throughout the run. -/
def paddedPacketTimeWindow (T : ℕ) : Set ℝ :=
  Ico (0 : ℝ) ((T : ℝ) + 1)

/-- The standard chronological emission model on the padded window. The
sample is indexed in chronological order and its finite window has the
Poisson count, sorted i.i.d. time law, and independent private marks. -/
structure ChronologicalPacketWindow (ν : Measure Ξ) (field : IndexedPacketField Ξ ℕ η)
    (rate : ℝ≥0) (ρ : Measure η) (T : ℕ) where
  count : Ξ → ℕ
  prefix_length : ∀ᵐ x ∂ν, ∀ k, k < count x ↔ (field.arrival k x : ℝ) < (T : ℝ) + 1
  law : HasLaw (indexedPacketWindow field count)
    (chronologicalMarkedPacketLaw ((packetArrivalIntensity rate) (paddedPacketTimeWindow T)).toNNReal
      (cond (packetArrivalIntensity rate) (paddedPacketTimeWindow T)) ρ) ν

variable {P : Measure Ω} {H : Ω → PacketHistory ℕ} {rate : ℝ≥0}

/-- A spatial cap on the finite marked run transfers to the actual
fixed-seed success count under the chronological window law. -/
theorem SeededPacketRealization.fixedSeed_chronological_cap_of_bound
    (R : SeededPacketRealization P rate H Υ Ξ η) (ρ : Measure η) [IsProbabilityMeasure ρ]
    (hr : 0 < rate) (T : ℕ) (u : Υ)
    (W : ChronologicalPacketWindow (P.map R.sample) R.field rate ρ T) (c : ℝ)
    (hbound : (∫ z, (markedPacketRunSuccesses (spatialWindowAvailable T)
      (spatialWindowDecision R.decision u) T z : ℝ) ∂(spatialPoissonCellLaw
        ((packetArrivalIntensity rate).prod ρ) (paddedPacketTimeWindow T ×ˢ (univ : Set η)))) ≤ c * T) :
    (∫ x, (R.successes T (u, x) : ℝ) ∂(P.map R.sample)) ≤ c * T := by
  let μ := packetArrivalIntensity rate
  let I := paddedPacketTimeWindow T
  let C := I ×ˢ (univ : Set η)
  let D := Ico (0 : ℝ) (T : ℝ) ×ˢ (univ : Set η)
  let _ : SFinite μ := by
    change SFinite ((rate : ℝ≥0∞) • (volume : Measure ℝ))
    infer_instance
  have hpadding : 0 < μ.prod ρ (C \ D) :=
    (spatialWindow_margin_mass rate hr ρ T 1 (by norm_num)).2.2.1
  have hfin : μ.prod ρ C ≠ ∞ :=
    (spatialWindow_margin_mass rate hr ρ T 1 (by norm_num)).2.2.2
  have hprod : μ.prod ρ C = μ I := by simp [C, Measure.prod_prod]
  have hpos : μ I ≠ 0 := by
    rw [← hprod]
    exact fun hz => hpadding.ne' (measure_mono_null sdiff_subset hz)
  have hfin' : μ I ≠ ∞ := by rwa [hprod] at hfin
  exact (seededPacketPolicy_chronologicalWindow_integral (P.map R.sample) μ ρ R.field R.decision
    R.measurable_decision W.count u T ((T : ℝ) + 1) (by linarith) hpos hfin' W.prefix_length
    W.law).trans_le hbound

/-- A positive-rate fixed-seed policy under the chronological arrival law
satisfies the cap supplied by the spatial drift certificate. -/
theorem SeededPacketRealization.fixedSeed_chronological_cap
    (R : SeededPacketRealization P rate H Υ Ξ η) (ρ : Measure η) [IsProbabilityMeasure ρ]
    (hr : 0 < rate) (T : ℕ) (u : Υ)
    (W : ChronologicalPacketWindow (P.map R.sample) R.field rate ρ T)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hψ₁ : ∀ x, 0 ≤ x → 0 ≤ ψ₁ x) (hψ₂ : ∀ x, 0 ≤ x → 0 ≤ ψ₂ x)
    (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0) :
    (∫ x, (R.successes T (u, x) : ℝ) ∂(P.map R.sample)) ≤ c * T := by
  apply R.fixedSeed_chronological_cap_of_bound ρ hr T u W c
  let μ := (packetArrivalIntensity rate).prod ρ
  let C := paddedPacketTimeWindow T ×ˢ (univ : Set η)
  let D := Ico (0 : ℝ) (T : ℝ) ×ˢ (univ : Set η)
  have hC : MeasurableSet C := measurableSet_Ico.prod MeasurableSet.univ
  obtain ⟨hDC, _, hpadding, hfin⟩ := spatialWindow_margin_mass rate hr ρ T 1 (by norm_num)
  exact spatialFixedSeed_expected_throughput μ C D hC hfin hDC hpadding.ne'
    (spatialWindowAvailable T) (spatialWindowDecision R.decision u)
    (fun _ => measurableSet_Ico) (spatialWindowDecision_measurable R.decision R.measurable_decision u)
    (spatialWindow_test_subset T (spatialWindowDecision R.decision u))
    c β ψ₁ ψ₂ hc hc₁ hβ hβ₁ hψ₁ hψ₂ hψ hF hG₁ hG₂ T

/-- The spatial drift certificate bounds the capacity for the chronological
Poisson window model under either backlog convergence in probability or
finite Cesàro mean delay. -/
theorem seeded_chronological_packet_capacity_le (P : Measure Ω) [IsProbabilityMeasure P]
    (permits : ℝ≥0 → (Ω → PacketHistory ℕ) → Prop)
    (run : ∀ rate H, permits rate H → SeededPacketRealization P rate H Υ Ξ η)
    (ρ : Measure η) [IsProbabilityMeasure ρ]
    (windows : ∀ rate H (hp : permits rate H), 0 < rate → ∀ T > 0,
      ChronologicalPacketWindow (P.map (run rate H hp).sample) (run rate H hp).field rate ρ T)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hψ₁ : ∀ x, 0 ≤ x → 0 ≤ ψ₁ x) (hψ₂ : ∀ x, 0 ≤ x → 0 ≤ ψ₂ x)
    (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0) :
    sSup {x : ℝ | ∃ (rate : ℝ≥0) (H : Ω → PacketHistory ℕ),
      (rate : ℝ) = x ∧ permits rate H ∧
      (TendstoInMeasure P (fun t ω => (((H ω).backlog t).card : ℝ) / t) atTop
        (fun _ => (0 : ℝ)) ∨
        (∀ t, AEMeasurable (fun ω => (H ω).totalDelay t) P) ∧
          limsup (fun t : ℕ => (∫⁻ ω, (H ω).totalDelay t ∂P) / (t : ℝ≥0∞)) atTop < ∞)} ≤ c := by
  apply seeded_packet_capacity_le P permits run hc
  intro r hist hp T hT u
  by_cases hr : 0 < r
  · exact (run r hist hp).fixedSeed_chronological_cap ρ hr T u (windows r hist hp hr T hT)
      c β ψ₁ ψ₂ hc hc₁ hβ hβ₁ hψ₁ hψ₂ hψ hF hG₁ hG₂
  · have hzero : r = 0 := le_antisymm (le_of_not_gt hr) bot_le
    subst r
    rw [(run 0 hist hp).fixedSeed_success_integral_zero T u]
    positivity

open Lean Elab Command in
run_cmd do
  for n in [``SeededPacketRealization.fixedSeed_chronological_cap_of_bound,
      ``SeededPacketRealization.fixedSeed_chronological_cap, ``seeded_chronological_packet_capacity_le] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
