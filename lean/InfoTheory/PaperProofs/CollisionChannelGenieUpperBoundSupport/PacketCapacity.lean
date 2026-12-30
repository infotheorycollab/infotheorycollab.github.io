import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PacketStability

/-! Capacity consequences of a universal throughput bound for packet histories. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

variable {κ Ω : Type*} [DecidableEq κ] [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- Rates attained by histories with backlog stability or finite Cesàro delay. -/
noncomputable def attainablePacketRates
    (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop) : Set ℝ :=
  {x | ∃ (r : ℝ≥0) (H : Ω → PacketHistory κ), (r : ℝ) = x ∧ permits r H ∧
    (TendstoInMeasure P (fun t ω => (((H ω).backlog t).card : ℝ) / t) atTop
      (fun _ => (0 : ℝ)) ∨
      ∃ L : ℝ, 0 ≤ L ∧
        (∀ t, AEMeasurable (fun ω => (H ω).totalDelay t) P) ∧
        ∀ᶠ t : ℕ in atTop,
          (∫⁻ ω, (H ω).totalDelay t ∂P) ≤ ENNReal.ofReal (L * t))}

/-- The packet-history rate bound holds for both stability criteria and passes
to the supremum over rates realized by permitted histories. -/
theorem packet_capacity_le (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop) {c : ℝ}
    (hc : 0 < c)
    (hN : ∀ r H, permits r H →
      ∀ t, HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure (r * t)) P)
    (hJ : ∀ r H, permits r H → ∀ t,
      Integrable (fun ω => (((H ω).deliveries t).card : ℝ)) P)
    (hcap : ∀ r H, permits r H → ∀ t : ℕ, 0 < t →
      (∫ ω, (((H ω).deliveries t).card : ℝ) ∂P) ≤ c * t) :
    sSup (attainablePacketRates P permits) ≤ c := by
  apply stable_capacity_le hc
  rintro x ⟨r, H, rfl, hH, hstable | hdelay⟩
  · exact packet_stable_rate_le H (hN r H hH) (hJ r H hH) (hcap r H hH) hstable
  · obtain ⟨L, hL, hD, hd⟩ := hdelay
    exact packet_delay_rate_le H (hN r H hH) (hJ r H hH) (hcap r H hH) hD hL hd

/-- One success is counted in each slot reporting a winner. -/
def packetSlotSuccessCount (winner : ℕ → Ω → Option κ) (t : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range t).filter fun s => (winner s ω).isSome).card

omit [DecidableEq κ] in
/-- Measurable success counts are integrable since they are bounded by the
number of slots. -/
theorem packetSlotSuccessCount_integrable (winner : ℕ → Ω → Option κ) (t : ℕ)
    (hJ : AEMeasurable (fun ω => (packetSlotSuccessCount winner t ω : ℝ)) P) :
    Integrable (fun ω => (packetSlotSuccessCount winner t ω : ℝ)) P := by
  refine (integrable_const (t : ℝ)).mono' hJ.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ((Finset.range t).card_filter_le (fun s => (winner s ω).isSome)).trans_eq
    (Finset.card_range t)

/-- Lemma 1 in terms of the original slot-success count. The pathwise
delivery-count identity is furnished by the embedded genie policy. -/
theorem packet_capacity_le_of_slot_successes
    (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop)
    (winner : ∀ r H, permits r H → ℕ → Ω → Option κ) {c : ℝ} (hc : 0 < c)
    (hN : ∀ r H, permits r H →
      ∀ t, HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure (r * t)) P)
    (hrecord : ∀ r H (hp : permits r H) t ω,
      ((H ω).deliveries t).card = packetSlotSuccessCount (winner r H hp) t ω)
    (hm : ∀ r H (hp : permits r H) t,
      AEMeasurable (fun ω => (packetSlotSuccessCount (winner r H hp) t ω : ℝ)) P)
    (hcap : ∀ r H (hp : permits r H) (t : ℕ), 0 < t →
      (∫ ω, (packetSlotSuccessCount (winner r H hp) t ω : ℝ) ∂P) ≤ c * t) :
    sSup (attainablePacketRates P permits) ≤ c := by
  have he (r : ℝ≥0) (H : Ω → PacketHistory κ) (hp : permits r H) (t : ℕ) :
      (fun ω => (((H ω).deliveries t).card : ℝ)) =
        fun ω => (packetSlotSuccessCount (winner r H hp) t ω : ℝ) := by
    funext ω
    exact_mod_cast hrecord r H hp t ω
  apply packet_capacity_le P permits hc hN
  · intro r H hp t
    rw [he r H hp t]
    exact packetSlotSuccessCount_integrable P (winner r H hp) t (hm r H hp t)
  · intro r H hp t ht
    simpa only [he r H hp t] using hcap r H hp t ht

open Lean Elab Command in
run_cmd do
  for n in [``packet_capacity_le, ``packetSlotSuccessCount_integrable,
      ``packet_capacity_le_of_slot_successes] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
