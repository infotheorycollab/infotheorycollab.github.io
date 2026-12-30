import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.MeasurablePacketPolicy
import Mathlib.Data.Fintype.EquivFin
import Lean.Util.CollectAxioms

/-! The stability reduction from unconditional success expectation in the CRA run. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω κ Ξ Υ β : Type*} [DecidableEq κ] [MeasurableSpace Ω]
  [MeasurableSpace Ξ] [MeasurableSpace Υ] [MeasurableSpace β]

/-- The backlog divided by the horizon converges in probability to zero. -/
def PacketHistory.backlogStable (P : Measure Ω) (H : Ω → PacketHistory κ) : Prop :=
  TendstoInMeasure P (fun t ω => (((H ω).backlog t).card : ℝ) / t) atTop (fun _ => (0 : ℝ))

/-- The total delay of packets arriving before the horizon has finite
Cesàro mean. The extended expectation includes infinite delay. -/
def PacketHistory.finiteCesaroMeanDelay (P : Measure Ω) (H : Ω → PacketHistory κ) : Prop :=
  (∀ t, AEMeasurable (fun ω => (H ω).totalDelay t) P) ∧
    limsup (fun t : ℕ => (∫⁻ ω, (H ω).totalDelay t ∂P) / (t : ℝ≥0∞)) atTop < ∞

/-- The rates of permitted histories satisfying the specified stability
criterion. Its supremum is the capacity for that criterion. -/
def packetRatesWithStability (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop)
    (stable : (Ω → PacketHistory κ) → Prop) : Set ℝ :=
  {x | ∃ (r : ℝ≥0) (H : Ω → PacketHistory κ), (r : ℝ) = x ∧ permits r H ∧ stable H}

/-- The previously combined attainable-rate set is the union of the two
capacity domains, with the literal Cesàro limsup as the delay criterion. -/
theorem attainablePacketRates_eq_union_stabilities (P : Measure Ω)
    (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop) :
    attainablePacketRates P permits =
      packetRatesWithStability permits (PacketHistory.backlogStable P) ∪
        packetRatesWithStability permits (PacketHistory.finiteCesaroMeanDelay P) := by
  ext x
  constructor
  · rintro ⟨r, H, rfl, hp, hs | ⟨L, hL, hD, hd⟩⟩
    · exact Or.inl ⟨r, H, rfl, hp, hs⟩
    · exact Or.inr ⟨r, H, rfl, hp, hD,
        (finite_cesaro_delay_iff_eventually_le _).mpr ⟨L, hL, hd⟩⟩
  · rintro (⟨r, H, rfl, hp, hs⟩ | ⟨r, H, rfl, hp, hD, hd⟩)
    · exact ⟨r, H, rfl, hp, Or.inl hs⟩
    · obtain ⟨L, hL, hbound⟩ := (finite_cesaro_delay_iff_eventually_le _).mp hd
      exact ⟨r, H, rfl, hp, Or.inr ⟨L, hL, hD, hbound⟩⟩

variable [Countable κ]

/-- The actual success statistic is measurable and bounded by the horizon,
so the matching delivery count is integrable. -/
theorem SeededPacketRealization.delivery_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℝ≥0} {H : Ω → PacketHistory κ} (R : SeededPacketRealization P r H Υ Ξ β) (T : ℕ) :
    Integrable (fun ω => (((H ω).deliveries T).card : ℝ)) P := by
  have hsuccess : Measurable (fun ω => (R.successes T (R.seed ω, R.sample ω) : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
      ((R.successes_measurable T).comp (R.measurable_seed.prodMk R.measurable_sample))
  have hJ : Measurable (fun ω => (((H ω).deliveries T).card : ℝ)) := by
    simpa only [R.delivery_count] using hsuccess
  refine (integrable_const (T : ℝ)).mono' hJ.aestronglyMeasurable ?_
  filter_upwards [] with ω
  rw [R.delivery_count, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (R.successes_le T (R.seed ω, R.sample ω))

/-- Lemma 1 for a class of measurable CRA policies. An upper bound on
unconditional expected successes of each actual run gives each capacity
bound, with the stability criterion chosen independently. -/
theorem seeded_packet_capacity_le_of_actual_throughput (P : Measure Ω) [IsProbabilityMeasure P]
    (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop)
    (run : ∀ r H, permits r H → SeededPacketRealization P r H Υ Ξ β)
    {c : ℝ} (hc : 0 < c)
    (hcap : ∀ r H (hp : permits r H) (T : ℕ), 0 < T →
      (∫ ω, ((run r H hp).successes T ((run r H hp).seed ω, (run r H hp).sample ω) : ℝ) ∂P) ≤ c * T) :
    sSup (packetRatesWithStability permits (PacketHistory.backlogStable P)) ≤ c ∧
      sSup (packetRatesWithStability permits (PacketHistory.finiteCesaroMeanDelay P)) ≤ c := by
  have hdelivery (r : ℝ≥0) (H : Ω → PacketHistory κ) (hp : permits r H) (T : ℕ) (hT : 0 < T) :
      (∫ ω, (((H ω).deliveries T).card : ℝ) ∂P) ≤ c * T := by
    simpa only [(run r H hp).delivery_count] using hcap r H hp T hT
  refine ⟨stable_capacity_le hc ?_, stable_capacity_le hc ?_⟩
  · rintro x ⟨r, H, rfl, hp, hs⟩
    let R := run r H hp
    exact packet_stable_rate_le H R.arrival_law R.delivery_integrable (hdelivery r H hp) hs
  · rintro x ⟨r, H, rfl, hp, hD, hd⟩
    obtain ⟨L, hL, hbound⟩ := (finite_cesaro_delay_iff_eventually_le _).mp hd
    let R := run r H hp
    exact packet_delay_rate_le H R.arrival_law R.delivery_integrable (hdelivery r H hp) hD hL hbound

/-- Lemma 1 for all measurable CRA realizations of the specified types.
The premise concerns the actual common-seed run on the original probability
space. The arrival rate is supplied by Poisson counts at integer horizons. -/
theorem seeded_cra_stability_reduction (P : Measure Ω) [IsProbabilityMeasure P]
    {c : ℝ} (hc : 0 < c)
    (hcap : ∀ (r : ℝ≥0) (H : Ω → PacketHistory κ)
      (R : SeededPacketRealization P r H Υ Ξ β) (T : ℕ), 0 < T →
      (∫ ω, (R.successes T (R.seed ω, R.sample ω) : ℝ) ∂P) ≤ c * T) :
    let permits := fun (r : ℝ≥0) (H : Ω → PacketHistory κ) =>
      Nonempty (SeededPacketRealization P r H Υ Ξ β)
    sSup (packetRatesWithStability permits (PacketHistory.backlogStable P)) ≤ c ∧
      sSup (packetRatesWithStability permits (PacketHistory.finiteCesaroMeanDelay P)) ≤ c := by
  exact seeded_packet_capacity_le_of_actual_throughput P _
    (fun _ _ hp => Classical.choice hp) hc (fun r H hp => hcap r H (Classical.choice hp))

/-- A finite set of arrivals below a cutoff is an initial interval of
labels when arrival times are indexed in chronological order. -/
theorem chronological_prefix_of_card {α : Type*} [Preorder α]
    (arrival : ℕ → α) (hmono : Monotone arrival) (cutoff : α)
    (before : Finset ℕ) (hbefore : ∀ k, k ∈ before ↔ arrival k < cutoff) (k : ℕ) :
    k < before.card ↔ arrival k < cutoff := by
  classical
  let hex := Infinite.exists_notMem_finset before
  let first := Nat.find hex
  have hfirst : first ∉ before := Nat.find_spec hex
  have he : before = Finset.range first := by
    ext n
    rw [Finset.mem_range]
    constructor
    · intro hn
      by_contra hlt
      have ha : arrival first < cutoff := (hmono (le_of_not_gt hlt)).trans_lt ((hbefore n).mp hn)
      exact hfirst ((hbefore first).mpr ha)
    · intro hn
      by_contra hnot
      exact (Nat.find_min hex hn) hnot
  rw [he, Finset.card_range]
  exact Finset.mem_range.symm.trans (by rw [← he]; exact hbefore k)

/-- The chronological window prefix condition follows almost surely from
the arrival ordering and the cardinality of the pre-cutoff record. -/
theorem chronological_prefix_of_card_ae {α : Type*} [Preorder α] (P : Measure Ω)
    (arrival : Ω → ℕ → α) (cutoff : α) (before : Ω → Finset ℕ) (count : Ω → ℕ)
    (hmono : ∀ᵐ ω ∂P, Monotone (arrival ω))
    (hbefore : ∀ᵐ ω ∂P, (∀ k, k ∈ before ω ↔ arrival ω k < cutoff) ∧ count ω = (before ω).card) :
    ∀ᵐ ω ∂P, ∀ k, k < count ω ↔ arrival ω k < cutoff := by
  filter_upwards [hmono, hbefore] with ω hm ⟨hb, hn⟩ k
  rw [hn]
  exact chronological_prefix_of_card (arrival ω) hm cutoff (before ω) hb k

/-- The padded window through time T+1 can use the arrival count already
present in the indexed field whenever the physical times are chronological. -/
theorem IndexedPacketField.paddedWindow_prefix (field : IndexedPacketField Ξ ℕ β)
    (T : ℕ) (x : Ξ) (hmono : Monotone (fun k => field.arrival k x)) (k : ℕ) :
    k < (field.arrived (T + 1) x).card ↔ (field.arrival k x : ℝ) < (T : ℝ) + 1 := by
  have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by norm_num
  rw [← hcast, ← NNReal.coe_natCast, NNReal.coe_lt_coe]
  exact chronological_prefix_of_card (fun j => field.arrival j x) hmono
    ((T + 1 : ℕ) : ℝ≥0) (field.arrived (T + 1) x) (field.mem_arrived (T + 1) x) k

open Lean Elab Command in
run_cmd do
  for n in [``attainablePacketRates_eq_union_stabilities,
      ``SeededPacketRealization.delivery_integrable, ``seeded_packet_capacity_le_of_actual_throughput,
      ``seeded_cra_stability_reduction, ``chronological_prefix_of_card, ``chronological_prefix_of_card_ae,
      ``IndexedPacketField.paddedWindow_prefix] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
