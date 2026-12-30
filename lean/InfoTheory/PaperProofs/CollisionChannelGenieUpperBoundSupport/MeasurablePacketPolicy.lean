import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.OperationalEmbedding
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PacketCapacity
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.CommonSeedAveraging
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.CesaroDelay
import Mathlib.Logic.Equiv.List

/-! Measurability of indexed packet policies with finite arrival prefixes
and joint private-mark/common-seed decisions. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ] [Countable κ]

private def MeasurableFibers {A : Type*} (f : Ω → A) : Prop :=
  ∀ a, MeasurableSet (f ⁻¹' {a})

private theorem MeasurableFibers.preimage {A : Type*} [Countable A]
    {f : Ω → A} (hf : MeasurableFibers f) (S : Set A) :
    MeasurableSet (f ⁻¹' S) := by
  have he : f ⁻¹' S = ⋃ a : S, f ⁻¹' {a.val} := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨f ω, h⟩, rfl⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.mp h
      change f ω ∈ S
      rw [show f ω = a.val from ha]
      exact a.property
  rw [he]
  exact MeasurableSet.iUnion fun a => hf a.val

private theorem MeasurableFibers.comp {A B : Type*} [Countable A]
    {f : Ω → A} (hf : MeasurableFibers f) (g : A → B) :
    MeasurableFibers (g ∘ f) :=
  fun b => hf.preimage (g ⁻¹' {b})

private theorem MeasurableFibers.cases {A B : Type*} [Countable A]
    {f : Ω → A} (hf : MeasurableFibers f) {g : A → Ω → B}
    (hg : ∀ a, MeasurableFibers (g a)) : MeasurableFibers (fun ω => g (f ω) ω) := by
  intro b
  have he : (fun ω => g (f ω) ω) ⁻¹' {b} =
      ⋃ a, (f ⁻¹' {a}) ∩ (g a ⁻¹' {b}) := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨f ω, rfl, h⟩
    · intro h
      obtain ⟨a, ha, hb⟩ := mem_iUnion.mp h
      change g (f ω) ω = b
      rw [show f ω = a from ha]
      exact hb
  rw [he]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hg a b)

private theorem countableFeedbackState : Countable (CollisionPolicyState κ ℕ) :=
  Function.Injective.countable (f := fun (s : CollisionPolicyState κ ℕ) => (s.reports, s.delivered)) (by
    rintro ⟨h, d⟩ ⟨h', d'⟩ he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    rfl)

/-- The winner in slot t for the feedback-only policy on this realization. -/
def feedbackRunWinner (policy : Ω → ℕ → List ℕ → Finset κ) (t : ℕ) (ω : Ω) : Option κ :=
  (feedbackPolicySlot (policy ω) t (collisionPolicyRun (feedbackPolicySlot (policy ω)) t)).2

private theorem feedbackRun_state_fibers (policy : Ω → ℕ → List ℕ → Finset κ)
    (hp : ∀ t h, MeasurableFibers (fun ω => policy ω t h)) (t : ℕ) :
    MeasurableFibers (fun ω => collisionPolicyRun (feedbackPolicySlot (policy ω)) t) := by
  let _ : Countable (CollisionPolicyState κ ℕ) := countableFeedbackState
  induction t with
  | zero =>
    intro state
    have he : (fun ω : Ω => collisionPolicyRun (feedbackPolicySlot (policy ω)) 0) =
        (fun _ => (⟨[], ∅⟩ : CollisionPolicyState κ ℕ)) := rfl
    rw [he]
    by_cases h : (⟨[], ∅⟩ : CollisionPolicyState κ ℕ) = state <;> simp [h]
  | succ t ih =>
    refine ih.cases (g := fun s ω => s.advance (feedbackPolicySlot (policy ω) t s)) ?_
    intro s
    exact (hp t s.reports).comp (fun chosen => s.advance
      (feedbackPolicySlot (fun _ _ => chosen) t s))

private theorem feedbackRun_winner_fibers (policy : Ω → ℕ → List ℕ → Finset κ)
    (hp : ∀ t h, MeasurableFibers (fun ω => policy ω t h)) (t : ℕ) :
    MeasurableFibers (feedbackRunWinner policy t) := by
  let _ : Countable (CollisionPolicyState κ ℕ) := countableFeedbackState
  refine (feedbackRun_state_fibers policy hp t).cases
    (g := fun s ω => (feedbackPolicySlot (policy ω) t s).2) ?_
  intro s
  exact (hp t s.reports).comp (fun chosen => (feedbackPolicySlot (fun _ _ => chosen) t s).2)

/-- Finite-horizon success is measurable if every fixed-history set of
potential transmitters has measurable fibers. -/
theorem feedbackRun_successCount_measurable (policy : Ω → ℕ → List ℕ → Finset κ)
    (hp : ∀ t h S, MeasurableSet ((fun ω => policy ω t h) ⁻¹' {S})) (T : ℕ) :
    Measurable (packetSlotSuccessCount (feedbackRunWinner policy) T) := by
  have he : packetSlotSuccessCount (feedbackRunWinner policy) T =
      fun ω => ∑ s ∈ Finset.range T, if (feedbackRunWinner policy s ω).isSome then 1 else 0 := by
    funext ω
    simp [packetSlotSuccessCount]
  rw [he]
  refine Finset.measurable_sum _ fun s _ => Measurable.ite ?_ measurable_const measurable_const
  exact (feedbackRun_winner_fibers policy hp s).preimage {o | o.isSome}

variable {Ξ Υ β : Type*} [MeasurableSpace Ξ] [MeasurableSpace Υ] [MeasurableSpace β]

/-- Measurable marked packet coordinates and the finite set arriving before
each slot boundary. The arrival time and private mark are functions of the
packet field alone. -/
structure IndexedPacketField (Ξ κ β : Type*) [MeasurableSpace Ξ] [MeasurableSpace β] where
  arrival : κ → Ξ → ℝ≥0
  mark : κ → Ξ → β
  arrived : ℕ → Ξ → Finset κ
  mem_arrived : ∀ t x k, k ∈ arrived t x ↔ arrival k x < (t : ℝ≥0)
  arrival_measurable : ∀ k, Measurable (arrival k)
  mark_measurable : ∀ k, Measurable (mark k)

/-- For a fixed seed and ternary prefix, select the available marked
packets whose Borel decision is to transmit. The feedback engine removes
previous winners before applying the collision rule. -/
def seededPacketPolicy (field : IndexedPacketField Ξ κ β)
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool)
    (z : Υ × Ξ) (t : ℕ) (h : List ℕ) : Finset κ :=
  (field.arrived t z.2).filter fun k => decision t h ((field.arrival k z.2, field.mark k z.2), z.1)

private theorem seededPacketPolicy_fibers (field : IndexedPacketField Ξ κ β)
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool)
    (hd : ∀ t h, Measurable (decision t h)) (t : ℕ) (h : List ℕ) :
    MeasurableFibers (fun z => seededPacketPolicy field decision z t h) := by
  intro S
  let input (k : κ) (z : Υ × Ξ) := ((field.arrival k z.2, field.mark k z.2), z.1)
  have hmem (k : κ) : MeasurableSet {z : Υ × Ξ | k ∈ seededPacketPolicy field decision z t h} := by
    have hinput : Measurable (input k) := ((field.arrival_measurable k).comp measurable_snd
      |>.prodMk ((field.mark_measurable k).comp measurable_snd)).prodMk measurable_fst
    have ha : MeasurableSet {z : Υ × Ξ | field.arrival k z.2 < (t : ℝ≥0)} :=
      measurableSet_lt ((field.arrival_measurable k).comp measurable_snd) measurable_const
    have hb : MeasurableSet {z : Υ × Ξ | decision t h (input k z) = true} :=
      ((hd t h).comp hinput) (measurableSet_singleton true)
    have he : {z : Υ × Ξ | k ∈ seededPacketPolicy field decision z t h} =
        {z | field.arrival k z.2 < (t : ℝ≥0)} ∩ {z | decision t h (input k z) = true} := by
      ext z
      simp [seededPacketPolicy, field.mem_arrived, input]
    rw [he]
    exact ha.inter hb
  have he : (fun z => seededPacketPolicy field decision z t h) ⁻¹' {S} =
      ⋂ k, {z | k ∈ seededPacketPolicy field decision z t h ↔ k ∈ S} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : k ∈ S
  · simpa only [hk, iff_true] using hmem k
  · have he : {z | k ∈ seededPacketPolicy field decision z t h ↔ k ∈ S} =
        {z | k ∈ seededPacketPolicy field decision z t h}ᶜ := by ext z; simp [hk]
    rw [he]
    exact (hmem k).compl

/-- The success count is jointly measurable in the common seed and the
indexed packet field. -/
theorem seededPacketSuccessCount_measurable (field : IndexedPacketField Ξ κ β)
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool)
    (hd : ∀ t h, Measurable (decision t h)) (T : ℕ) :
    Measurable (packetSlotSuccessCount (feedbackRunWinner (seededPacketPolicy field decision)) T) :=
  feedbackRun_successCount_measurable (seededPacketPolicy field decision)
    (seededPacketPolicy_fibers field decision hd) T

private def onePiecePacketScan (sent : Finset κ) : PacketCountScan Unit sent where
  pieces := [⟨(), .fresh, fun _ => sent.card, fun _ => 0⟩]
  count_sum := by simp
  singletonPacket := fun _ => collisionPacketWinner sent
  singleton_mem := by
    intro p hp hcard
    have he : p = (⟨(), .fresh, fun _ => sent.card, fun _ => 0⟩ : GenieCountPiece Unit Unit) :=
      List.mem_singleton.mp hp
    subst p
    change sent.card = 1 at hcard
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    exact ⟨u, by simp [hu], (collisionPacketWinner_eq_some sent u).mpr hu⟩

omit [Countable κ] in
/-- Count the successes of the Borel feedback policy via its exact
one-piece genie embedding. The pathwise record identifies deliveries. -/
theorem feedbackRun_successCount_eq_deliveries
    (H : PacketHistory κ) (policy : ℕ → List ℕ → Finset κ)
    (hrecord : ∀ t, H.deliveries t = (collisionPolicyRun (feedbackPolicySlot policy) t).delivered)
    (T : ℕ) :
    (H.deliveries T).card = ((Finset.range T).filter fun t =>
      ((feedbackPolicySlot policy t (collisionPolicyRun (feedbackPolicySlot policy) t)).2).isSome).card := by
  let plan := fun (_ : ℕ) (_ : List (PacketScanReport Unit)) (sent : Finset κ) => onePiecePacketScan sent
  have h := embeddedGeniePolicy_success_count H policy plan hrecord T
  have hslot (t : ℕ) :
      (embeddedGeniePolicySlot policy plan t (collisionPolicyRun (embeddedGeniePolicySlot policy plan) t)).2 =
      (feedbackPolicySlot policy t (collisionPolicyRun (feedbackPolicySlot policy) t)).2 :=
    congrArg Prod.snd (embeddedGeniePolicyRun_slot_eq policy plan t)
  simpa only [hslot] using h

/-- An indexed CRA realization under an independent common seed. The
packet-field marginal supplies the finite-horizon Poisson arrival counts.
The supplied history records the physical arrivals and the policy run's
deliveries on the same labeled packets. -/
structure SeededPacketRealization (P : Measure Ω) (rate : ℝ≥0)
    (H : Ω → PacketHistory κ) (Υ Ξ β : Type*) [MeasurableSpace Υ]
    [MeasurableSpace Ξ] [MeasurableSpace β] where
  field : IndexedPacketField Ξ κ β
  seed : Ω → Υ
  sample : Ω → Ξ
  decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool
  measurable_seed : Measurable seed
  measurable_sample : Measurable sample
  measurable_decision : ∀ t h, Measurable (decision t h)
  independent_seed : IndepFun seed sample P
  count_law : ∀ t, HasLaw (fun x => (field.arrived t x).card)
    (poissonMeasure (rate * t)) (P.map sample)
  arrivals_record : ∀ ω t, (H ω).arrivals t = field.arrived t (sample ω)
  deliveries_record : ∀ ω t, (H ω).deliveries t =
    (collisionPolicyRun (feedbackPolicySlot (seededPacketPolicy field decision (seed ω, sample ω))) t).delivered

variable {P : Measure Ω} [IsProbabilityMeasure P] {rate : ℝ≥0} {H : Ω → PacketHistory κ}

/-- Horizon success count for the jointly measurable, seeded policy. -/
def SeededPacketRealization.successes (R : SeededPacketRealization P rate H Υ Ξ β) (T : ℕ) :
    Υ × Ξ → ℕ :=
  packetSlotSuccessCount (feedbackRunWinner (seededPacketPolicy R.field R.decision)) T

omit [IsProbabilityMeasure P] in
theorem SeededPacketRealization.successes_measurable
    (R : SeededPacketRealization P rate H Υ Ξ β) (T : ℕ) : Measurable (R.successes T) :=
  seededPacketSuccessCount_measurable R.field R.decision R.measurable_decision T

omit [Countable κ] [IsProbabilityMeasure P] in
theorem SeededPacketRealization.successes_le (R : SeededPacketRealization P rate H Υ Ξ β)
    (T : ℕ) (z : Υ × Ξ) : R.successes T z ≤ T := by
  exact ((Finset.range T).card_filter_le
    (fun s => (feedbackRunWinner (seededPacketPolicy R.field R.decision) s z).isSome)).trans_eq
      (Finset.card_range T)

omit [Countable κ] [IsProbabilityMeasure P] in
theorem SeededPacketRealization.arrival_law (R : SeededPacketRealization P rate H Υ Ξ β) (t : ℕ) :
    HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure (rate * t)) P := by
  have hs : HasLaw R.sample (P.map R.sample) P := ⟨R.measurable_sample.aemeasurable, rfl⟩
  have h := (R.count_law t).comp hs
  have he : (fun ω => ((H ω).arrivals t).card) =
      (fun x => (R.field.arrived t x).card) ∘ R.sample := by
    funext ω
    rw [R.arrivals_record ω t]
    rfl
  rwa [he]

omit [Countable κ] [IsProbabilityMeasure P] in
theorem SeededPacketRealization.delivery_count
    (R : SeededPacketRealization P rate H Υ Ξ β) (T : ℕ) (ω : Ω) :
    ((H ω).deliveries T).card = R.successes T (R.seed ω, R.sample ω) :=
  feedbackRun_successCount_eq_deliveries (H ω)
    (seededPacketPolicy R.field R.decision (R.seed ω, R.sample ω)) (R.deliveries_record ω) T

/-- A fixed-seed throughput cap for a measurable CRA transfers to the actual
expected delivery count under independent common randomness. -/
theorem SeededPacketRealization.delivery_throughput
    (R : SeededPacketRealization P rate H Υ Ξ β) (T : ℕ) (c : ℝ)
    (hfixed : ∀ u, (∫ x, (R.successes T (u,x) : ℝ) ∂(P.map R.sample)) ≤ c * T) :
    Integrable (fun ω => (((H ω).deliveries T).card : ℝ)) P ∧
      (∫ ω, (((H ω).deliveries T).card : ℝ) ∂P) ≤ c * T := by
  let _ : IsProbabilityMeasure (P.map R.seed) :=
    (Measure.isProbabilityMeasure_map_iff R.measurable_seed.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map R.sample) :=
    (Measure.isProbabilityMeasure_map_iff R.measurable_sample.aemeasurable).mpr inferInstance
  have h := commonSeed_expected_successes_le P (P.map R.seed) (P.map R.sample)
    R.seed R.sample R.measurable_seed R.measurable_sample rfl rfl R.independent_seed
    T c (R.successes T) (R.successes_measurable T) (R.successes_le T)
    (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial) (fun u _ => hfixed u)
  simpa only [R.delivery_count T] using h

/-- Lemma 1 for the measurable CRA realizations above, with the finite
Cesàro criterion stated as a finite limsup of expected delay per slot. -/
theorem seeded_packet_capacity_le (P : Measure Ω) [IsProbabilityMeasure P]
    (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop)
    (run : ∀ rate H, permits rate H → SeededPacketRealization P rate H Υ Ξ β)
    {c : ℝ} (hc : 0 < c)
    (hfixed : ∀ rate H (hp : permits rate H) (T : ℕ), 0 < T → ∀ u,
      (∫ x, ((run rate H hp).successes T (u,x) : ℝ) ∂(P.map (run rate H hp).sample)) ≤ c * T) :
    sSup {x : ℝ | ∃ (rate : ℝ≥0) (H : Ω → PacketHistory κ),
      (rate : ℝ) = x ∧ permits rate H ∧
      (TendstoInMeasure P (fun t ω => (((H ω).backlog t).card : ℝ) / t) atTop
        (fun _ => (0 : ℝ)) ∨
        (∀ t, AEMeasurable (fun ω => (H ω).totalDelay t) P) ∧
          limsup (fun t : ℕ => (∫⁻ ω, (H ω).totalDelay t ∂P) / (t : ℝ≥0∞)) atTop < ∞)} ≤ c := by
  have hthroughput (rate : ℝ≥0) (H : Ω → PacketHistory κ) (hp : permits rate H) (T : ℕ) :
      Integrable (fun ω => (((H ω).deliveries T).card : ℝ)) P ∧
        (∫ ω, (((H ω).deliveries T).card : ℝ) ∂P) ≤ c * T := by
    apply (run rate H hp).delivery_throughput T c
    intro u
    by_cases hT : 0 < T
    · exact hfixed rate H hp T hT u
    · have hzero : T = 0 := by omega
      subst T
      norm_num [SeededPacketRealization.successes, packetSlotSuccessCount]
  have hcap := packet_capacity_le P permits hc
    (fun rate H hp => (run rate H hp).arrival_law)
    (fun rate H hp T => (hthroughput rate H hp T).1)
    (fun rate H hp T _ => (hthroughput rate H hp T).2)
  convert hcap using 2
  ext x
  constructor
  · rintro ⟨rate, H, rfl, hp, hs | ⟨hD, hd⟩⟩
    · exact ⟨rate, H, rfl, hp, Or.inl hs⟩
    · obtain ⟨L, hL, hlinear⟩ := (finite_cesaro_delay_iff_eventually_le _).mp hd
      exact ⟨rate, H, rfl, hp, Or.inr ⟨L, hL, hD, hlinear⟩⟩
  · rintro ⟨rate, H, rfl, hp, hs | ⟨L, hL, hD, hlinear⟩⟩
    · exact ⟨rate, H, rfl, hp, Or.inl hs⟩
    · exact ⟨rate, H, rfl, hp, Or.inr ⟨hD, (finite_cesaro_delay_iff_eventually_le _).mpr
        ⟨L, hL, hlinear⟩⟩⟩

open Lean Elab Command in
run_cmd do
  for n in [``feedbackRun_successCount_measurable, ``seededPacketSuccessCount_measurable,
      ``feedbackRun_successCount_eq_deliveries, ``SeededPacketRealization.arrival_law,
      ``SeededPacketRealization.delivery_throughput, ``seeded_packet_capacity_le] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
