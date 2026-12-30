import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPacketRun
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPosterior
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ChronologicalPacketField
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialWindowPolicy

/-! Zero rate and zero-intensity windows for the marked packet run. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A zero-rate Poisson count is identically zero. -/
theorem poissonMeasure_zero_dirac : poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
  apply Measure.ext_of_singleton
  intro n
  rw [poissonMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton n)]
  cases n <;> simp

/-- With no possible packet identity, the success count is zero for every
choice of winner process. -/
theorem packetSlotSuccessCount_empty {κ Ω : Type*} [IsEmpty κ]
    (winner : ℕ → Ω → Option κ) (t : ℕ) (ω : Ω) :
    packetSlotSuccessCount winner t ω = 0 := by
  have h (s : ℕ) : winner s ω = none := by
    cases winner s ω with
    | none => rfl
    | some k => exact isEmptyElim k
  simp [packetSlotSuccessCount, h]

/-- An empty packet configuration produces no successes under the actual
run, regardless of the decision or feedback history. -/
theorem markedPacketRunSuccesses_empty {τ β : Type*} [MeasurableSpace τ] [MeasurableSpace β]
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool)
    (z : PoissonCellConfiguration (τ × β)) (hz : z.1 = 0) (T : ℕ) :
    markedPacketRunSuccesses available decision T z = 0 := by
  obtain ⟨n, points⟩ := z
  change n = 0 at hz
  subst n
  exact packetSlotSuccessCount_empty _ T ()

private theorem markedPacketRun_zero_ae_of_zero_count {Ω τ β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace τ] [MeasurableSpace β]
    (P : Measure Ω) (packet : Ω → PoissonCellConfiguration (τ × β))
    (hcount : HasLaw (fun ω => (packet ω).1) (poissonMeasure 0) P)
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool) :
    ∀ᵐ ω ∂P, ∀ T, markedPacketRunSuccesses available decision T (packet ω) = 0 := by
  rw [poissonMeasure_zero_dirac] at hcount
  filter_upwards [hcount.ae_eq_of_dirac] with ω hω T
  exact markedPacketRunSuccesses_empty available decision (packet ω) hω T

/-- A finite packet window of intensity zero has zero actual throughput,
including when the configuration is realized on another probability space. -/
theorem markedPacketRun_zero_ae_of_window_null {Ω τ β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace τ] [MeasurableSpace β]
    (μ : Measure (τ × β)) (C : Set (τ × β)) (hC : μ C = 0)
    (P : Measure Ω) (packet : Ω → PoissonCellConfiguration (τ × β))
    (hpacket : HasLaw packet (spatialPoissonCellLaw μ C) P)
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool) :
    ∀ᵐ ω ∂P, ∀ T, markedPacketRunSuccesses available decision T (packet ω) = 0 := by
  have hcount : HasLaw (fun z : PoissonCellConfiguration (τ × β) => z.1) (poissonMeasure 0)
      (spatialPoissonCellLaw μ C) := by
    refine ⟨measurable_configuration_count.aemeasurable, ?_⟩
    rw [spatial_poisson_null_cell μ C hC, Measure.map_dirac' measurable_configuration_count,
      poissonMeasure_zero_dirac]
  exact markedPacketRun_zero_ae_of_zero_count P packet (hcount.fun_comp hpacket) available decision

/-- Every intensity-null marked window contributes zero expected successes. -/
theorem markedPacketRun_integral_zero_of_window_null {τ β : Type*}
    [MeasurableSpace τ] [MeasurableSpace β]
    (μ : Measure (τ × β)) (C : Set (τ × β)) (hC : μ C = 0)
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool) (T : ℕ) :
    (∫ z, (markedPacketRunSuccesses available decision T z : ℝ) ∂(spatialPoissonCellLaw μ C)) = 0 := by
  have he := markedPacketRun_zero_ae_of_window_null μ C hC (spatialPoissonCellLaw μ C) id
    HasLaw.id available decision
  have hzero : (fun z => (markedPacketRunSuccesses available decision T z : ℝ))
      =ᵐ[spatialPoissonCellLaw μ C] fun _ => 0 :=
    he.mono fun _ hz => congrArg (fun n : ℕ => (n : ℝ)) (hz T)
  rw [integral_congr_ae hzero, integral_zero]

/-- With zero packet rate there is no timestamp or mark to sample, even if
the time measure was formed by conditioning on a null window. -/
theorem chronologicalMarkedPacketLaw_zero {β : Type*} [MeasurableSpace β]
    (ν : Measure ℝ) (ρ : Measure β) :
    chronologicalMarkedPacketLaw 0 ν ρ =
      Measure.dirac (⟨0, Fin.elim0⟩ : PoissonCellConfiguration (ℝ × β)) := by
  rw [chronologicalMarkedPacketLaw, poissonMeasure_zero_dirac]
  ext B hB
  rw [Measure.sum_apply _ hB, tsum_eq_single 0]
  · have hsort : (chronologicalPacketTimes : (Fin 0 → ℝ) → Fin 0 → ℝ) = fun _ => Fin.elim0 :=
      funext fun _ => funext fun i => Fin.elim0 i
    have hpack : (Sigma.mk (β := fun n : ℕ => Fin n → ℝ × β) 0 ∘ pairPacketCoords 0) =
        fun _ => (⟨0, Fin.elim0⟩ : PoissonCellConfiguration (ℝ × β)) := by
      funext z
      exact congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)
    rw [Measure.dirac_apply_of_mem (mem_singleton (0 : ℕ)), one_smul,
      Measure.pi_of_empty _ Fin.elim0, Measure.pi_of_empty _ Fin.elim0, hsort, Measure.map_const,
      Measure.dirac_apply_of_mem (mem_univ _), one_smul, Measure.dirac_prod_dirac, hpack,
      Measure.map_const, Measure.dirac_apply_of_mem (mem_univ _), one_smul]
  · intro n hn
    rw [Measure.dirac_apply' _ (measurableSet_singleton n)]
    simp [hn]

private theorem chronologicalMarkedPacketLaw_zero_count {β : Type*} [MeasurableSpace β]
    (ν : Measure ℝ) (ρ : Measure β) :
    HasLaw (fun z : PoissonCellConfiguration (ℝ × β) => z.1) (poissonMeasure 0)
      (chronologicalMarkedPacketLaw 0 ν ρ) := by
  refine ⟨measurable_configuration_count.aemeasurable, ?_⟩
  rw [chronologicalMarkedPacketLaw_zero, Measure.map_dirac' measurable_configuration_count,
    poissonMeasure_zero_dirac]

/-- At zero chronological rate the actual marked packet run has zero
expected successes. -/
theorem chronological_markedPacketRun_integral_zero {β : Type*} [MeasurableSpace β]
    (ν : Measure ℝ) (ρ : Measure β)
    (available : ℕ → Set ℝ) (decision : ℕ → List ℕ → ℝ × β → Bool) (T : ℕ) :
    (∫ z, (markedPacketRunSuccesses available decision T z : ℝ) ∂(chronologicalMarkedPacketLaw 0 ν ρ)) = 0 := by
  let P := chronologicalMarkedPacketLaw 0 ν ρ
  have hcount := chronologicalMarkedPacketLaw_zero_count ν ρ
  have he := markedPacketRun_zero_ae_of_zero_count P id hcount available decision
  have hzero : (fun z => (markedPacketRunSuccesses available decision T z : ℝ))
      =ᵐ[chronologicalMarkedPacketLaw 0 ν ρ] fun _ => 0 :=
    he.mono fun _ hz => congrArg (fun n : ℕ => (n : ℝ)) (hz T)
  rw [integral_congr_ae hzero, integral_zero]

/-- The actual seeded chronological CRA has zero expected successes in a
zero-intensity window covering the requested horizon. -/
theorem seededPacketPolicy_chronologicalWindow_integral_zero {Ξ Υ β : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Υ] [MeasurableSpace β]
    (P : Measure Ξ) (μ : Measure ℝ) (ρ : Measure β)
    (field : IndexedPacketField Ξ ℕ β)
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool)
    (N : Ξ → ℕ) (u : Υ) (T : ℕ) (B : ℝ) (hB : (T : ℝ) ≤ B)
    (hzero : μ (Ico 0 B) = 0)
    (hprefix : ∀ᵐ x ∂P, ∀ k, k < N x ↔ (field.arrival k x : ℝ) < B)
    (hlaw : HasLaw (indexedPacketWindow field N)
      (chronologicalMarkedPacketLaw (μ (Ico 0 B)).toNNReal (cond μ (Ico 0 B)) ρ) P) :
    (∫ x, (packetSlotSuccessCount (feedbackRunWinner (seededPacketPolicy field decision)) T (u, x) : ℝ) ∂P) = 0 := by
  have hrate : (μ (Ico 0 B)).toNNReal = 0 := by simp [hzero]
  rw [hrate] at hlaw
  have hcount := (chronologicalMarkedPacketLaw_zero_count (cond μ (Ico 0 B)) ρ).fun_comp hlaw
  have he := markedPacketRun_zero_ae_of_zero_count P (indexedPacketWindow field N) hcount
    (spatialWindowAvailable T) (spatialWindowDecision decision u)
  have hz : (fun x => (packetSlotSuccessCount (feedbackRunWinner (seededPacketPolicy field decision)) T (u, x) : ℝ))
      =ᵐ[P] fun _ => 0 := by
    filter_upwards [hprefix, he] with x hx hsucc
    rw [← (seededPacketPolicy_window_run field decision N u x T B hB hx).2, hsucc T, Nat.cast_zero]
  rw [integral_congr_ae hz, integral_zero]

/-- The finite-window representation of actual CRA throughput holds for
every finite intensity, including a null time window. -/
theorem seededPacketPolicy_chronologicalWindow_integral_of_finite {Ξ Υ β : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Υ] [MeasurableSpace β]
    (P : Measure Ξ) (μ : Measure ℝ) [SFinite μ] (ρ : Measure β) [IsProbabilityMeasure ρ]
    (field : IndexedPacketField Ξ ℕ β)
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool)
    (hd : ∀ t h, Measurable (decision t h)) (N : Ξ → ℕ) (u : Υ) (T : ℕ)
    (B : ℝ) (hB : (T : ℝ) ≤ B) (hfin : μ (Ico 0 B) ≠ ∞)
    (hprefix : ∀ᵐ x ∂P, ∀ k, k < N x ↔ (field.arrival k x : ℝ) < B)
    (hlaw : HasLaw (indexedPacketWindow field N)
      (chronologicalMarkedPacketLaw (μ (Ico 0 B)).toNNReal (cond μ (Ico 0 B)) ρ) P) :
    (∫ x, (packetSlotSuccessCount (feedbackRunWinner (seededPacketPolicy field decision)) T (u, x) : ℝ) ∂P) =
      ∫ z, (markedPacketRunSuccesses (spatialWindowAvailable T) (spatialWindowDecision decision u) T z : ℝ)
        ∂(spatialPoissonCellLaw (μ.prod ρ) (Ico 0 B ×ˢ (univ : Set β))) := by
  by_cases hz : μ (Ico 0 B) = 0
  · have hzero : (μ.prod ρ) (Ico 0 B ×ˢ (univ : Set β)) = 0 := by
      rw [Measure.prod_prod, hz, zero_mul]
    rw [seededPacketPolicy_chronologicalWindow_integral_zero P μ ρ field decision N u T B hB hz hprefix hlaw,
      markedPacketRun_integral_zero_of_window_null (μ.prod ρ) _ hzero]
  · exact seededPacketPolicy_chronologicalWindow_integral P μ ρ field decision hd N u T B hB hz hfin hprefix hlaw

/-- At rate zero the sample's arrival count at the horizon is zero. Every
earlier candidate transmission set is therefore empty for every fixed seed. -/
theorem SeededPacketRealization.fixedSeed_success_integral_zero
    {Ω κ Υ Ξ β : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    [MeasurableSpace Υ] [MeasurableSpace Ξ] [MeasurableSpace β]
    {P : Measure Ω} {H : Ω → PacketHistory κ}
    (R : SeededPacketRealization P 0 H Υ Ξ β) (T : ℕ) (u : Υ) :
    (∫ x, (R.successes T (u, x) : ℝ) ∂(P.map R.sample)) = 0 := by
  have hcount := R.count_law T
  rw [zero_mul, poissonMeasure_zero_dirac] at hcount
  have hsucc : (fun x => (R.successes T (u, x) : ℝ)) =ᵐ[P.map R.sample] fun _ => 0 := by
    filter_upwards [hcount.ae_eq_of_dirac] with x hx
    have hArrived (s : ℕ) (hs : s ≤ T) : R.field.arrived s x = ∅ := by
      have hsub : R.field.arrived s x ⊆ R.field.arrived T x := by
        intro k hk
        exact (R.field.mem_arrived T x k).mpr
          (((R.field.mem_arrived s x k).mp hk).trans_le (Nat.cast_le.mpr hs))
      rw [Finset.card_eq_zero.mp hx] at hsub
      exact Finset.subset_empty.mp hsub
    have hwin (s : ℕ) (hs : s ∈ Finset.range T) :
        feedbackRunWinner (seededPacketPolicy R.field R.decision) s (u, x) = none := by
      have he := hArrived s (Nat.le_of_lt (Finset.mem_range.mp hs))
      simp [feedbackRunWinner, feedbackPolicySlot, seededPacketPolicy, he, collisionPacketWinner]
    have hfilter : ((Finset.range T).filter fun s =>
        (feedbackRunWinner (seededPacketPolicy R.field R.decision) s (u, x)).isSome) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro s hs
      simp [hwin s hs]
    simp [SeededPacketRealization.successes, packetSlotSuccessCount, hfilter]
  rw [integral_congr_ae hsucc, integral_zero]

/-- A zero-rate Poisson arrival history contains no arrivals and hence no
deliveries at any finite horizon, almost surely. -/
theorem packetHistory_zero_rate_empty {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : Ω → PacketHistory κ)
    (hN : ∀ t, HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure 0) P) :
    ∀ᵐ ω ∂P, ∀ t, (H ω).arrivals t = ∅ ∧ (H ω).deliveries t = ∅ := by
  have ha (t : ℕ) : ∀ᵐ ω ∂P, (H ω).arrivals t = ∅ := by
    have ht := hN t
    rw [poissonMeasure_zero_dirac] at ht
    exact (ht.ae_eq_of_dirac).mono fun ω hω => Finset.card_eq_zero.mp hω
  filter_upwards [ae_all_iff.mpr ha] with ω hω t
  have hs := (H ω).deliveries_subset_arrivals t
  rw [hω t] at hs
  exact ⟨hω t, Finset.subset_empty.mp hs⟩

/-- A permitted zero-rate packet history is stable since the normalized
backlog vanishes almost surely at every horizon. -/
theorem packetHistory_zero_rate_attainable {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (P : Measure Ω) [IsProbabilityMeasure P] (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop)
    (H : Ω → PacketHistory κ) (hH : permits 0 H)
    (hN : ∀ t, HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure 0) P) :
    (0 : ℝ) ∈ attainablePacketRates P permits := by
  refine ⟨0, H, rfl, hH, Or.inl ?_⟩
  have hz : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) Filter.atTop (fun _ => 0) := by
    intro ε hε
    simpa [not_le_of_gt hε] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) Filter.atTop (nhds 0))
  refine hz.congr (fun t => ?_) Filter.EventuallyEq.rfl
  exact (packetHistory_zero_rate_empty P H hN).mono fun ω hw =>
    by simp [PacketHistory.backlog, (hw t).1]

/-- The positive-rate throughput estimate suffices for the packet capacity
bound since a zero-rate history has no deliveries. -/
theorem packet_capacity_le_of_pos_rate_throughput {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (P : Measure Ω) [IsProbabilityMeasure P] (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop)
    {c : ℝ} (hc : 0 < c)
    (hN : ∀ r H, permits r H → ∀ t, HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure (r * t)) P)
    (hJ : ∀ r H, 0 < r → permits r H → ∀ t, Integrable (fun ω => (((H ω).deliveries t).card : ℝ)) P)
    (hcap : ∀ r H, 0 < r → permits r H → ∀ t : ℕ, 0 < t →
      (∫ ω, (((H ω).deliveries t).card : ℝ) ∂P) ≤ c * t) :
    sSup (attainablePacketRates P permits) ≤ c := by
  have hz (H : Ω → PacketHistory κ) (hH : permits 0 H) (t : ℕ) :
      (fun ω => (((H ω).deliveries t).card : ℝ)) =ᵐ[P] fun _ => 0 := by
    have h := packetHistory_zero_rate_empty P H (fun u => by simpa using hN 0 H hH u)
    exact h.mono fun ω hω => by simp [(hω t).2]
  apply packet_capacity_le P permits hc hN
  · intro r H hH t
    rcases eq_or_lt_of_le (show 0 ≤ r from r.property) with hr | hr
    · subst r
      exact (integrable_const (0 : ℝ)).congr (hz H hH t).symm
    · exact hJ r H hr hH t
  · intro r H hH t ht
    rcases eq_or_lt_of_le (show 0 ≤ r from r.property) with hr | hr
    · subst r
      rw [integral_congr_ae (hz H hH t), integral_zero]
      exact mul_nonneg hc.le (Nat.cast_nonneg _)
    · exact hcap r H hr hH t ht

open Lean Elab Command in
run_cmd do
  for n in [``poissonMeasure_zero_dirac, ``packetSlotSuccessCount_empty, ``markedPacketRunSuccesses_empty,
      ``markedPacketRun_zero_ae_of_window_null, ``markedPacketRun_integral_zero_of_window_null,
      ``chronologicalMarkedPacketLaw_zero, ``chronological_markedPacketRun_integral_zero,
      ``seededPacketPolicy_chronologicalWindow_integral_zero, ``seededPacketPolicy_chronologicalWindow_integral_of_finite,
      ``SeededPacketRealization.fixedSeed_success_integral_zero,
      ``packetHistory_zero_rate_empty, ``packetHistory_zero_rate_attainable,
      ``packet_capacity_le_of_pos_rate_throughput] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
