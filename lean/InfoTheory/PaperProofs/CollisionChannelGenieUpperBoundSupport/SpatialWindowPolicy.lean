import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ChronologicalPacketField
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialPacketRun
import Lean.Util.CollectAxioms

/-! Finite chronological windows for the marked packet policy. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

section PacketEmbedding

variable {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']

omit [DecidableEq κ] [DecidableEq κ'] in
private theorem collisionPacketWinner_map_embedding (e : κ ↪ κ') (sent : Finset κ) :
    collisionPacketWinner (sent.map e) = (collisionPacketWinner sent).map e := by
  cases h : collisionPacketWinner sent with
  | some p =>
    apply (collisionPacketWinner_eq_some _ (e p)).mpr
    rw [(collisionPacketWinner_eq_some sent p).mp h, Finset.map_singleton]
  | none =>
    cases h' : collisionPacketWinner (sent.map e) with
    | none => rfl
    | some q =>
      have hm := (collisionPacketWinner_eq_some _ q).mp h'
      have hq : q ∈ sent.map e := by simp [hm]
      obtain ⟨p, _, hp⟩ := Finset.mem_map.mp hq
      have he : sent = {p} := Finset.map_injective e (by simpa [Finset.map_singleton, hp] using hm)
      have hb := (collisionPacketWinner_eq_some sent p).mpr he
      rw [h] at hb
      contradiction

/-- An injection from the finite local labels into the original labels
transports the feedback run through a horizon if the selected IDs match on
each slot of that horizon. -/
theorem feedbackPolicyRun_embed_prefix (e : κ ↪ κ') (localPolicy : ℕ → List ℕ → Finset κ)
    (fullPolicy : ℕ → List ℕ → Finset κ') (T : ℕ)
    (hselect : ∀ t < T, ∀ h, (localPolicy t h).map e = fullPolicy t h) :
    let s := collisionPolicyRun (feedbackPolicySlot localPolicy) T
    let b := collisionPolicyRun (feedbackPolicySlot fullPolicy) T
    s.reports = b.reports ∧ s.delivered.map e = b.delivered := by
  induction T with
  | zero => simp [collisionPolicyRun]
  | succ t ih =>
    let s := collisionPolicyRun (feedbackPolicySlot localPolicy) t
    let b := collisionPolicyRun (feedbackPolicySlot fullPolicy) t
    let sent := localPolicy t s.reports \ s.delivered
    let large := fullPolicy t b.reports \ b.delivered
    obtain ⟨hr, hd⟩ := ih (fun k hk => hselect k (Nat.lt_succ_of_lt hk))
    change s.delivered.map e = b.delivered at hd
    have hsent : sent.map e = large := by
      change (localPolicy t s.reports \ s.delivered).map e = fullPolicy t b.reports \ b.delivered
      rw [Finset.map_sdiff, hselect t (Nat.lt_succ_self t), hr, hd]
    have hw : (collisionPacketWinner sent).map e = collisionPacketWinner large :=
      (collisionPacketWinner_map_embedding e sent).symm.trans (congrArg collisionPacketWinner hsent)
    change (min sent.card 2 :: s.reports) = (min large.card 2 :: b.reports) ∧
      ((collisionPacketWinner sent).elim s.delivered (fun k => insert k s.delivered)).map e =
        (collisionPacketWinner large).elim b.delivered (fun k => insert k b.delivered)
    constructor
    · rw [← hsent, Finset.card_map, hr]
    · rw [← hw]
      cases collisionPacketWinner sent <;> simp [hd]

/-- Counting the successful slots gives exactly the number of delivered
packet IDs, because a delivered label is never eligible again. -/
theorem feedbackPolicyRun_delivered_card_eq_successes (policy : ℕ → List ℕ → Finset κ)
    (T : ℕ) :
    (collisionPolicyRun (feedbackPolicySlot policy) T).delivered.card =
      packetSlotSuccessCount (feedbackRunWinner (fun _ : Unit => policy)) T () := by
  let winner := feedbackRunWinner (fun _ : Unit => policy)
  change _ = packetSlotSuccessCount winner T ()
  induction T with
  | zero => simp [collisionPolicyRun, packetSlotSuccessCount]
  | succ t ih =>
    let s := collisionPolicyRun (feedbackPolicySlot policy) t
    have hi : s.delivered.card = ((Finset.range t).filter (fun u => (winner u ()).isSome)).card := ih
    have ht : t ∉ (Finset.range t).filter (fun u => (winner u ()).isSome) := by simp
    change ((winner t ()).elim s.delivered (fun k => insert k s.delivered)).card =
      ((Finset.range (t + 1)).filter (fun u => (winner u ()).isSome)).card
    rw [Finset.range_add_one, Finset.filter_insert]
    cases hw : winner t () with
    | none => simpa [hw] using hi
    | some k =>
      have hsent : policy t s.reports \ s.delivered = {k} :=
        (collisionPacketWinner_eq_some _ _).mp hw
      have hmem : k ∈ policy t s.reports \ s.delivered := by simp [hsent]
      have hfresh := (Finset.mem_sdiff.mp hmem).2
      simp [Finset.card_insert_of_notMem hfresh, Finset.card_insert_of_notMem ht, hi]

end PacketEmbedding

variable {Ξ Υ β : Type*} [MeasurableSpace Ξ] [MeasurableSpace Υ] [MeasurableSpace β]

/-- Truncate eligibility at the horizon, while keeping the exact strict
arrival-before-slot rule at every slot before that horizon. -/
def spatialWindowAvailable (T t : ℕ) : Set ℝ :=
  Ico (0 : ℝ) ((min t T : ℕ) : ℝ)

/-- For a fixed common seed, read the Borel CRA decision on the real-valued
arrival coordinate of a finite spatial configuration. -/
def spatialWindowDecision (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool) (u : Υ) :
    ℕ → List ℕ → ℝ × β → Bool :=
  fun t h p => decision t h ((p.1.toNNReal, p.2), u)

/-- The chronological prefix of the indexed field in real time coordinates. -/
def indexedPacketWindow (field : IndexedPacketField Ξ ℕ β) (N : Ξ → ℕ) :
    Ξ → PoissonCellConfiguration (ℝ × β) :=
  finitePacketConfiguration N (fun k x => (field.arrival k x : ℝ)) field.mark

omit [MeasurableSpace Υ] in
/-- Through slot T, every eligible indexed packet lies in the window before
B as soon as B is at least T. Later packets and ineligible packets in the
window have no effect on the feedback run or its success count. -/
theorem seededPacketPolicy_window_run (field : IndexedPacketField Ξ ℕ β)
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool) (N : Ξ → ℕ)
    (u : Υ) (x : Ξ) (T : ℕ) (B : ℝ) (hB : (T : ℝ) ≤ B)
    (hprefix : ∀ k, k < N x ↔ (field.arrival k x : ℝ) < B) :
    let z := indexedPacketWindow field N x
    let localRun := collisionPolicyRun (feedbackPolicySlot
      (markedPacketPolicy z (spatialWindowAvailable T) (spatialWindowDecision decision u))) T
    let fullRun := collisionPolicyRun (feedbackPolicySlot (seededPacketPolicy field decision (u, x))) T
    localRun.reports = fullRun.reports ∧
      markedPacketRunSuccesses (spatialWindowAvailable T) (spatialWindowDecision decision u) T z =
        packetSlotSuccessCount (feedbackRunWinner (seededPacketPolicy field decision)) T (u, x) := by
  let z := indexedPacketWindow field N x
  let localPolicy : ℕ → List ℕ → Finset (Fin (N x)) :=
    markedPacketPolicy z (spatialWindowAvailable T) (spatialWindowDecision decision u)
  let fullPolicy := seededPacketPolicy field decision (u, x)
  let embedding : Fin (N x) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hselect (t : ℕ) (ht : t < T) (h : List ℕ) :
      (localPolicy t h).map embedding = fullPolicy t h := by
    classical
    have hlocal (i : Fin (N x)) : i ∈ localPolicy t h ↔ (i : ℕ) ∈ fullPolicy t h := by
      change i ∈ markedPacketPolicy
        ⟨N x, fun j => ((field.arrival j.val x : ℝ), field.mark j.val x)⟩
        (spatialWindowAvailable T) (spatialWindowDecision decision u) t h ↔ _
      simp [fullPolicy, markedPacketPolicy, markedPacketTestRegion,
        spatialWindowAvailable, Nat.min_eq_left ht.le, spatialWindowDecision, seededPacketPolicy,
        field.mem_arrived]
      intro _
      rw [← NNReal.coe_natCast, NNReal.coe_lt_coe]
    ext k
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hlocal i).mp hi
    · intro hk
      have ha : field.arrival k x < (t : ℝ≥0) := by
        have he := (Finset.mem_filter.mp hk).1
        exact (field.mem_arrived t x k).mp he
      have hb : (field.arrival k x : ℝ) < B :=
        (show (field.arrival k x : ℝ) < (t : ℝ) by exact_mod_cast ha).trans_le
          ((Nat.cast_le.mpr ht.le).trans hB)
      let i : Fin (N x) := ⟨k, (hprefix k).mpr hb⟩
      exact ⟨i, (hlocal i).mpr hk, rfl⟩
  obtain ⟨hr, hd⟩ := feedbackPolicyRun_embed_prefix embedding localPolicy fullPolicy T hselect
  refine ⟨hr, ?_⟩
  change packetSlotSuccessCount (feedbackRunWinner (fun _ : Unit => localPolicy)) T () =
    packetSlotSuccessCount (feedbackRunWinner (fun _ : Unit => fullPolicy)) T ()
  rw [← feedbackPolicyRun_delivered_card_eq_successes, ← feedbackPolicyRun_delivered_card_eq_successes]
  rw [← hd, Finset.card_map]

omit [MeasurableSpace Υ] in
/-- Enlarging the window of the same chronological field preserves the
actual count of successes, including when the added points occupy a positive
but unused time interval. -/
theorem seededPacketPolicy_window_enlargement (field : IndexedPacketField Ξ ℕ β)
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool) (N M : Ξ → ℕ)
    (u : Υ) (x : Ξ) (T : ℕ) (B C : ℝ) (hB : (T : ℝ) ≤ B) (hC : B ≤ C)
    (hN : ∀ k, k < N x ↔ (field.arrival k x : ℝ) < B)
    (hM : ∀ k, k < M x ↔ (field.arrival k x : ℝ) < C) :
    markedPacketRunSuccesses (spatialWindowAvailable T) (spatialWindowDecision decision u) T
        (indexedPacketWindow field N x) =
      markedPacketRunSuccesses (spatialWindowAvailable T) (spatialWindowDecision decision u) T
        (indexedPacketWindow field M x) :=
  (seededPacketPolicy_window_run field decision N u x T B hB hN).2.trans
    (seededPacketPolicy_window_run field decision M u x T C (hB.trans hC) hM).2.symm

/-- Stable chronological ordering preserves the success statistic used by
the finite spatial drift theorem. -/
theorem markedPacketRunSuccesses_chronological (z : PoissonCellConfiguration (ℝ × β))
    (available : ℕ → Set ℝ) (decision : ℕ → List ℕ → ℝ × β → Bool) (T : ℕ) :
    markedPacketRunSuccesses available decision T (chronologicallyOrderedPackets z) =
      markedPacketRunSuccesses available decision T z := by
  unfold markedPacketRunSuccesses
  rw [← feedbackPolicyRun_delivered_card_eq_successes, ← feedbackPolicyRun_delivered_card_eq_successes]
  exact (chronologicalPacket_policy_invariance z available decision T).2

/-- The chronological emission law on a finite positive-mass time window
is the sorted image of the spatial law on the marked window. -/
theorem chronologicalMarkedWindowLaw_map (μ : Measure ℝ) [SFinite μ] (ρ : Measure β)
    [IsProbabilityMeasure ρ] (I : Set ℝ) (hpos : μ I ≠ 0) (hfin : μ I ≠ ∞) :
    (spatialPoissonCellLaw (μ.prod ρ) (I ×ˢ (univ : Set β))).map chronologicallyOrderedPackets =
      chronologicalMarkedPacketLaw (μ I).toNNReal (cond μ I) ρ := by
  let _ : IsProbabilityMeasure (cond μ I) := cond_isProbabilityMeasure_of_finite hpos hfin
  rw [← markedPacket_time_window_law μ ρ I, chronologicalMarkedPacketLaw_map]

/-- The fixed-seed finite marked success statistic is measurable on the
configuration space. Each count fiber uses a fixed finite label type. -/
theorem markedPacketRunSuccesses_measurable
    (available : ℕ → Set ℝ) (decision : ℕ → List ℕ → ℝ × β → Bool)
    (ha : ∀ t, MeasurableSet (available t)) (hd : ∀ t h, Measurable (decision t h)) (T : ℕ) :
    Measurable (markedPacketRunSuccesses available decision T) := by
  intro E hE
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  let policy (x : Fin n → ℝ × β) : ℕ → List ℕ → Finset (Fin n) :=
    markedPacketPolicy ⟨n, x⟩ available decision
  have hm : Measurable (packetSlotSuccessCount (feedbackRunWinner policy) T) := by
    apply feedbackRun_successCount_measurable
    intro t h S
    classical
    have hregion : MeasurableSet (markedPacketTestRegion available decision t h) :=
      ((ha t).prod MeasurableSet.univ).inter (hd t h (measurableSet_singleton true))
    have hmem (i : Fin n) : MeasurableSet {x | i ∈ policy x t h} := by
      have hi : Measurable (fun x : Fin n → ℝ × β => x i) := measurable_pi_apply i
      convert (hregion.preimage hi) using 1
      ext x
      simp [policy, markedPacketPolicy]
    have he : (fun x => policy x t h) ⁻¹' {S} = ⋂ i, {x | i ∈ policy x t h ↔ i ∈ S} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, Finset.ext_iff]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ S
    · simpa only [hi, iff_true] using hmem i
    · convert (hmem i).compl using 1
      ext x
      simp [hi]
  exact hm hE

/-- The fixed seed gives a measurable real-time decision on the window. -/
theorem spatialWindowDecision_measurable
    (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool)
    (hd : ∀ t h, Measurable (decision t h)) (u : Υ) (t : ℕ) (h : List ℕ) :
    Measurable (spatialWindowDecision decision u t h) :=
  (hd t h).comp (((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd).prodMk
    measurable_const)

omit [MeasurableSpace β] in
/-- Clipped eligibility places every query in the fixed time window before
the horizon, even for histories whose length exceeds the horizon. -/
theorem spatialWindow_test_subset (T : ℕ) (decision : ℕ → List ℕ → ℝ × β → Bool)
    (t : ℕ) (h : List ℕ) :
    markedPacketTestRegion (spatialWindowAvailable T) decision t h ⊆
      Ico (0 : ℝ) (T : ℝ) ×ˢ (univ : Set β) := by
  have ht : ((min t T : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast min_le_right t T
  rintro p ⟨⟨⟨hp₀, hpT⟩, _⟩, _⟩
  exact ⟨⟨hp₀, hpT.trans_le ht⟩, mem_univ _⟩

/-- For positive homogeneous Poisson rate, the unused interval beyond T
has positive intensity, and the padded ambient window has finite intensity. -/
theorem spatialWindow_margin_mass (rate : ℝ≥0) (hr : 0 < rate) (ρ : Measure β)
    [IsProbabilityMeasure ρ] (T : ℕ) (margin : ℝ) (hm : 0 < margin) :
    let μ := ((rate : ℝ≥0∞) • (volume : Measure ℝ)).prod ρ
    let D := Ico (0 : ℝ) (T : ℝ) ×ˢ (univ : Set β)
    let C := Ico (0 : ℝ) ((T : ℝ) + margin) ×ˢ (univ : Set β)
    D ⊆ C ∧ μ (C \ D) = (rate : ℝ≥0∞) * ENNReal.ofReal margin ∧
      0 < μ (C \ D) ∧ μ C ≠ ∞ := by
  dsimp only
  have he : (Ico (0 : ℝ) ((T : ℝ) + margin) ×ˢ (univ : Set β)) \
      (Ico (0 : ℝ) (T : ℝ) ×ˢ (univ : Set β)) =
      Ico (T : ℝ) ((T : ℝ) + margin) ×ˢ (univ : Set β) := by
    ext p
    have hT : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    simp only [mem_sdiff, mem_prod, mem_Ico, mem_univ, and_true, not_and, not_lt]
    exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨hc ha, hb⟩, fun ⟨ha, hb⟩ => ⟨⟨hT.trans ha, hb⟩, fun _ => ha⟩⟩
  refine ⟨fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩, ?_⟩
  simp only [he, Measure.prod_prod, measure_univ, mul_one, smul_apply, smul_eq_mul,
    Real.volume_Ico, add_sub_cancel_left, sub_zero]
  exact ⟨trivial, by positivity, ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩

/-- The deterministic CRA success count has the same expectation as the
unsorted finite spatial run when the chronological window has the standard
Poisson count and sorted-i.i.d. timestamp law. The arrival law is stated
explicitly, while truncation and the transfer to the spatial law are exact. -/
theorem seededPacketPolicy_chronologicalWindow_integral
    (P : Measure Ξ) (μ : Measure ℝ) [SFinite μ] (ρ : Measure β) [IsProbabilityMeasure ρ]
    (field : IndexedPacketField Ξ ℕ β) (decision : ℕ → List ℕ → (ℝ≥0 × β) × Υ → Bool)
    (hd : ∀ t h, Measurable (decision t h)) (N : Ξ → ℕ) (u : Υ) (T : ℕ)
    (B : ℝ) (hB : (T : ℝ) ≤ B)
    (hpos : μ (Ico 0 B) ≠ 0) (hfin : μ (Ico 0 B) ≠ ∞)
    (hprefix : ∀ᵐ x ∂P, ∀ k, k < N x ↔ (field.arrival k x : ℝ) < B)
    (hlaw : HasLaw (indexedPacketWindow field N)
      (chronologicalMarkedPacketLaw (μ (Ico 0 B)).toNNReal (cond μ (Ico 0 B)) ρ) P) :
    (∫ x, (packetSlotSuccessCount (feedbackRunWinner (seededPacketPolicy field decision)) T (u, x) : ℝ) ∂P) =
      ∫ z, (markedPacketRunSuccesses (spatialWindowAvailable T) (spatialWindowDecision decision u) T z : ℝ)
        ∂(spatialPoissonCellLaw (μ.prod ρ) (Ico 0 B ×ˢ (univ : Set β))) := by
  let g := fun z => (markedPacketRunSuccesses (spatialWindowAvailable T)
    (spatialWindowDecision decision u) T z : ℝ)
  let window := spatialPoissonCellLaw (μ.prod ρ) (Ico 0 B ×ˢ (univ : Set β))
  have hg : Measurable g := (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
    (markedPacketRunSuccesses_measurable (spatialWindowAvailable T) (spatialWindowDecision decision u)
      (fun _ => measurableSet_Ico) (spatialWindowDecision_measurable decision hd u) T)
  calc
    _ = ∫ x, g (indexedPacketWindow field N x) ∂P := by
      apply integral_congr_ae
      filter_upwards [hprefix] with x hx
      exact congrArg (fun n : ℕ => (n : ℝ))
        (seededPacketPolicy_window_run field decision N u x T B hB hx).2.symm
    _ = ∫ z, g z ∂(window.map chronologicallyOrderedPackets) := by
      rw [chronologicalMarkedWindowLaw_map μ ρ (Ico 0 B) hpos hfin, ← hlaw.map_eq,
        integral_map hlaw.aemeasurable hg.aestronglyMeasurable]
    _ = ∫ z, g z ∂window := by
      rw [integral_map chronologicallyOrderedPackets_measurable.aemeasurable hg.aestronglyMeasurable]
      apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      exact congrArg (fun n : ℕ => (n : ℝ))
        (markedPacketRunSuccesses_chronological z (spatialWindowAvailable T) (spatialWindowDecision decision u) T)

open Lean Elab Command in
run_cmd do
  for n in [``feedbackPolicyRun_embed_prefix, ``feedbackPolicyRun_delivered_card_eq_successes,
      ``seededPacketPolicy_window_run, ``seededPacketPolicy_window_enlargement,
      ``markedPacketRunSuccesses_chronological, ``chronologicalMarkedWindowLaw_map,
      ``markedPacketRunSuccesses_measurable, ``spatialWindowDecision_measurable,
      ``spatialWindow_test_subset, ``spatialWindow_margin_mass,
      ``seededPacketPolicy_chronologicalWindow_integral] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
