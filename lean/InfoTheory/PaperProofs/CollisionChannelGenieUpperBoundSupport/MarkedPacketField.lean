import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.FiniteHorizonPoissonPartition
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.OperationalEmbedding
import Lean.Util.CollectAxioms

/-! Finite marking and the feedback representation on local packet fields. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω τ β : Type*} [MeasurableSpace Ω] [MeasurableSpace τ] [MeasurableSpace β]

/-- Match the arrival time and private mark with the same packet index. -/
def pairPacketCoords (n : ℕ) (x : (Fin n → τ) × (Fin n → β)) :
    Fin n → τ × β := fun i => (x.1 i, x.2 i)

private theorem pairPacketCoords_measurable (n : ℕ) :
    Measurable (pairPacketCoords (τ := τ) (β := β) n) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

/-- Pairing two independent i.i.d. samples coordinatewise gives an i.i.d.
sample from the product of the two marginal laws. -/
theorem independent_packet_coordinates_map (ν : Measure τ) (ρ : Measure β)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (n : ℕ) :
    ((Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Fin n => ρ))).map
        (pairPacketCoords n) = Measure.pi (fun _ : Fin n => ν.prod ρ) :=
  ((measurePreserving_arrowProdEquivProdArrow τ β (Fin n) (fun _ => ν) (fun _ => ρ)).symm).map_eq

/-- The local marked configuration, with one index for each packet. Indexing
keeps distinct packets separate even when their locations coincide. -/
def finitePacketConfiguration (N : Ω → ℕ) (arrival : ℕ → Ω → τ) (mark : ℕ → Ω → β)
    (ω : Ω) : PoissonCellConfiguration (τ × β) :=
  ⟨N ω, fun i => (arrival i.val ω, mark i.val ω)⟩

private theorem markedPacket_sigma_mk (n : ℕ) :
    Measurable (Sigma.mk (β := fun k : ℕ => Fin k → τ × β) n) := by
  intro E hE
  exact (MeasurableSpace.measurableSet_iInf.mp hE) n

theorem finitePacketConfiguration_measurable (N : Ω → ℕ) (arrival : ℕ → Ω → τ)
    (mark : ℕ → Ω → β) (hN : Measurable N) (ha : ∀ i, Measurable (arrival i))
    (hb : ∀ i, Measurable (mark i)) : Measurable (finitePacketConfiguration N arrival mark) := by
  intro B hB
  let sample (n : ℕ) (ω : Ω) : Fin n → τ × β := fun i => (arrival i.val ω, mark i.val ω)
  have he : finitePacketConfiguration N arrival mark ⁻¹' B =
      ⋃ n, (N ⁻¹' {n}) ∩ (Sigma.mk n ∘ sample n) ⁻¹' B := by
    ext ω
    constructor
    · intro hω
      exact mem_iUnion.mpr ⟨N ω, rfl, hω⟩
    · intro hω
      obtain ⟨n, hn, hz⟩ := mem_iUnion.mp hω
      have he : N ω = n := hn
      subst n
      exact hz
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (hN (measurableSet_singleton n)).inter
      (((markedPacket_sigma_mk n).comp (measurable_pi_iff.mpr fun i =>
        (ha i.val).prodMk (hb i.val))) hB)

/-- Finite marking from conditional independent i.i.d. time and mark vectors
given the Poisson count. The time-vector assumption is for the enumeration
used by this construction. In a chronological representation the usual
exchangeable reindexing or a point-process marking theorem supplies that step. -/
theorem finitePacketConfiguration_map (P : Measure Ω) [IsFiniteMeasure P]
    (r : ℝ≥0) (ν : Measure τ) (ρ : Measure β) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (N : Ω → ℕ) (arrival : ℕ → Ω → τ) (mark : ℕ → Ω → β)
    (hN : Measurable N) (ha : ∀ i, Measurable (arrival i)) (hb : ∀ i, Measurable (mark i))
    (hcount : P.map N = poissonMeasure r)
    (hjoint : ∀ n : ℕ, P (N ⁻¹' {n}) ≠ 0 →
      (cond P (N ⁻¹' {n})).map
          (fun ω => ((fun i : Fin n => arrival i.val ω), (fun i : Fin n => mark i.val ω))) =
        (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Fin n => ρ))) :
    P.map (finitePacketConfiguration N arrival mark) = poissonConfigurationLaw r (ν.prod ρ) := by
  let E (n : ℕ) := N ⁻¹' {n}
  let sample (n : ℕ) (ω : Ω) : (Fin n → τ) × (Fin n → β) :=
    (fun i => arrival i.val ω, fun i => mark i.val ω)
  have hE (n : ℕ) : MeasurableSet (E n) := hN (measurableSet_singleton n)
  have hmass (n : ℕ) : P (E n) = poissonMeasure r {n} := by
    rw [← hcount, Measure.map_apply hN (measurableSet_singleton n)] <;> rfl
  have hsample (n : ℕ) : Measurable (sample n) :=
    (measurable_pi_iff.mpr fun (i : Fin n) => ha i.val).prodMk
      (measurable_pi_iff.mpr fun (i : Fin n) => hb i.val)
  have hcover : (⋃ n, E n) = univ := by
    apply eq_univ_of_forall
    intro ω
    exact mem_iUnion.mpr ⟨N ω, rfl⟩
  have hdisjoint : Pairwise (fun n k => Disjoint (E n) (E k)) := by
    intro n k hne
    apply Set.disjoint_left.mpr
    intro ω hn hk
    exact hne ((show N ω = n from hn).symm.trans (show N ω = k from hk))
  have hdecomp : Measure.sum (fun n => P.restrict (E n)) = P := by
    rw [← Measure.restrict_iUnion hdisjoint hE, hcover, Measure.restrict_univ]
  have hconfig := finitePacketConfiguration_measurable N arrival mark hN ha hb
  have hgo (n : ℕ) : (P.restrict (E n)).map (sample n) =
      (poissonMeasure r {n}) •
        (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Fin n => ρ)) := by
    by_cases hz : P (E n) = 0
    · rw [Measure.restrict_eq_zero.mpr hz, Measure.map_zero, ← hmass n, hz, zero_smul]
    · have hrest : (P (E n)) • cond P (E n) = P.restrict (E n) := by
        rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_smul]
      have hsample_cond : (cond P (E n)).map (sample n) =
          (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Fin n => ρ)) :=
        hjoint n hz
      rw [← hrest, Measure.map_smul _ (hsample n).aemeasurable, hsample_cond, hmass n]
  have hlocal (n : ℕ) :
      (P.restrict (E n)).map (finitePacketConfiguration N arrival mark) =
        (poissonMeasure r {n}) •
          (Measure.pi (fun _ : Fin n => ν.prod ρ)).map (Sigma.mk n) := by
    have heq : finitePacketConfiguration N arrival mark =ᵐ[P.restrict (E n)]
        Sigma.mk n ∘ pairPacketCoords n ∘ sample n := by
      filter_upwards [ae_restrict_mem (hE n)] with ω hω
      have he : N ω = n := hω
      exact congrArg (fun k : ℕ =>
        (⟨k, fun i => (arrival i.val ω, mark i.val ω)⟩ : PoissonCellConfiguration (τ × β))) he
    rw [Measure.map_congr heq, ← Measure.map_map (markedPacket_sigma_mk n)
      ((pairPacketCoords_measurable n).comp (hsample n)),
      ← Measure.map_map (pairPacketCoords_measurable n) (hsample n), hgo n,
      Measure.map_smul _ (pairPacketCoords_measurable n).aemeasurable,
      independent_packet_coordinates_map, Measure.map_smul _ (markedPacket_sigma_mk n).aemeasurable]
  calc
    _ = Measure.sum (fun n => (P.restrict (E n)).map
          (finitePacketConfiguration N arrival mark)) := by
      rw [← Measure.map_sum hconfig.aemeasurable, hdecomp]
    _ = poissonConfigurationLaw r (ν.prod ρ) := by
      simp only [poissonConfigurationLaw, hlocal]

/-- On a finite time window the marked intensity is the time intensity times
the mark probability law. This identifies the exact ambient spatial cell law. -/
theorem markedPacket_time_window_law (μ : Measure τ) (ρ : Measure β)
    [SFinite μ] [IsProbabilityMeasure ρ] (I : Set τ) :
    poissonConfigurationLaw (μ I).toNNReal ((cond μ I).prod ρ) =
      spatialPoissonCellLaw (μ.prod ρ) (I ×ˢ (univ : Set β)) := by
  have hmass : μ.prod ρ (I ×ˢ (univ : Set β)) = μ I := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  simp only [spatialPoissonCellLaw, ProbabilityTheory.cond, hmass, ← Measure.restrict_prod_eq_prod_univ,
    Measure.prod_smul_left]

/-- The local configuration law transfers to the independent positive
Boolean atoms of any finite family of measurable test regions. -/
theorem markedPacket_positive_atom_map {α : Type*} [MeasurableSpace α]
    (P : Measure Ω) (packet : Ω → PoissonCellConfiguration α) (hpacket : Measurable packet)
    (μ : Measure α) (C : Set α) {n : ℕ} (region : Fin n → Set α)
    (hC : MeasurableSet C) (hm : ∀ i, MeasurableSet (region i))
    (hpos : μ C ≠ 0) (hfin : μ C ≠ ∞)
    (hlaw : P.map packet = spatialPoissonCellLaw μ C) :
    ∃ (k : ℕ) (index : Fin (k + 1) ≃ {b : Fin n → Bool //
        μ (horizonBooleanAtom C region b) ≠ 0}),
      let cell := fun i => horizonBooleanAtom C region (index i).1
      P.map (poissonFinitePartitionSplit k cell ∘ packet) =
        Measure.pi (fun i => spatialPoissonCellLaw μ (cell i)) := by
  obtain ⟨k, index, hsplit⟩ := horizon_positive_atom_configurations μ C region hC hm hpos hfin
  let cell := fun i => horizonBooleanAtom C region (index i).1
  have hc (i : Fin (k + 1)) : MeasurableSet (cell i) :=
    horizonBooleanAtom_measurable hC hm (index i).1
  refine ⟨k, index, ?_⟩
  change P.map (poissonFinitePartitionSplit k cell ∘ packet) =
    Measure.pi (fun i => spatialPoissonCellLaw μ (cell i))
  rw [← Measure.map_map (poissonFinitePartitionSplit_measurable k cell hc) hpacket, hlaw]
  exact hsplit

/-- A fixed common seed gives decisions on a point's time, private mark, and
prior ternary history. Restrict the decision to packets available in this slot. -/
def markedPacketTestRegion (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) (t : ℕ) (h : List ℕ) : Set (τ × β) :=
  (available t ×ˢ univ) ∩ decision t h ⁻¹' {true}

theorem markedPacketTestRegion_measurable_finite (μ : Measure τ) (ρ : Measure β)
    [IsProbabilityMeasure ρ] (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) (t : ℕ) (h : List ℕ)
    (ha : MeasurableSet (available t)) (hfin : μ (available t) ≠ ∞)
    (hd : Measurable (decision t h)) :
    MeasurableSet (markedPacketTestRegion available decision t h) ∧
      μ.prod ρ (markedPacketTestRegion available decision t h) ≠ ∞ := by
  refine ⟨(ha.prod MeasurableSet.univ).inter (hd (measurableSet_singleton true)), ?_⟩
  apply measure_ne_top_of_subset inter_subset_left
  rwa [Measure.prod_prod, measure_univ, mul_one]

/-- For each fixed packet field the feedback-only policy transmits the
available packets selected by the private-mark decision. -/
def markedPacketPolicy (z : PoissonCellConfiguration (τ × β)) (available : ℕ → Set τ)
    (decision : ℕ → List ℕ → τ × β → Bool) (t : ℕ) (h : List ℕ) : Finset (Fin z.1) := by
  classical
  exact Finset.univ.filter fun i => z.2 i ∈ markedPacketTestRegion available decision t h

open scoped Classical in
/-- The same deterministic run can be written with a direct count of the
local marked packets that satisfy the decision, excluding earlier deliveries. -/
theorem markedPacketPolicy_feedbackSlot (z : PoissonCellConfiguration (τ × β))
    (available : ℕ → Set τ) (decision : ℕ → List ℕ → τ × β → Bool)
    (t : ℕ) (s : CollisionPolicyState (Fin z.1) ℕ) :
    feedbackPolicySlot (markedPacketPolicy z available decision) t s =
      (let sent := Finset.univ.filter fun i =>
        (z.2 i).1 ∈ available t ∧ decision t s.reports (z.2 i) = true ∧ i ∉ s.delivered
       (min sent.card 2, collisionPacketWinner sent)) := by
  classical
  let sent := Finset.univ.filter fun (i : Fin z.1) =>
    (z.2 i).1 ∈ available t ∧ decision t s.reports (z.2 i) = true ∧ i ∉ s.delivered
  have he : markedPacketPolicy z available decision t s.reports \ s.delivered = sent := by
    ext i
    simp [markedPacketPolicy, markedPacketTestRegion, sent, and_assoc]
  change feedbackPolicySlot (markedPacketPolicy z available decision) t s =
    (min sent.card 2, collisionPacketWinner sent)
  rw [feedbackPolicySlot, he]

open Lean Elab Command in
run_cmd do
  for n in [``independent_packet_coordinates_map, ``finitePacketConfiguration_measurable,
      ``finitePacketConfiguration_map, ``markedPacket_time_window_law, ``markedPacket_positive_atom_map,
      ``markedPacketTestRegion_measurable_finite, ``markedPacketPolicy_feedbackSlot] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
