import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.MarkedPacketField
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Lean.Util.CollectAxioms

/-! Stable chronological enumeration of finite marked packet fields. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

section PacketRelabeling

variable {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']

private theorem collisionPacketWinner_relabel (e : κ ≃ κ') (sent : Finset κ) :
    collisionPacketWinner (sent.map e.toEmbedding) = (collisionPacketWinner sent).map e := by
  cases h : collisionPacketWinner sent with
  | some p =>
    apply (collisionPacketWinner_eq_some _ (e p)).mpr
    rw [(collisionPacketWinner_eq_some sent p).mp h, Finset.map_singleton, Equiv.toEmbedding_apply]
  | none =>
    cases h' : collisionPacketWinner (sent.map e.toEmbedding) with
    | none => rfl
    | some q =>
      have hq := (collisionPacketWinner_eq_some (sent.map e.toEmbedding) q).mp h'
      have he : sent = {e.symm q} :=
        Finset.map_injective e.toEmbedding (by simpa only [Finset.map_singleton, Equiv.toEmbedding_apply,
          Equiv.apply_symm_apply] using hq)
      have hcontr := (collisionPacketWinner_eq_some sent (e.symm q)).mpr he
      rw [h] at hcontr
      cases hcontr

/-- Relabel the packet identifiers in a state while retaining its public reports. -/
def CollisionPolicyState.relabelPackets {Γ : Type*} (e : κ ≃ κ')
    (s : CollisionPolicyState κ Γ) : CollisionPolicyState κ' Γ :=
  ⟨s.reports, s.delivered.map e.toEmbedding⟩

private theorem CollisionPolicyState.relabelPackets_advance {Γ : Type*} (e : κ ≃ κ')
    (s : CollisionPolicyState κ Γ) (result : Γ × Option κ) :
    (s.relabelPackets e).advance (result.1, result.2.map e) =
      (s.advance result).relabelPackets e := by
  obtain ⟨r, winner⟩ := result
  cases winner <;> simp [CollisionPolicyState.advance, CollisionPolicyState.relabelPackets]

private theorem feedbackPolicySlot_relabel (e : κ ≃ κ')
    (policy : ℕ → List ℕ → Finset κ) (t : ℕ) (s : CollisionPolicyState κ ℕ) :
    feedbackPolicySlot (fun u h => (policy u h).map e.toEmbedding) t (s.relabelPackets e) =
      ((feedbackPolicySlot policy t s).1, (feedbackPolicySlot policy t s).2.map e) := by
  simp only [feedbackPolicySlot, CollisionPolicyState.relabelPackets, ← Finset.map_sdiff,
    Finset.card_map, collisionPacketWinner_relabel]

/-- Packet relabeling leaves the whole ternary history intact and transports
the delivered-packet set by the same bijection. -/
theorem feedbackPolicyRun_relabel (e : κ ≃ κ') (policy : ℕ → List ℕ → Finset κ) (T : ℕ) :
    collisionPolicyRun (feedbackPolicySlot (fun t h => (policy t h).map e.toEmbedding)) T =
      (collisionPolicyRun (feedbackPolicySlot policy) T).relabelPackets e := by
  induction T with
  | zero => simp [collisionPolicyRun, CollisionPolicyState.relabelPackets]
  | succ t ih =>
    simp only [collisionPolicyRun, ih, feedbackPolicySlot_relabel]
    exact CollisionPolicyState.relabelPackets_advance _ _ _

end PacketRelabeling

variable {β X Y : Type*} [MeasurableSpace β] [MeasurableSpace X] [MeasurableSpace Y]

/-- Evaluate a countable family of measurable maps using the unique tag of
the measurable fiber containing the input. -/
private theorem measurablePermCases {n : ℕ} (choose : X → Equiv.Perm (Fin n))
    (hchoose : ∀ e, MeasurableSet (choose ⁻¹' {e})) (f : Equiv.Perm (Fin n) → X → Y)
    (hf : ∀ e, Measurable (f e)) : Measurable (fun x => f (choose x) x) := by
  intro B hB
  have he : (fun x => f (choose x) x) ⁻¹' B =
      ⋃ e, (choose ⁻¹' {e}) ∩ f e ⁻¹' B := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨choose x, rfl, hx⟩
    · intro hx
      obtain ⟨e, he, hx⟩ := mem_iUnion.mp hx
      have hc : choose x = e := he
      change f (choose x) x ∈ B
      rw [hc]
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun e => (hchoose e).inter (hf e hB)

private theorem iidPacketMarks_reindex_map {n : ℕ} (ρ : Measure β) [IsProbabilityMeasure ρ]
    (e : Equiv.Perm (Fin n)) :
    (Measure.pi (fun _ : Fin n => ρ)).map (fun (v : Fin n → β) i => v (e i)) =
      Measure.pi (fun _ : Fin n => ρ) := by
  have he : (fun (v : Fin n → β) i => v (e i)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => β) e.symm := by
    funext v i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [he]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n => ρ) e.symm).map_eq

/-- Reindex the private marks by a permutation chosen from the first
coordinate, leaving that coordinate fixed. -/
def reindexPrivatePacketMarks {n : ℕ} (choose : X → Equiv.Perm (Fin n))
    (z : X × (Fin n → β)) : X × (Fin n → β) :=
  (z.1, fun i => z.2 (choose z.1 i))

private theorem reindexPrivatePacketMarks_measurable {n : ℕ}
    (choose : X → Equiv.Perm (Fin n)) (hchoose : ∀ e, MeasurableSet (choose ⁻¹' {e})) :
    Measurable (reindexPrivatePacketMarks (β := β) choose) :=
  measurablePermCases (choose ∘ Prod.fst) (fun e => (hchoose e).preimage measurable_fst)
    (fun e (z : X × (Fin n → β)) => (z.1, fun i => z.2 (e i)))
    (fun e => measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (e i)).comp measurable_snd))

/-- An arrival-dependent permutation of an independent i.i.d. mark vector
preserves its law and its independence from the arrival data. -/
theorem reindexPrivatePacketMarks_map {n : ℕ} (μ : Measure X) (ρ : Measure β)
    [IsProbabilityMeasure ρ] (choose : X → Equiv.Perm (Fin n))
    (hchoose : ∀ e, MeasurableSet (choose ⁻¹' {e})) :
    (μ.prod (Measure.pi (fun _ : Fin n => ρ))).map (reindexPrivatePacketMarks choose) =
      μ.prod (Measure.pi (fun _ : Fin n => ρ)) := by
  ext B hB
  have hf := reindexPrivatePacketMarks_measurable (β := β) choose hchoose
  rw [Measure.map_apply hf hB, Measure.prod_apply (hf hB), Measure.prod_apply hB]
  apply lintegral_congr
  intro x
  let vmap := fun (v : Fin n → β) (i : Fin n) => v (choose x i)
  have hvmap : Measurable vmap :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (choose x i)
  change (Measure.pi (fun _ : Fin n => ρ)) (vmap ⁻¹' (Prod.mk x ⁻¹' B)) =
    (Measure.pi (fun _ : Fin n => ρ)) (Prod.mk x ⁻¹' B)
  rw [← Measure.map_apply hvmap (measurable_prodMk_left hB)]
  exact congrArg (fun P : Measure (Fin n → β) => P (Prod.mk x ⁻¹' B))
    (iidPacketMarks_reindex_map ρ (choose x))

/-- Each fiber of the stable time-sorting permutation is Borel. A fixed
permutation is selected precisely by order comparisons and the index tie rule. -/
theorem packetTimeSort_fiber_measurable {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet ((Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) ⁻¹' {p}) := by
  have he : ((Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) ⁻¹' {p}) =
      ⋂ i : Fin n, ⋂ j : Fin n, {x : Fin n → ℝ | i ≤ j →
        x (p i) ≤ x (p j) ∧ (x (p i) = x (p j) → p i ≤ p j)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    rw [show Tuple.sort x = p ↔ p = Tuple.sort x from eq_comm, Tuple.eq_sort_iff]
    exact ⟨fun h i j hij => ⟨h.1 hij, h.2 hij⟩,
      fun h => ⟨fun i j hij => (h i j hij).1, fun i j hij => (h i j hij).2⟩⟩
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hle : MeasurableSet {x : Fin n → ℝ | x (p i) ≤ x (p j)} :=
    measurableSet_le (measurable_pi_apply (p i)) (measurable_pi_apply (p j))
  have heq : MeasurableSet {x : Fin n → ℝ | x (p i) = x (p j)} :=
    measurableSet_eq_fun (measurable_pi_apply (p i)) (measurable_pi_apply (p j))
  by_cases hij : i ≤ j
  · by_cases hp : p i ≤ p j
    · convert hle using 1 <;> ext x <;> simp [hij, hp]
    · convert hle.inter heq.compl using 1 <;> ext x <;> simp [hij, hp]
  · simp [hij]

/-- Chronological time vector with the original index as the tie breaker. -/
def chronologicalPacketTimes {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort x

private theorem chronologicalPacketTimes_measurable (n : ℕ) :
    Measurable (chronologicalPacketTimes (n := n)) :=
  measurablePermCases Tuple.sort packetTimeSort_fiber_measurable
    (fun e x i => x (e i)) (fun e => measurable_pi_iff.mpr fun i => measurable_pi_apply (e i))

/-- Chronological packet vector. Each private mark stays with its own packet. -/
def chronologicalMarkedPacketVector {n : ℕ} (z : Fin n → ℝ × β) : Fin n → ℝ × β :=
  z ∘ Tuple.sort (fun i => (z i).1)

private theorem chronologicalMarkedPacketVector_measurable (n : ℕ) :
    Measurable (chronologicalMarkedPacketVector (β := β) (n := n)) := by
  let time := fun (z : Fin n → ℝ × β) (i : Fin n) => (z i).1
  have ht : Measurable time :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  exact measurablePermCases (Tuple.sort ∘ time)
    (fun e => (packetTimeSort_fiber_measurable e).preimage ht)
    (fun e z i => z (e i)) (fun e => measurable_pi_iff.mpr fun i => measurable_pi_apply (e i))

private theorem chronological_pair_measurable (n : ℕ) :
    Measurable (pairPacketCoords (τ := ℝ) (β := β) n) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ β (Fin n)).symm.measurable

/-- Sorting a fixed-size sample from the product law gives sorted i.i.d.
arrival times paired with an independent i.i.d. private-mark vector. -/
theorem chronologicalMarkedPacketVector_map (ν : Measure ℝ) (ρ : Measure β)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (n : ℕ) :
    (Measure.pi (fun _ : Fin n => ν.prod ρ)).map (chronologicalMarkedPacketVector (n := n)) =
      (((Measure.pi (fun _ : Fin n => ν)).map chronologicalPacketTimes).prod
        (Measure.pi (fun _ : Fin n => ρ))).map (pairPacketCoords n) := by
  let A := Measure.pi (fun _ : Fin n => ν)
  let M := Measure.pi (fun _ : Fin n => ρ)
  let ψ := Prod.map (chronologicalPacketTimes (n := n)) (id : (Fin n → β) → (Fin n → β))
  let χ := reindexPrivatePacketMarks (β := β) (n := n) (Tuple.sort (α := ℝ))
  have hψ : Measurable ψ := (chronologicalPacketTimes_measurable n).prodMap measurable_id
  have hχ : Measurable χ := reindexPrivatePacketMarks_measurable Tuple.sort packetTimeSort_fiber_measurable
  have hp : (A.prod M).map (pairPacketCoords n) = Measure.pi (fun _ : Fin n => ν.prod ρ) :=
    independent_packet_coordinates_map ν ρ n
  have hχlaw : (A.prod M).map χ = A.prod M :=
    reindexPrivatePacketMarks_map A ρ Tuple.sort packetTimeSort_fiber_measurable
  have hψlaw : (A.prod M).map ψ = (A.map chronologicalPacketTimes).prod M := by
    change (A.prod M).map (Prod.map chronologicalPacketTimes id) = _
    rw [← Measure.map_prod_map _ _ (chronologicalPacketTimes_measurable n) measurable_id,
      Measure.map_id]
  rw [← hp, Measure.map_map (chronologicalMarkedPacketVector_measurable n) (chronological_pair_measurable n)]
  change (A.prod M).map (pairPacketCoords n ∘ ψ ∘ χ) = _
  rw [← Measure.map_map (chronological_pair_measurable n) (hψ.comp hχ),
    ← Measure.map_map hψ hχ, hχlaw, hψlaw]

/-- Enumerate a local packet configuration in stable chronological order. -/
def chronologicallyOrderedPackets (z : PoissonCellConfiguration (ℝ × β)) :
    PoissonCellConfiguration (ℝ × β) :=
  ⟨z.1, chronologicalMarkedPacketVector z.2⟩

private theorem chronological_configuration_mk_measurable (n : ℕ) :
    Measurable (Sigma.mk (β := fun k : ℕ => Fin k → ℝ × β) n) := by
  intro S hS
  exact (MeasurableSpace.measurableSet_iInf.mp hS) n

theorem chronologicallyOrderedPackets_measurable :
    Measurable (chronologicallyOrderedPackets (β := β)) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact ((chronological_configuration_mk_measurable n).comp
    (chronologicalMarkedPacketVector_measurable n)) hS

/-- A Poisson number of chronological arrival times, with the prescribed
sorted-i.i.d. time law given the count and independent private marks. -/
def chronologicalMarkedPacketLaw (r : ℝ≥0) (ν : Measure ℝ) (ρ : Measure β) :
    Measure (PoissonCellConfiguration (ℝ × β)) :=
  Measure.sum fun n => (poissonMeasure r {n}) •
    ((((Measure.pi (fun _ : Fin n => ν)).map chronologicalPacketTimes).prod
      (Measure.pi (fun _ : Fin n => ρ))).map (Sigma.mk n ∘ pairPacketCoords n))

/-- The finite chronological marked law is the pushforward of the ambient
ordered Poisson configuration law that uses exchangeable coordinates. -/
theorem chronologicalMarkedPacketLaw_map (r : ℝ≥0) (ν : Measure ℝ) (ρ : Measure β)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    (poissonConfigurationLaw r (ν.prod ρ)).map chronologicallyOrderedPackets =
      chronologicalMarkedPacketLaw r ν ρ := by
  rw [poissonConfigurationLaw, Measure.map_sum chronologicallyOrderedPackets_measurable.aemeasurable,
    chronologicalMarkedPacketLaw]
  congr 1
  funext n
  have hcomp : chronologicallyOrderedPackets (β := β) ∘
      Sigma.mk (β := fun k : ℕ => Fin k → ℝ × β) n =
      Sigma.mk (β := fun k : ℕ => Fin k → ℝ × β) n ∘ chronologicalMarkedPacketVector := rfl
  rw [Measure.map_smul _ chronologicallyOrderedPackets_measurable.aemeasurable,
    Measure.map_map chronologicallyOrderedPackets_measurable (chronological_configuration_mk_measurable n),
    hcomp, ← Measure.map_map (chronological_configuration_mk_measurable n)
    (chronologicalMarkedPacketVector_measurable n), chronologicalMarkedPacketVector_map,
    Measure.map_map (chronological_configuration_mk_measurable n) (chronological_pair_measurable n)]

/-- Chronological enumeration preserves the feedback prefix and the number
of deliveries for any fixed-seed decision using each packet's time and mark. -/
theorem chronologicalPacket_policy_invariance (z : PoissonCellConfiguration (ℝ × β))
    (available : ℕ → Set ℝ) (decision : ℕ → List ℕ → ℝ × β → Bool) (T : ℕ) :
    let a := collisionPolicyRun (feedbackPolicySlot (markedPacketPolicy z available decision)) T
    let b := collisionPolicyRun
      (feedbackPolicySlot (markedPacketPolicy (chronologicallyOrderedPackets z) available decision)) T
    b.reports = a.reports ∧ b.delivered.card = a.delivered.card := by
  obtain ⟨n, positions⟩ := z
  let e := (Tuple.sort (fun i => (positions i).1)).symm
  let before : ℕ → List ℕ → Finset (Fin n) := markedPacketPolicy ⟨n, positions⟩ available decision
  let after : ℕ → List ℕ → Finset (Fin n) :=
    markedPacketPolicy ⟨n, chronologicalMarkedPacketVector positions⟩ available decision
  have hp : after = fun t h => (before t h).map e.toEmbedding := by
    funext t h
    ext i
    rw [Finset.mem_map_equiv]
    simp [before, after, markedPacketPolicy, chronologicalMarkedPacketVector, e]
  change (collisionPolicyRun (feedbackPolicySlot after) T).reports =
      (collisionPolicyRun (feedbackPolicySlot before) T).reports ∧
    (collisionPolicyRun (feedbackPolicySlot after) T).delivered.card =
      (collisionPolicyRun (feedbackPolicySlot before) T).delivered.card
  rw [hp, feedbackPolicyRun_relabel e before T]
  simp [CollisionPolicyState.relabelPackets]

open Lean Elab Command in
run_cmd do
  for n in [``feedbackPolicyRun_relabel, ``reindexPrivatePacketMarks_map,
      ``packetTimeSort_fiber_measurable, ``chronologicalMarkedPacketVector_map,
      ``chronologicallyOrderedPackets_measurable, ``chronologicalMarkedPacketLaw_map,
      ``chronologicalPacket_policy_invariance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
