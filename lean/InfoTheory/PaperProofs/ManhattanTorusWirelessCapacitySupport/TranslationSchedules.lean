import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TranslationCollapse

/-! Translation equivariance of deterministic slots in the one-hop
M-collision model. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

variable {V D : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- A node is silent or transmits once to its chosen compass neighbor. -/
abbrev CompassSlot (V D : Type*) := V → Option D

/-- Pull back the node actions by a translation. -/
def translateSlot (a : V) (A : CompassSlot V D) : CompassSlot V D :=
  fun u => A (u + a)

/-- Each transmitting physical neighbor is counted once, regardless of its
intended target. -/
noncomputable def heardTransmitters (step : D → V) (A : CompassSlot V D) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => (A u).isSome ∧ ∃ d, v = u + step d

private theorem mem_heardTransmitters (step : D → V) (A : CompassSlot V D) (v u : V) :
    u ∈ heardTransmitters step A v ↔ (A u).isSome ∧ ∃ d, v = u + step d := by
  classical
  unfold heardTransmitters
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩

private theorem heardTransmitters_map_translate (step : D → V) (a v : V)
    (A : CompassSlot V D) :
    (heardTransmitters step (translateSlot a A) v).map (Equiv.addRight a).toEmbedding =
      heardTransmitters step A (v + a) := by
  ext x
  rw [Finset.mem_map_equiv]
  let y := (Equiv.addRight a).symm x
  have hy : y + a = x := (Equiv.addRight a).apply_symm_apply x
  change y ∈ heardTransmitters step (translateSlot a A) v ↔ x ∈ heardTransmitters step A (v + a)
  rw [← hy]
  simp only [mem_heardTransmitters, translateSlot, add_right_comm y a, add_right_cancel_iff]

/-- Translating a slot preserves the number of transmissions heard by each
corresponding receiver. -/
theorem heardTransmitters_card_translate (step : D → V) (a v : V) (A : CompassSlot V D) :
    (heardTransmitters step (translateSlot a A) v).card =
      (heardTransmitters step A (v + a)).card := by
  simpa only [Finset.card_map] using
    congrArg Finset.card (heardTransmitters_map_translate step a v A)

/-- In the M-collision channel a link delivers one packet precisely if it is
intended, the target is listening, and at most M neighbors are transmitting. -/
def collisionLinkSucceeds (step : D → V) (M : ℕ) (A : CompassSlot V D) (l : V × V) : Prop :=
  (∃ d, A l.1 = some d ∧ l.2 = l.1 + step d) ∧
    A l.2 = none ∧ (heardTransmitters step A l.2).card ≤ M

/-- The binary service vector of a single slot. -/
noncomputable def collisionLinkService (step : D → V) (M : ℕ)
    (A : CompassSlot V D) (l : V × V) : ℝ := by
  classical
  exact if collisionLinkSucceeds step M A l then 1 else 0

theorem collisionLinkSucceeds_translate (step : D → V) (M : ℕ) (a : V)
    (A : CompassSlot V D) (l : V × V) :
    collisionLinkSucceeds step M (translateSlot a A) l ↔
      collisionLinkSucceeds step M A (translateLink a l) := by
  rcases l with ⟨u, v⟩
  unfold collisionLinkSucceeds
  rw [heardTransmitters_card_translate]
  simp only [translateSlot, translateLink, add_right_comm u a, add_right_cancel_iff]

theorem collisionLinkService_translate (step : D → V) (M : ℕ) (a : V)
    (A : CompassSlot V D) :
    collisionLinkService step M (translateSlot a A) =
      fun l => collisionLinkService step M A (translateLink a l) := by
  classical
  funext l
  simp only [collisionLinkService, collisionLinkSucceeds_translate]

/-- The set of attainable service vectors in a deterministic M-collision
slot. -/
noncomputable def collisionScheduleServices (step : D → V) (M : ℕ) : Set (V × V → ℝ) :=
  Set.range (collisionLinkService step M)

theorem collisionScheduleServices_translate (step : D → V) (M : ℕ) :
    ∀ a c, c ∈ collisionScheduleServices step M →
      (fun l => c (translateLink a l)) ∈ collisionScheduleServices step M := by
  rintro a _ ⟨A, rfl⟩
  exact ⟨translateSlot a A, collisionLinkService_translate step M a A⟩

/-- The successful part of a slot. Failed transmitters are silenced. -/
noncomputable def pruneCollisionSlot (step : D → V) (M : ℕ) (A : CompassSlot V D) :
    CompassSlot V D := by
  classical
  exact fun u => match A u with
    | none => none
    | some d =>
      if A (u + step d) = none ∧ (heardTransmitters step A (u + step d)).card ≤ M
      then some d else none

private theorem pruneCollisionSlot_eq_some (step : D → V) (M : ℕ)
    (A : CompassSlot V D) (u : V) (d : D) :
    pruneCollisionSlot step M A u = some d ↔
      A u = some d ∧ A (u + step d) = none ∧ (heardTransmitters step A (u + step d)).card ≤ M := by
  classical
  unfold pruneCollisionSlot
  cases h : A u with
  | none => simp
  | some j =>
    by_cases hj : j = d
    · subst j
      split <;> simp_all
    · split <;> simp_all

private theorem pruneCollisionSlot_eq_none_of_none (step : D → V) (M : ℕ)
    (A : CompassSlot V D) (u : V) (hu : A u = none) :
    pruneCollisionSlot step M A u = none := by simp [pruneCollisionSlot, hu]

private theorem heardTransmitters_prune_subset (step : D → V) (M : ℕ)
    (A : CompassSlot V D) (v : V) :
    heardTransmitters step (pruneCollisionSlot step M A) v ⊆ heardTransmitters step A v := by
  intro u hu
  obtain ⟨ht, hn⟩ := (mem_heardTransmitters step _ v u).mp hu
  have hactive : (A u).isSome := by
    cases h : A u with
    | none => simp [pruneCollisionSlot, h] at ht
    | some d => simp
  exact (mem_heardTransmitters step A v u).mpr ⟨hactive, hn⟩

/-- The paper's normal form for half-duplex slots. Every transmitter points
to a silent receiver that hears at most M transmitters. -/
def ActiveCollisionSlot (step : D → V) (M : ℕ) (A : CompassSlot V D) : Prop :=
  ∀ u d, A u = some d →
    A (u + step d) = none ∧ (heardTransmitters step A (u + step d)).card ≤ M

theorem pruneCollisionSlot_active (step : D → V) (M : ℕ) (A : CompassSlot V D) :
    ActiveCollisionSlot step M (pruneCollisionSlot step M A) := by
  intro u d h
  obtain ⟨_, hs, hm⟩ := (pruneCollisionSlot_eq_some step M A u d).mp h
  exact ⟨pruneCollisionSlot_eq_none_of_none step M A _ hs,
    (Finset.card_mono (heardTransmitters_prune_subset step M A _)).trans hm⟩

theorem pruneCollisionSlot_service (step : D → V) (M : ℕ) (A : CompassSlot V D) :
    collisionLinkService step M (pruneCollisionSlot step M A) = collisionLinkService step M A := by
  classical
  funext l
  obtain ⟨u, v⟩ := l
  have hsuccess : collisionLinkSucceeds step M (pruneCollisionSlot step M A) (u, v) ↔
      collisionLinkSucceeds step M A (u, v) := by
    unfold collisionLinkSucceeds
    constructor
    · rintro ⟨⟨d, hd, hv⟩, _, _⟩
      change v = u + step d at hv
      subst v
      obtain ⟨ht, hs, hm⟩ := (pruneCollisionSlot_eq_some step M A u d).mp hd
      exact ⟨⟨d, ht, rfl⟩, hs, hm⟩
    · rintro ⟨⟨d, hd, hv⟩, hs, hm⟩
      change v = u + step d at hv
      subst v
      have ht := (pruneCollisionSlot_eq_some step M A u d).mpr ⟨hd, hs, hm⟩
      have hb := pruneCollisionSlot_active step M A u d ht
      exact ⟨⟨d, ht, rfl⟩, hb⟩
  simp only [collisionLinkService, hsuccess]

/-- Normalizing slots to have only successful transmissions does not
change the set of service vectors. -/
theorem collisionScheduleServices_eq_active (step : D → V) (M : ℕ) :
    collisionScheduleServices step M =
      {c | ∃ A, ActiveCollisionSlot step M A ∧ collisionLinkService step M A = c} := by
  ext c
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨pruneCollisionSlot step M A, pruneCollisionSlot_active step M A,
      pruneCollisionSlot_service step M A⟩
  · rintro ⟨A, _, rfl⟩
    exact ⟨A, rfl⟩

/-- The concrete C_M Manhattan schedule family satisfies the symmetry
hypothesis of the compass-flow collapse. -/
theorem manhattan_collision_compass_flow_feasible_iff (m : ℕ) [NeZero m] (M : ℕ)
    (demand : ZMod m × ZMod m → ℝ) :
    let step := manhattanStep m
    let L := directionLinks step
    let S := collisionScheduleServices step M
    (∃ c ∈ convexHull ℝ S,
      Nonempty (TorusComputeRackCollectiveCapacity.MultiCommodityFlow L c (fun s t => demand (t-s)))) ↔
      ∃ r ∈ convexHull ℝ (compassService step '' S),
        ∃ c : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ,
          (∀ v d, c (v, v + step d) = r d) ∧
          Nonempty (TorusComputeRackCollectiveCapacity.MultiCommodityFlow L c (fun s t => demand (t-s))) :=
  manhattan_compass_flow_feasible_iff m (collisionScheduleServices (manhattanStep m) M)
    demand (collisionScheduleServices_translate (manhattanStep m) M)

open Lean Elab Command in
run_cmd do
  for n in [``heardTransmitters_card_translate, ``collisionLinkSucceeds_translate,
      ``collisionLinkService_translate, ``collisionScheduleServices_translate,
      ``pruneCollisionSlot_active, ``pruneCollisionSlot_service, ``collisionScheduleServices_eq_active,
      ``manhattan_collision_compass_flow_feasible_iff] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
