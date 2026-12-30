import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryMomentWiring

/-! A common-noise coupling of the actual slotted ALOHA queue updates. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def service2 (k : ℕ) (b : Bool × Bool × Bool) : ℕ :=
  if b.1 = false ∧ b.2.1 = true ∧ (b.2.2 = false ∨ k = 0) then 1 else 0

private def service3 (k : ℕ) (b : Bool × Bool × Bool) : ℕ :=
  if b.1 = false ∧ b.2.2 = true ∧ (b.2.1 = false ∨ k = 0) then 1 else 0

private theorem service2_anti (b : Bool × Bool × Bool) : Antitone (fun k => service2 k b) := by
  intro i j hij
  dsimp only [service2]
  split_ifs with hj hi hi <;> try omega
  exact (hi ⟨hj.1, hj.2.1, hj.2.2.imp id (fun h : j = 0 => by omega)⟩).elim

private theorem service3_anti (b : Bool × Bool × Bool) : Antitone (fun k => service3 k b) := by
  intro i j hij
  dsimp only [service3]
  split_ifs with hj hi hi <;> try omega
  exact (hi ⟨hj.1, hj.2.1, hj.2.2.imp id (fun h : j = 0 => by omega)⟩).elim

private theorem next_formula (q : ℕ × ℕ) (b : Bool × Bool × Bool) (a : ℕ × ℕ) :
    alohaNextQueues ((q,b),a) = (q.1 - service2 q.2 b + a.1, q.2 - service3 q.1 b + a.2) := by
  rcases b with ⟨b1,b2,b3⟩
  cases b1 <;> cases b2 <;> cases b3 <;> by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
    simp [alohaNextQueues, alohaDepartureFromBits, service2, service3, h2, h3]

/-- Increasing either incumbent queue can only increase the new queues
under the same realized access bits and arrivals. -/
theorem aloha_ordered_next (q q' : ℕ × ℕ) (b : Bool × Bool × Bool) (a : ℕ × ℕ)
    (hq : q ≤ q') : alohaNextQueues ((q,b),a) ≤ alohaNextQueues ((q',b),a) := by
  rw [next_formula, next_formula]
  have h2 := service2_anti b hq.2
  have h3 := service3_anti b hq.1
  exact ⟨by dsimp at h2 ⊢; have := hq.1; omega,
    by dsimp at h3 ⊢; have := hq.2; omega⟩

/-- Joint one-slot transition with independent access/arrival noise
shared by both of the two queue systems. -/
def alohaCoupledSlot (P : Params3) (A2 A3 : PMF ℕ)
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : PMF ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (alohaAccessBitsLaw P).bind fun b => A2.bind fun a2 => A3.bind fun a3 =>
    PMF.pure (alohaNextQueues ((z.1,b),(a2,a3)), alohaNextQueues ((z.2,b),(a2,a3)))

theorem aloha_coupled_slot_fst (P : Params3) (A2 A3 : PMF ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    (alohaCoupledSlot P A2 A3 z).map Prod.fst = alohaAccessBitSlotLaw P A2 A3 z.1 := by
  simp only [alohaCoupledSlot, PMF.map_bind, PMF.pure_map]
  rfl

theorem aloha_coupled_slot_snd (P : Params3) (A2 A3 : PMF ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    (alohaCoupledSlot P A2 A3 z).map Prod.snd = alohaAccessBitSlotLaw P A2 A3 z.2 := by
  simp only [alohaCoupledSlot, PMF.map_bind, PMF.pure_map]
  rfl

theorem aloha_coupled_slot_ordered (P : Params3) (A2 A3 : PMF ℕ)
    (z : (ℕ × ℕ) × (ℕ × ℕ)) (hz : z.1 ≤ z.2)
    {u : (ℕ × ℕ) × (ℕ × ℕ)} (hu : u ∈ (alohaCoupledSlot P A2 A3 z).support) :
    u.1 ≤ u.2 := by
  unfold alohaCoupledSlot at hu
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hu
  obtain ⟨b, _, a2, _, a3, _, rfl⟩ := hu
  exact aloha_ordered_next z.1 z.2 b (a2,a3) hz

/-- A coupling supported on coordinatewise ordered queue pairs. -/
def alohaOrderedCoupling (p q : PMF (ℕ × ℕ)) : Prop :=
  ∃ C : PMF ((ℕ × ℕ) × (ℕ × ℕ)),
    C.map Prod.fst = p ∧ C.map Prod.snd = q ∧ ∀ z ∈ C.support, z.1 ≤ z.2

theorem aloha_empty_le_pmf (q : PMF (ℕ × ℕ)) :
    alohaOrderedCoupling (PMF.pure (0,0)) q := by
  let f := fun y : ℕ × ℕ => (((0,0) : ℕ × ℕ),y)
  refine ⟨q.map f, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    change q.map (fun _ => ((0,0) : ℕ × ℕ)) = _
    exact PMF.bind_const q _
  · rw [PMF.map_comp]
    change q.map id = _
    exact PMF.map_id q
  · intro z hz
    obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff f q z).mp hz
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem aloha_ordered_coupling_bind (P : Params3) (A2 A3 : PMF ℕ)
    {p q : PMF (ℕ × ℕ)} (h : alohaOrderedCoupling p q) :
    alohaOrderedCoupling (p.bind (alohaAccessBitSlotLaw P A2 A3))
      (q.bind (alohaAccessBitSlotLaw P A2 A3)) := by
  obtain ⟨C,hp,hq,hC⟩ := h
  refine ⟨C.bind (alohaCoupledSlot P A2 A3), ?_, ?_, ?_⟩
  · rw [PMF.map_bind, ← hp, PMF.bind_map]
    congr 1
    funext z
    exact aloha_coupled_slot_fst P A2 A3 z
  · rw [PMF.map_bind, ← hq, PMF.bind_map]
    congr 1
    funext z
    exact aloha_coupled_slot_snd P A2 A3 z
  · intro z hz
    obtain ⟨u,hu,hd⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact aloha_coupled_slot_ordered P A2 A3 u (hC u hu) hd

/-- The distribution after n actual slots from a given queue law. -/
def alohaQueueIterate (P : Params3) (A2 A3 : PMF ℕ) (p : PMF (ℕ × ℕ)) : ℕ → PMF (ℕ × ℕ)
  | 0 => p
  | n+1 => (alohaQueueIterate P A2 A3 p n).bind (alohaAccessBitSlotLaw P A2 A3)

theorem aloha_empty_iterate_increasing (P : Params3) (A2 A3 : PMF ℕ) (n : ℕ) :
    alohaOrderedCoupling (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n)
      (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) (n+1)) := by
  induction n with
  | zero => exact aloha_empty_le_pmf _
  | succ n hn => exact aloha_ordered_coupling_bind P A2 A3 hn

/-- Lower-set probabilities decrease along an ordered coupling. -/
theorem aloha_ordered_coupling_lower (p q : PMF (ℕ × ℕ)) (h : alohaOrderedCoupling p q)
    (B : Set (ℕ × ℕ)) (hB : IsLowerSet B) : q.toMeasure B ≤ p.toMeasure B := by
  obtain ⟨C,hp,hq,hC⟩ := h
  have horder : ∀ᵐ z ∂C.toMeasure, z.1 ≤ z.2 := by
    rw [ae_iff]
    exact (C.toMeasure_apply_eq_zero_iff .of_discrete).mpr
      (Set.disjoint_left.mpr (fun z hz hbad => hbad (hC z hz)))
  have hsub : (Prod.snd ⁻¹' B : Set ((ℕ × ℕ) × (ℕ × ℕ))) ≤ᵐ[C.toMeasure] Prod.fst ⁻¹' B := by
    exact horder.mono fun z hz h => hB hz h
  rw [← hq, ← hp, ← PMF.toMeasure_map _ _ measurable_snd,
    ← PMF.toMeasure_map _ _ measurable_fst,
    Measure.map_apply measurable_snd .of_discrete, Measure.map_apply measurable_fst .of_discrete]
  exact measure_mono_ae hsub

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ordered_next, ``alohaCoupledSlot, ``aloha_coupled_slot_fst,
      ``aloha_coupled_slot_snd, ``aloha_coupled_slot_ordered, ``alohaOrderedCoupling,
      ``aloha_empty_le_pmf, ``aloha_ordered_coupling_bind,
      ``alohaQueueIterate, ``aloha_empty_iterate_increasing, ``aloha_ordered_coupling_lower] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
