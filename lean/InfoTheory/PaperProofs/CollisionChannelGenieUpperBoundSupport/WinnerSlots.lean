import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PacketStability

/-! The identification of successful slots with delivered packets. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

private theorem option_eq_some_get {κ : Type*} {o : Option κ} (h : o.isSome) :
    o = some (o.get h) := by
  cases o <;> simp_all

/-- If each successful slot delivers its winner and no packet wins twice,
the delivery count equals the success count. Slots are indexed from zero. -/
theorem PacketHistory.deliveries_card_eq_success_slots {κ : Type*}
    (H : PacketHistory κ) (winner : ℕ → Option κ)
    (honce : ∀ {s u p}, winner s = some p → winner u = some p → s = u)
    (hrecord : ∀ t p, p ∈ H.deliveries t ↔ ∃ s < t, winner s = some p)
    (t : ℕ) :
    (H.deliveries t).card = ((Finset.range t).filter fun s => (winner s).isSome).card := by
  symm
  refine Finset.card_bij (fun s hs => (winner s).get (Finset.mem_filter.mp hs).2) ?_ ?_ ?_
  · intro s hs
    exact (hrecord t _).mpr
      ⟨s, Finset.mem_range.mp (Finset.mem_filter.mp hs).1,
        option_eq_some_get (Finset.mem_filter.mp hs).2⟩
  · intro s hs u hu he
    exact honce (option_eq_some_get (Finset.mem_filter.mp hs).2)
      ((option_eq_some_get (Finset.mem_filter.mp hu).2).trans (congrArg some he.symm))
  · intro p hp
    obtain ⟨s, hs, hwinner⟩ := (hrecord t p).mp hp
    have hsome : (winner s).isSome := by simp [hwinner]
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hsome⟩, ?_⟩
    exact Option.some.inj ((option_eq_some_get _).symm.trans hwinner)

open Lean Elab Command in
run_cmd do
  let n := ``PacketHistory.deliveries_card_eq_success_slots
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
