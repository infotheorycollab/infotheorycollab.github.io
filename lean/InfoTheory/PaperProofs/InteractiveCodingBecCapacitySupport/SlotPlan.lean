import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.LocalTranscript
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RepeatStrategy

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- A feasible allocation of ideal alternating bits to physically delivered
slots. The allocation depends on the revealed mask and fixed schedule alone. -/
structure SlotPlan {N : ℕ} (T : ℕ) (schedule mask : Fin N → Bool) where
  slot : Fin T → Fin N
  strict : StrictMono slot
  owner : ∀ t, schedule (slot t) = decide (t.val % 2 = 1)
  delivers : ∀ t, mask (slot t) = false

private def SlotPlan.seen {T N : ℕ} {s e : Fin N → Bool} (p : SlotPlan T s e)
    (t : Fin N) (hist : Fin t.val → Option Bool) (j : Fin T) : Bool :=
  if h : (p.slot j).val < t.val then (hist ⟨(p.slot j).val,h⟩).getD false else false

/-- At an assigned slot, recompute one's own portion of the ideal transcript
from the local input and the known opponent bits in the earlier assigned slots. -/
noncomputable def SlotPlan.strategy {X Y : Type*} {T N : ℕ} {s e : Fin N → Bool}
    (plan : SlotPlan T s e) (p : AlternatingProtocol X Y T) : OrderedStrategy X Y T N where
  schedule := s
  alice t x hist := by
    classical
    exact if h : ∃ j, plan.slot j = t then
      p.alice h.choose x ((aliceReconstruction p).prefix x (plan.seen t hist)
        h.choose.val h.choose.isLt.le)
    else false
  bob t y hist := by
    classical
    exact if h : ∃ j, plan.slot j = t then
      p.bob h.choose y ((bobReconstruction p).prefix (plan.seen t hist) y
        h.choose.val h.choose.isLt.le)
    else false
  decodeAlice x hist := (aliceReconstruction p).transcript x (fun j => (hist (plan.slot j)).getD false)
  decodeBob y hist := (bobReconstruction p).transcript (fun j => (hist (plan.slot j)).getD false) y

private theorem SlotPlan.alice_slot {X Y : Type*} {T N : ℕ} {s e : Fin N → Bool}
    (plan : SlotPlan T s e) (p : AlternatingProtocol X Y T) (x : X)
    (j : Fin T) (hist : Fin (plan.slot j).val → Option Bool) :
    (plan.strategy p).alice (plan.slot j) x hist =
      p.alice j x ((aliceReconstruction p).prefix x (plan.seen (plan.slot j) hist) j.val j.isLt.le) := by
  classical
  have h : ∃ i, plan.slot i = plan.slot j := ⟨j,rfl⟩
  change (if h : ∃ i, plan.slot i = plan.slot j then _ else _) = _
  rw [dif_pos h]
  exact congrArg (fun i : Fin T => p.alice i x
    ((aliceReconstruction p).prefix x (plan.seen (plan.slot j) hist) i.val i.isLt.le))
    (plan.strict.injective h.choose_spec)

private theorem SlotPlan.bob_slot {X Y : Type*} {T N : ℕ} {s e : Fin N → Bool}
    (plan : SlotPlan T s e) (p : AlternatingProtocol X Y T) (y : Y)
    (j : Fin T) (hist : Fin (plan.slot j).val → Option Bool) :
    (plan.strategy p).bob (plan.slot j) y hist =
      p.bob j y ((bobReconstruction p).prefix (plan.seen (plan.slot j) hist) y j.val j.isLt.le) := by
  classical
  have h : ∃ i, plan.slot i = plan.slot j := ⟨j,rfl⟩
  change (if h : ∃ i, plan.slot i = plan.slot j then _ else _) = _
  rw [dif_pos h]
  exact congrArg (fun i : Fin T => p.bob i y
    ((bobReconstruction p).prefix (plan.seen (plan.slot j) hist) y i.val i.isLt.le))
    (plan.strict.injective h.choose_spec)

theorem SlotPlan.outputs {X Y : Type*} {T N : ℕ} {s e : Fin N → Bool}
    (plan : SlotPlan T s e) (p : AlternatingProtocol X Y T) (x : X) (y : Y) :
    (plan.strategy p).outputs x y e = (p.transcript x y, p.transcript x y) := by
  let st := plan.strategy p
  let obs := st.run x y e N le_rfl
  have sendCorrect (j : Fin T) : obs (plan.slot j) = some (p.transcript x y j) := by
    have step (n : ℕ) : ∀ j : Fin T, j.val = n →
        obs (plan.slot j) = some (p.transcript x y j) := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro j hj
        let t := plan.slot j
        let previous := st.run x y e t.val t.isLt.le
        have ha : obs t = some (st.send x y t previous) := by
          rw [show obs t = st.run x y e N le_rfl t from rfl, st.observation x y e le_rfl t]
          change (if e t then none else some (st.send x y t previous)) = _
          simp [show e t = false from plan.delivers j]
        have hseen (party : Bool) (i : Fin j.val)
            (hp : s (plan.slot (Fin.castLE j.isLt.le i)) ≠ party) :
            plan.seen t (heard s party t.isLt.le previous) (Fin.castLE j.isLt.le i) =
              p.transcript x y (Fin.castLE j.isLt.le i) := by
          let j' := Fin.castLE j.isLt.le i
          have ht : (plan.slot j').val < t.val := plan.strict i.isLt
          unfold SlotPlan.seen heard
          rw [dif_pos ht]
          change (if s (plan.slot j') = party then none else
            previous ⟨(plan.slot j').val, ht⟩).getD false = _
          rw [if_neg hp]
          change (st.run x y e t.val t.isLt.le ⟨(plan.slot j').val, ht⟩).getD false = _
          rw [← st.run_castLE x y e t.isLt.le le_rfl]
          change (obs (plan.slot j')).getD false = _
          rw [ih j'.val (hj ▸ i.isLt) j' rfl]
          rfl
        rw [ha]
        congr 1
        unfold OrderedStrategy.send
        have howner : st.schedule t = decide (j.val % 2 = 1) := plan.owner j
        rw [howner, p.transcript_step]
        by_cases hp : j.val % 2 = 0
        · have hnot : j.val % 2 ≠ 1 := by omega
          simp only [hnot, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [plan.alice_slot]
          apply congrArg (p.alice j x)
          refine (alice_reconstructs p x y _ j.isLt.le (fun i hi =>
            hseen false i (by simpa [plan.owner, hi]))).trans ?_
          exact funext fun i => (p.prefix_castLE x y j.isLt.le le_rfl i).symm
        · have ho : j.val % 2 = 1 := by omega
          simp only [ho, hp, decide_true, ↓reduceIte]
          rw [plan.bob_slot]
          apply congrArg (p.bob j y)
          refine (bob_reconstructs p x y _ j.isLt.le (fun i hi =>
            hseen true i (by simpa [plan.owner, hi]))).trans ?_
          exact funext fun i => (p.prefix_castLE x y j.isLt.le le_rfl i).symm
    exact step j.val j rfl
  change (st.decodeAlice x (heard s false le_rfl obs), st.decodeBob y (heard s true le_rfl obs)) = _
  apply Prod.ext
  · change (aliceReconstruction p).prefix x
      (fun j => (heard s false le_rfl obs (plan.slot j)).getD false) T le_rfl = _
    exact alice_reconstructs p x y _ le_rfl (fun i hi => by
      simp [heard, plan.owner, hi, sendCorrect])
  · change (bobReconstruction p).prefix
      (fun j => (heard s true le_rfl obs (plan.slot j)).getD false) y T le_rfl = _
    exact bob_reconstructs p x y _ le_rfl (fun i hi => by
      simp [heard, plan.owner, hi, sendCorrect])

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
