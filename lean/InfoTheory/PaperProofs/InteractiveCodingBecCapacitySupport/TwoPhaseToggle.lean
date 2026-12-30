import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Derand
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreePath

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Theorem 5 (`thm:two-phase`): Private-coin two-phase toggle achievability -/

/-- Strictly alternating schedule starting with Alice (`false` at even slots, `true` at odd). -/
def altSchedule (N : ℕ) : Fin N → Bool := fun t => decide (t.val % 2 = 1)

/-- Phase bit of slot `t`: parity of the speaker's own slot index `t / 2`. -/
def slotPhase (t : ℕ) : Bool := decide ((t / 2) % 2 = 1)

/-- Flip a single coordinate `φ` of a 2-bit vector `Bool → Bool`. -/
def toggleBit (v : Bool → Bool) (φ : Bool) : Bool → Bool :=
  fun ψ => if ψ = φ then !(v ψ) else v ψ

/-- Local state of one party in the two-phase toggle protocol. -/
structure ToggleLocal (T : ℕ) where
  nextRecv : ℕ
  bits : Fin T → Bool
  own : Bool → Bool
  stored : Bool → Bool

/-- Initial local state before slot 0. Alice (`party = false`) immediately computes `b_0`
and toggles coordinate `b_0 ⊕ K_0`. -/
def toggleInit (party : Bool) (T : ℕ) (K : Fin T → Bool)
    (eval : (i : Fin T) → (Fin i.val → Bool) → Bool) : ToggleLocal T :=
  if party = false then
    if h : 0 < T then
      let b0 := eval ⟨0, h⟩ Fin.elim0
      let φ0 := xor b0 (K ⟨0, h⟩)
      { nextRecv := 1
        bits := fun i => if i.val = 0 then b0 else false
        own := toggleBit (fun _ => false) φ0
        stored := fun _ => false }
    else
      { nextRecv := 1, bits := fun _ => false, own := fun _ => false, stored := fun _ => false }
  else
    { nextRecv := 0, bits := fun _ => false, own := fun _ => false, stored := fun _ => false }

/-- Local state transition on observing `obs : Option Bool` at slot `s`. -/
def toggleStep (party : Bool) (T : ℕ) (K : Fin T → Bool)
    (eval : (i : Fin T) → (Fin i.val → Bool) → Bool)
    (st : ToggleLocal T) (s : ℕ) (obs : Option Bool) : ToggleLocal T :=
  if decide (s % 2 = 1) = party then
    st
  else
    match obs with
    | none => st
    | some v =>
      let φ := slotPhase s
      if v ≠ st.stored φ then
        if h : st.nextRecv < T then
          let stored' := toggleBit st.stored φ
          let bOpp := xor φ (K ⟨st.nextRecv, h⟩)
          let bits1 : Fin T → Bool := fun i => if i.val = st.nextRecv then bOpp else st.bits i
          let nextOwn := st.nextRecv + 1
          if h2 : nextOwn < T then
            let bOwn := eval ⟨nextOwn, h2⟩ (fun j => bits1 ⟨j.val, lt_trans j.isLt h2⟩)
            let bits2 : Fin T → Bool := fun i => if i.val = nextOwn then bOwn else bits1 i
            let own' := toggleBit st.own (xor bOwn (K ⟨nextOwn, h2⟩))
            { nextRecv := st.nextRecv + 2, bits := bits2, own := own', stored := stored' }
          else
            { nextRecv := st.nextRecv + 2, bits := bits1, own := st.own, stored := stored' }
        else st
      else st

/-- Run the local state machine across the first `k` slots. -/
def toggleRun (party : Bool) (T : ℕ) (K : Fin T → Bool)
    (eval : (i : Fin T) → (Fin i.val → Bool) → Bool) :
    (k : ℕ) → (Fin k → Option Bool) → ToggleLocal T
  | 0, _ => toggleInit party T K eval
  | k + 1, hist =>
    let prev := toggleRun party T K eval k (fun i => hist i.castSucc)
    toggleStep party T K eval prev k (hist (Fin.last k))

/-- Fixed-mask two-phase toggle `OrderedStrategy` for `treeProtocol T`. -/
def twoPhaseStrategy (T N : ℕ) (K : Fin T → Bool) :
    OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N where
  schedule := altSchedule N
  alice t x hist :=
    (toggleRun false T K (fun i => (treeProtocol T).alice i x) t.val hist).own (slotPhase t.val)
  bob t y hist :=
    (toggleRun true T K (fun i => (treeProtocol T).bob i y) t.val hist).own (slotPhase t.val)
  decodeAlice x hist :=
    (toggleRun false T K (fun i => (treeProtocol T).alice i x) N hist).bits
  decodeBob y hist :=
    (toggleRun true T K (fun i => (treeProtocol T).bob i y) N hist).bits

/-- Purely combinatorial acceptance counter `toggleAcc m e k` depending only on the masked
transcript `m i = z i ⊕ K i` and erasure pattern `e`. -/
def toggleAcc {T N : ℕ} (m : Fin T → Bool) (e : Fin N → Bool) :
    (k : ℕ) → k ≤ N → ℕ
  | 0, _ => 0
  | k + 1, hk =>
    let a := toggleAcc m e k (Nat.le_of_succ_le hk)
    if h : a < T then
      if k % 2 = a % 2 ∧ e ⟨k, hk⟩ = false ∧ slotPhase k = m ⟨a, h⟩ then a + 1 else a
    else a

private theorem toggleAcc_le {T N : ℕ} (m : Fin T → Bool) (e : Fin N → Bool)
    (k : ℕ) (hk : k ≤ N) : toggleAcc m e k hk ≤ T := by
  induction k with
  | zero => exact Nat.zero_le T
  | succ k ih =>
    unfold toggleAcc
    dsimp only
    split_ifs with h1 h2
    · omega
    · exact ih (Nat.le_of_succ_le hk)
    · exact ih (Nat.le_of_succ_le hk)

/-- Exact synchronization invariant for the two-phase toggle protocol. -/
private theorem twoPhase_invariant {T N : ℕ} (K : Fin T → Bool)
    (x : TreeInput T 0) (y : TreeInput T 1) (e : Fin N → Bool) :
    let s := twoPhaseStrategy T N K
    let z := (treeProtocol T).transcript x y
    let m : Fin T → Bool := fun i => xor (z i) (K i)
    ∀ (k : ℕ) (hk : k ≤ N),
      let a := toggleAcc m e k hk
      let obs := s.run x y e k hk
      let stA := toggleRun false T K (fun i => (treeProtocol T).alice i x) k
        (heard s.schedule false hk obs)
      let stB := toggleRun true T K (fun i => (treeProtocol T).bob i y) k
        (heard s.schedule true hk obs)
      (a % 2 = 0 → stA.nextRecv = a + 1 ∧ stB.nextRecv = a) ∧
      (a % 2 = 1 → stA.nextRecv = a ∧ stB.nextRecv = a + 1) ∧
      (∀ i : Fin T, i.val < stA.nextRecv → stA.bits i = z i) ∧
      (∀ i : Fin T, i.val < stB.nextRecv → stB.bits i = z i) ∧
      (∀ φ : Bool, stA.own φ = if h : a < T then (if a % 2 = 0 ∧ φ = m ⟨a, h⟩ then !(stB.stored φ) else stB.stored φ) else stB.stored φ) ∧
      (∀ φ : Bool, stB.own φ = if h : a < T then (if a % 2 = 1 ∧ φ = m ⟨a, h⟩ then !(stA.stored φ) else stA.stored φ) else stA.stored φ) := by
  intro s z m k
  induction k with
  | zero =>
    intro hk
    dsimp only [toggleAcc, toggleRun]
    by_cases h0 : 0 < T
    · simp only [toggleInit, ↓reduceIte, Bool.true_eq_false, h0, ↓reduceDIte, Nat.zero_mod, zero_add]
      have hz0 : (treeProtocol T).alice ⟨0, h0⟩ x Fin.elim0 = z ⟨0, h0⟩ := by
        have hstep := (treeProtocol T).transcript_step x y ⟨0, h0⟩
        simp only [Nat.zero_mod, ↓reduceIte] at hstep
        have heq : (fun j : Fin 0 => z (Fin.castLE (Nat.zero_le T) j)) = Fin.elim0 := by
          funext j; exact Fin.elim0 j
        rw [heq] at hstep
        exact hstep.symm
      refine ⟨fun _ => ⟨trivial, trivial⟩, fun h => by omega, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = ⟨0, h0⟩ := Fin.ext (by dsimp only; omega)
        subst hi0
        simpa using hz0
      · intro i hi; omega
      · intro φ
        simp only [toggleBit, hz0, h0, ↓reduceDIte, Nat.zero_mod, true_and]
        by_cases hφ : φ = m ⟨0, h0⟩ <;> simp [hφ, m]
      · intro φ; simp [h0]
    · simp only [toggleInit, ↓reduceIte, Bool.true_eq_false, h0, ↓reduceDIte]
      refine ⟨fun _ => ⟨trivial, trivial⟩, fun h => by omega, fun i _ => absurd i.isLt (by omega),
        fun i _ => absurd i.isLt (by omega), fun φ => by simp [h0], fun φ => by simp [h0]⟩
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    obtain ⟨hEven, hOdd, hBitsA, hBitsB, hOwnA, hOwnB⟩ := ih hk'
    set a := toggleAcc m e k hk'
    set obsPrev := s.run x y e k hk'
    set obsCurr := s.run x y e (k + 1) hk
    set stA0 := toggleRun false T K (fun i => (treeProtocol T).alice i x) k
      (heard s.schedule false hk' obsPrev)
    set stB0 := toggleRun true T K (fun i => (treeProtocol T).bob i y) k
      (heard s.schedule true hk' obsPrev)
    have hprevA : (fun i : Fin k => heard s.schedule false hk obsCurr i.castSucc) =
        heard s.schedule false hk' obsPrev := by
      funext i
      simp only [heard, Fin.castLE_castSucc, obsCurr, obsPrev, s.run_castSucc]
    have hprevB : (fun i : Fin k => heard s.schedule true hk obsCurr i.castSucc) =
        heard s.schedule true hk' obsPrev := by
      funext i
      simp only [heard, Fin.castLE_castSucc, obsCurr, obsPrev, s.run_castSucc]
    have hlast := s.run_last x y e ⟨k, hk⟩
    have hlast_obs : obsCurr (Fin.last k) = if e ⟨k, hk⟩ then none else
        some (s.send x y ⟨k, hk⟩ obsPrev) := hlast
    -- Split by speaker of slot `k`: `k % 2 = 0` (Alice speaks) vs `k % 2 = 1` (Bob speaks)
    by_cases hk_even : k % 2 = 0
    · -- Alice speaks at slot `k`
      have hsch : s.schedule ⟨k, hk⟩ = false := by simp [s, twoPhaseStrategy, altSchedule, hk_even]
      have hdec_k : decide (k % 2 = 1) = false := by simp [hk_even]
      have hstA1 : toggleRun false T K (fun i => (treeProtocol T).alice i x) (k + 1)
          (heard s.schedule false hk obsCurr) = stA0 := by
        simp [toggleRun, hprevA, toggleStep, hdec_k, stA0]
      have hsend : s.send x y ⟨k, hk⟩ obsPrev = stA0.own (slotPhase k) := by
        rw [OrderedStrategy.send]
        simp only [hsch, Bool.false_eq_true, ↓reduceIte]
        rfl
      have hcast : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := Fin.ext rfl
      have hheardB : heard s.schedule true hk obsCurr (Fin.last k) =
          if e ⟨k, hk⟩ then none else some (stA0.own (slotPhase k)) := by
        simp only [heard, hcast, hsch, Bool.false_eq_true, ↓reduceIte, hlast_obs, hsend]
      have hstB1 : toggleRun true T K (fun i => (treeProtocol T).bob i y) (k + 1)
          (heard s.schedule true hk obsCurr) =
          toggleStep true T K (fun i => (treeProtocol T).bob i y) stB0 k
            (if e ⟨k, hk⟩ then none else some (stA0.own (slotPhase k))) := by
        simp only [toggleRun, hprevB, hheardB, stB0]
      dsimp only
      rw [hstA1, hstB1]
      -- Check whether an acceptance occurs at slot `k`
      by_cases hacc : ∃ ha : a < T, a % 2 = 0 ∧ e ⟨k, hk⟩ = false ∧ slotPhase k = m ⟨a, ha⟩
      · obtain ⟨ha, ha_even, he0, hph⟩ := hacc
        have hacc_eq : toggleAcc m e (k + 1) hk = a + 1 := by
          conv_lhs => unfold toggleAcc; dsimp only
          simp [a, ha, hk_even, ha_even, he0, hph]
        rw [hacc_eq]
        obtain ⟨hnextA, hnextB⟩ := hEven ha_even
        have hdiff : stA0.own (slotPhase k) ≠ stB0.stored (slotPhase k) := by
          rw [hOwnA (slotPhase k)]
          simp [ha, ha_even, hph]
        have hdec_opp : xor (slotPhase k) (K ⟨a, ha⟩) = z ⟨a, ha⟩ := by
          rw [hph]; simp [m]
        have ha1_odd : (a + 1) % 2 = 1 := by omega
        -- Evaluate `toggleStep` for Bob
        have hstepB : toggleStep true T K (fun i => (treeProtocol T).bob i y) stB0 k
            (if e ⟨k, hk⟩ then none else some (stA0.own (slotPhase k))) =
            let stored' := toggleBit stB0.stored (slotPhase k)
            let bits1 : Fin T → Bool := fun i => if i.val = a then z ⟨a, ha⟩ else stB0.bits i
            if h2 : a + 1 < T then
              let bOwn := (treeProtocol T).bob ⟨a + 1, h2⟩ y (fun j => bits1 ⟨j.val, lt_trans j.isLt h2⟩)
              let bits2 : Fin T → Bool := fun i => if i.val = a + 1 then bOwn else bits1 i
              let own' := toggleBit stB0.own (xor bOwn (K ⟨a + 1, h2⟩))
              { nextRecv := a + 2, bits := bits2, own := own', stored := stored' }
            else
              { nextRecv := a + 2, bits := bits1, own := stB0.own, stored := stored' } := by
          rcases stB0 with ⟨nr, bitsB, ownB, storedB⟩
          dsimp only at hnextB hdiff ⊢
          subst hnextB
          simp [toggleStep, hdec_k, he0, hdiff, ha, hdec_opp]
        rw [hstepB]
        have hbits1_eq : ∀ i : Fin T, i.val < a + 1 →
            (if i.val = a then z ⟨a, ha⟩ else stB0.bits i) = z i := by
          intro i hi
          by_cases hia : i.val = a
          · have : i = ⟨a, ha⟩ := Fin.ext hia; subst this; simp
          · rw [ite_eq_right hia]; exact hBitsB i (by omega)
        have hownA_after : ∀ φ : Bool, stA0.own φ = toggleBit stB0.stored (slotPhase k) φ := by
          intro φ
          rw [hOwnA φ]
          unfold toggleBit
          by_cases hφ : φ = slotPhase k
          · subst hφ; simp [ha, ha_even, hph]
          · have hφ' : φ ≠ m ⟨a, ha⟩ := fun h => hφ (h.trans hph.symm)
            simp [hφ, hφ']
        by_cases h2 : a + 1 < T
        · simp only [h2, ↓reduceDIte]
          have hbOwn_eq : (treeProtocol T).bob ⟨a + 1, h2⟩ y
              (fun j : Fin (a + 1) => if j.val = a then z ⟨a, ha⟩ else stB0.bits ⟨j.val, lt_trans j.isLt h2⟩) =
              z ⟨a + 1, h2⟩ := by
            have hstep := (treeProtocol T).transcript_step x y ⟨a + 1, h2⟩
            have hnot_even : ¬ ((a + 1) % 2 = 0) := by omega
            simp only [hnot_even, ↓reduceIte] at hstep
            dsimp only [z]
            rw [hstep]
            congr 1; funext j
            exact hbits1_eq ⟨j.val, lt_trans j.isLt h2⟩ j.isLt
          refine ⟨fun h => by omega, fun _ => ⟨hnextA, trivial⟩, hBitsA, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hi1 : i.val = a + 1
            · have : i = ⟨a + 1, h2⟩ := Fin.ext hi1; subst this; simpa using hbOwn_eq
            · rw [ite_eq_right hi1]; exact hbits1_eq i (by omega)
          · intro φ; simp [ha1_odd, hownA_after φ]
          · intro φ
            have hB0 : stB0.own φ = stA0.stored φ := by
              rw [hOwnB φ]; simp [ha_even]
            simp only [toggleBit, hbOwn_eq, h2, ha1_odd, true_and, hB0]
            by_cases hφ : φ = m ⟨a + 1, h2⟩ <;> simp [hφ, m]
        · simp only [h2, ↓reduceDIte]
          refine ⟨fun h => by omega, fun _ => ⟨hnextA, trivial⟩, hBitsA, ?_, ?_, ?_⟩
          · intro i hi; exact hbits1_eq i (by omega)
          · intro φ; simp [ha1_odd, hownA_after φ]
          · intro φ
            have hB0 : stB0.own φ = stA0.stored φ := by rw [hOwnB φ]; simp [ha_even]
            simp [h2, hB0]
      · -- No acceptance at Alice slot `k`
        have hacc_eq : toggleAcc m e (k + 1) hk = a := by
          unfold toggleAcc; dsimp only
          split_ifs with h1 h2
          · exfalso; exact hacc ⟨h1, by omega, h2.2.1, h2.2.2⟩
          · rfl
          · rfl
        rw [hacc_eq]
        have hstepB_id : toggleStep true T K (fun i => (treeProtocol T).bob i y) stB0 k
            (if e ⟨k, hk⟩ then none else some (stA0.own (slotPhase k))) = stB0 := by
          by_cases he0 : e ⟨k, hk⟩ = false
          · simp only [he0, Bool.false_eq_true, ↓reduceIte, toggleStep, hdec_k]
            have heq_own : stA0.own (slotPhase k) = stB0.stored (slotPhase k) := by
              rw [hOwnA (slotPhase k)]
              split_ifs with h1 h2
              · exfalso; exact hacc ⟨h1, h2.1, he0, h2.2⟩
              · rfl
              · rfl
            simp [heq_own]
          · have he1 : e ⟨k, hk⟩ = true := by cases he : e ⟨k, hk⟩ <;> simp_all
            simp [he1, toggleStep, hdec_k]
        rw [hstepB_id]
        exact ⟨hEven, hOdd, hBitsA, hBitsB, hOwnA, hOwnB⟩
    · -- Bob speaks at slot `k` (`k % 2 = 1`) — symmetric to Alice!
      have hk_odd : k % 2 = 1 := by omega
      have hsch : s.schedule ⟨k, hk⟩ = true := by simp [s, twoPhaseStrategy, altSchedule, hk_odd]
      have hdec_k : decide (k % 2 = 1) = true := by simp [hk_odd]
      have hstB1 : toggleRun true T K (fun i => (treeProtocol T).bob i y) (k + 1)
          (heard s.schedule true hk obsCurr) = stB0 := by
        simp [toggleRun, hprevB, toggleStep, hdec_k, stB0]
      have hsend : s.send x y ⟨k, hk⟩ obsPrev = stB0.own (slotPhase k) := by
        rw [OrderedStrategy.send]
        simp only [hsch, ↓reduceIte]
        rfl
      have hcast : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := Fin.ext rfl
      have hheardA : heard s.schedule false hk obsCurr (Fin.last k) =
          if e ⟨k, hk⟩ then none else some (stB0.own (slotPhase k)) := by
        simp only [heard, hcast, hsch, Bool.true_eq_false, ↓reduceIte, hlast_obs, hsend]
      have hstA1 : toggleRun false T K (fun i => (treeProtocol T).alice i x) (k + 1)
          (heard s.schedule false hk obsCurr) =
          toggleStep false T K (fun i => (treeProtocol T).alice i x) stA0 k
            (if e ⟨k, hk⟩ then none else some (stB0.own (slotPhase k))) := by
        simp only [toggleRun, hprevA, hheardA, stA0]
      dsimp only
      rw [hstA1, hstB1]
      by_cases hacc : ∃ ha : a < T, a % 2 = 1 ∧ e ⟨k, hk⟩ = false ∧ slotPhase k = m ⟨a, ha⟩
      · obtain ⟨ha, ha_odd, he0, hph⟩ := hacc
        have hacc_eq : toggleAcc m e (k + 1) hk = a + 1 := by
          conv_lhs => unfold toggleAcc; dsimp only
          simp [a, ha, hk_odd, ha_odd, he0, hph]
        rw [hacc_eq]
        obtain ⟨hnextA, hnextB⟩ := hOdd ha_odd
        have hdiff : stB0.own (slotPhase k) ≠ stA0.stored (slotPhase k) := by
          rw [hOwnB (slotPhase k)]
          simp [ha, ha_odd, hph]
        have hdec_opp : xor (slotPhase k) (K ⟨a, ha⟩) = z ⟨a, ha⟩ := by
          rw [hph]; simp [m]
        have ha1_even : (a + 1) % 2 = 0 := by omega
        have hstepA : toggleStep false T K (fun i => (treeProtocol T).alice i x) stA0 k
            (if e ⟨k, hk⟩ then none else some (stB0.own (slotPhase k))) =
            let stored' := toggleBit stA0.stored (slotPhase k)
            let bits1 : Fin T → Bool := fun i => if i.val = a then z ⟨a, ha⟩ else stA0.bits i
            if h2 : a + 1 < T then
              let bOwn := (treeProtocol T).alice ⟨a + 1, h2⟩ x (fun j => bits1 ⟨j.val, lt_trans j.isLt h2⟩)
              let bits2 : Fin T → Bool := fun i => if i.val = a + 1 then bOwn else bits1 i
              let own' := toggleBit stA0.own (xor bOwn (K ⟨a + 1, h2⟩))
              { nextRecv := a + 2, bits := bits2, own := own', stored := stored' }
            else
              { nextRecv := a + 2, bits := bits1, own := stA0.own, stored := stored' } := by
          rcases stA0 with ⟨nr, bitsA, ownA, storedA⟩
          dsimp only at hnextA hdiff ⊢
          subst hnextA
          simp [toggleStep, hdec_k, he0, hdiff, ha, hdec_opp]
        rw [hstepA]
        have hbits1_eq : ∀ i : Fin T, i.val < a + 1 →
            (if i.val = a then z ⟨a, ha⟩ else stA0.bits i) = z i := by
          intro i hi
          by_cases hia : i.val = a
          · have : i = ⟨a, ha⟩ := Fin.ext hia; subst this; simp
          · rw [ite_eq_right hia]; exact hBitsA i (by omega)
        have hownB_after : ∀ φ : Bool, stB0.own φ = toggleBit stA0.stored (slotPhase k) φ := by
          intro φ
          rw [hOwnB φ]
          unfold toggleBit
          by_cases hφ : φ = slotPhase k
          · subst hφ; simp [ha, ha_odd, hph]
          · have hφ' : φ ≠ m ⟨a, ha⟩ := fun h => hφ (h.trans hph.symm)
            simp [hφ, hφ']
        by_cases h2 : a + 1 < T
        · simp only [h2, ↓reduceDIte]
          have hbOwn_eq : (treeProtocol T).alice ⟨a + 1, h2⟩ x
              (fun j : Fin (a + 1) => if j.val = a then z ⟨a, ha⟩ else stA0.bits ⟨j.val, lt_trans j.isLt h2⟩) =
              z ⟨a + 1, h2⟩ := by
            have hstep := (treeProtocol T).transcript_step x y ⟨a + 1, h2⟩
            simp only [ha1_even, ↓reduceIte] at hstep
            dsimp only [z]
            rw [hstep]
            congr 1; funext j
            exact hbits1_eq ⟨j.val, lt_trans j.isLt h2⟩ j.isLt
          refine ⟨fun _ => ⟨trivial, hnextB⟩, fun h => by omega, ?_, hBitsB, ?_, ?_⟩
          · intro i hi
            by_cases hi1 : i.val = a + 1
            · have : i = ⟨a + 1, h2⟩ := Fin.ext hi1; subst this; simpa using hbOwn_eq
            · rw [ite_eq_right hi1]; exact hbits1_eq i (by omega)
          · intro φ
            have hA0 : stA0.own φ = stB0.stored φ := by rw [hOwnA φ]; simp [ha_odd]
            simp only [toggleBit, hbOwn_eq, h2, ha1_even, true_and, hA0]
            by_cases hφ : φ = m ⟨a + 1, h2⟩ <;> simp [hφ, m]
          · intro φ; simp [ha1_even, hownB_after φ]
        · simp only [h2, ↓reduceDIte]
          refine ⟨fun _ => ⟨trivial, hnextB⟩, fun h => by omega, ?_, hBitsB, ?_, ?_⟩
          · intro i hi; exact hbits1_eq i (by omega)
          · intro φ
            have hA0 : stA0.own φ = stB0.stored φ := by rw [hOwnA φ]; simp [ha_odd]
            simp [h2, hA0]
          · intro φ; simp [ha1_even, hownB_after φ]
      · -- No acceptance at Bob slot `k`
        have hacc_eq : toggleAcc m e (k + 1) hk = a := by
          unfold toggleAcc; dsimp only
          split_ifs with h1 h2
          · exfalso; exact hacc ⟨h1, by omega, h2.2.1, h2.2.2⟩
          · rfl
          · rfl
        rw [hacc_eq]
        have hstepA_id : toggleStep false T K (fun i => (treeProtocol T).alice i x) stA0 k
            (if e ⟨k, hk⟩ then none else some (stB0.own (slotPhase k))) = stA0 := by
          by_cases he0 : e ⟨k, hk⟩ = false
          · simp only [he0, Bool.false_eq_true, ↓reduceIte, toggleStep, hdec_k]
            have heq_own : stB0.own (slotPhase k) = stA0.stored (slotPhase k) := by
              rw [hOwnB (slotPhase k)]
              split_ifs with h1 h2
              · exfalso; exact hacc ⟨h1, h2.1, he0, h2.2⟩
              · rfl
              · rfl
            simp [heq_own]
          · have he1 : e ⟨k, hk⟩ = true := by cases he : e ⟨k, hk⟩ <;> simp_all
            simp [he1, toggleStep, hdec_k]
        rw [hstepA_id]
        exact ⟨hEven, hOdd, hBitsA, hBitsB, hOwnA, hOwnB⟩

/-- Whenever `toggleAcc (z ⊕ K) e N = T`, both parties decode `z` exactly. -/
theorem twoPhase_outputs_of_acc {T N : ℕ} (K : Fin T → Bool)
    (x : TreeInput T 0) (y : TreeInput T 1) (e : Fin N → Bool)
    (hdone : toggleAcc (fun i => xor ((treeProtocol T).transcript x y i) (K i)) e N le_rfl = T) :
    (twoPhaseStrategy T N K).outputs x y e =
      ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) := by
  obtain ⟨hEven, hOdd, hBitsA, hBitsB, _, _⟩ := twoPhase_invariant K x y e N le_rfl
  rw [hdone] at hEven hOdd
  have hgeA : T ≤ (toggleRun false T K (fun i => (treeProtocol T).alice i x) N
      (heard (twoPhaseStrategy T N K).schedule false le_rfl
        ((twoPhaseStrategy T N K).run x y e N le_rfl))).nextRecv := by
    by_cases h : T % 2 = 0
    · linarith [(hEven h).1]
    · linarith [(hOdd (by omega)).1]
  have hgeB : T ≤ (toggleRun true T K (fun i => (treeProtocol T).bob i y) N
      (heard (twoPhaseStrategy T N K).schedule true le_rfl
        ((twoPhaseStrategy T N K).run x y e N le_rfl))).nextRecv := by
    by_cases h : T % 2 = 0
    · linarith [(hEven h).2]
    · linarith [(hOdd (by omega)).2]
  exact Prod.ext (funext fun i => hBitsA i (lt_of_lt_of_le i.isLt hgeA))
    (funext fun i => hBitsB i (lt_of_lt_of_le i.isLt hgeB))

/-! ### 4-state Markov potential MGF bound for `toggleAcc` -/

/-- Phase state of the toggle process at slot `k` with acceptance count `a` and masked bit `m_a`:
- `0`: active speaker's turn, target phase matches (`ActiveGood`)
- `1`: inactive speaker's turn, after a non-matching active slot (`OppAfterBad`)
- `2`: active speaker's turn, target phase does NOT match (`ActiveBad`)
- `3`: inactive speaker's turn, after a matching (erased) active slot (`OppAfterGood`). -/
private def toggleWeight (α : ℝ) (T : ℕ) (m : Fin T → Bool) (k a : ℕ) : ℝ :=
  if h : a < T then
    if k % 2 = a % 2 then
      if slotPhase k = m ⟨a, h⟩ then 1 else α ^ 2
    else
      -- Inactive speaker's turn: check whether the NEXT slot `k + 1` (active speaker's turn) matches!
      if slotPhase (k + 1) = m ⟨a, h⟩ then α else α ^ 3
  else 1

private theorem toggleWeight_ge_one {α : ℝ} (hα : 1 ≤ α) (T : ℕ) (m : Fin T → Bool) (k a : ℕ) :
    1 ≤ toggleWeight α T m k a := by
  unfold toggleWeight
  split_ifs <;> nlinarith [sq_nonneg (α - 1), pow_pos (by linarith : 0 < α) 2]

private theorem toggleWeight_le_cube {α : ℝ} (hα : 1 ≤ α) (T : ℕ) (m : Fin T → Bool) (k a : ℕ) :
    toggleWeight α T m k a ≤ α ^ 3 := by
  unfold toggleWeight
  split_ifs <;> nlinarith [sq_nonneg (α - 1), pow_pos (by linarith : 0 < α) 2]

/-- Phase parity identity: `slotPhase (k + 2) = !(slotPhase k)`. -/
private theorem slotPhase_add_two (k : ℕ) : slotPhase (k + 2) = !(slotPhase k) := by
  unfold slotPhase
  have h : (k + 2) / 2 = k / 2 + 1 := by omega
  rw [h]
  cases hpar : (k / 2) % 2 with
  | zero => simp [Nat.add_mod, hpar]
  | succ r =>
    have hr : r = 0 := by omega
    subst hr
    simp [Nat.add_mod, hpar]

/-- Averaging out one independent coordinate of an i.i.d. `Bern(ε)` mask. -/
private theorem maskExpect_indep_coord {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (idx : Fin N) (F : (Fin N → Bool) → Bool → ℝ)
    (hind : ∀ e v w, F (Function.update e idx v) w = F e w) :
    maskExpect ε hε hε' (fun e => F e (e idx)) =
      maskExpect ε hε hε' (fun e => ε * F e true + (1 - ε) * F e false) := by
  unfold maskExpect
  let eqv := Equiv.piSplitAt idx (fun _ : Fin N => Bool)
  rw [← eqv.symm.sum_comp, ← eqv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro rest _
  have hupd (v : Bool) : eqv.symm (v, rest) = Function.update (eqv.symm (false, rest)) idx v := by
    funext j
    by_cases hj : j = idx
    · subst hj; simp [eqv, Function.update_self]
    · simp [eqv, Function.update_of_ne hj, hj]
  have hF (v w : Bool) : F (eqv.symm (v, rest)) w = F (eqv.symm (false, rest)) w := by
    rw [hupd v, hind]
  have hpmf (v : Bool) :
      (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf (eqv.symm (v, rest)) =
        (ProbDist.bernoulli ε hε hε').pmf v *
          ∏ j ∈ Finset.univ.erase idx,
            (ProbDist.bernoulli ε hε hε').pmf (eqv.symm (false, rest) j) := by
    unfold Bridge.iidDist
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
    congr 1
    · simp [eqv]
    · apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
      rw [hupd v, Function.update_of_ne hne]
  have hev (v : Bool) : eqv.symm (v, rest) idx = v := by simp [eqv]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [hev, hF, hpmf]
  simp only [ProbDist.bernoulli, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Averaging out one independent coordinate of the uniform distribution on `Fin T → Bool`. -/
private theorem uniform_indep_coord {T : ℕ} (idx : Fin T) (G : (Fin T → Bool) → Bool → ℝ)
    (hind : ∀ m v w, G (Function.update m idx v) w = G m w) :
    distExpect (ProbDist.uniform : ProbDist (Fin T → Bool)) (fun m => G m (m idx)) =
      distExpect (ProbDist.uniform : ProbDist (Fin T → Bool))
        (fun m => (G m true + G m false) / 2) := by
  unfold distExpect
  let eqv := Equiv.piSplitAt idx (fun _ : Fin T => Bool)
  rw [← eqv.symm.sum_comp, ← eqv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro rest _
  have hupd (v : Bool) : eqv.symm (v, rest) = Function.update (eqv.symm (false, rest)) idx v := by
    funext j
    by_cases hj : j = idx
    · subst hj; simp [eqv, Function.update_self]
    · simp [eqv, Function.update_of_ne hj, hj]
  have hG (v w : Bool) : G (eqv.symm (v, rest)) w = G (eqv.symm (false, rest)) w := by
    rw [hupd v, hind]
  have hev (v : Bool) : eqv.symm (v, rest) idx = v := by simp [eqv]
  simp only [Fintype.sum_bool, hev, hG, ProbDist.uniform]
  ring

/-- `toggleAcc m e k hk` only inspects `m i` for `i < toggleAcc m e k hk` (and at most `i = toggleAcc m e k hk`).
In particular, updating `m` at any coordinate `j > toggleAcc m e k hk` does not change `toggleAcc`. -/
private theorem toggleAcc_update_gt {T N : ℕ} (m : Fin T → Bool) (e : Fin N → Bool)
    (j : Fin T) (v : Bool) :
    ∀ (k : ℕ) (hk : k ≤ N),
      toggleAcc m e k hk < j.val →
      toggleAcc (Function.update m j v) e k hk = toggleAcc m e k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk hlt
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    have hmono : toggleAcc m e k hk' ≤ toggleAcc m e (k + 1) hk := by
      conv_rhs => unfold toggleAcc; dsimp only
      by_cases ha : toggleAcc m e k hk' < T
      · simp only [ha, ↓reduceDIte]; split_ifs <;> omega
      · simp only [ha, ↓reduceDIte]; exact le_rfl
    have hprev := ih hk' (lt_of_le_of_lt hmono hlt)
    unfold toggleAcc; dsimp only
    rw [hprev]
    by_cases ha : toggleAcc m e k hk' < T
    · rw [dif_pos ha, dif_pos ha]
      have hlt' : toggleAcc m e k hk' < j.val := lt_of_le_of_lt hmono hlt
      have hne : (⟨toggleAcc m e k hk', ha⟩ : Fin T) ≠ j := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      simp [Function.update_of_ne hne]
    · rw [dif_neg ha, dif_neg ha]

/-- One-step homogeneous MGF contraction for `r^(toggleAcc) * toggleWeight - r^T`. -/
private theorem toggle_mgf_step {ε α r : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hα : 1 ≤ α) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcontr : α * ((1 - ε) * r * (1 + α ^ 2) / 2 + ε * α ^ 3) ≤ 1)
    (T N : ℕ) (k : ℕ) (hk : k + 1 ≤ N) :
    let PM : ProbDist (Fin T → Bool) := ProbDist.uniform
    distExpect PM (fun m => maskExpect ε hε hε' (fun e : Fin N → Bool =>
        r ^ (toggleAcc m e (k + 1) hk) * toggleWeight α T m (k + 1) (toggleAcc m e (k + 1) hk) - r ^ T)) ≤
      α⁻¹ * distExpect PM (fun m => maskExpect ε hε hε' (fun e : Fin N → Bool =>
        r ^ (toggleAcc m e k (Nat.le_of_succ_le hk)) *
          toggleWeight α T m k (toggleAcc m e k (Nat.le_of_succ_le hk)) - r ^ T)) := by
  intro PM
  have hαpos : 0 < α := by linarith
  have hk' : k ≤ N := Nat.le_of_succ_le hk
  -- Step 1: average out `e ⟨k, hk⟩`
  have hstep_e (m : Fin T → Bool) :
      maskExpect ε hε hε' (fun e : Fin N → Bool =>
        r ^ (toggleAcc m e (k + 1) hk) * toggleWeight α T m (k + 1) (toggleAcc m e (k + 1) hk) - r ^ T) =
      maskExpect ε hε hε' (fun e : Fin N → Bool =>
        let a := toggleAcc m e k hk'
        if h : a < T then
          if k % 2 = a % 2 then
            if slotPhase k = m ⟨a, h⟩ then
              (1 - ε) * (r ^ (a + 1) * toggleWeight α T m (k + 1) (a + 1)) +
              ε * (r ^ a * toggleWeight α T m (k + 1) a) - r ^ T
            else
              r ^ a * toggleWeight α T m (k + 1) a - r ^ T
          else
            r ^ a * toggleWeight α T m (k + 1) a - r ^ T
        else 0) := by
    let F : (Fin N → Bool) → Bool → ℝ := fun e ek =>
      let a := toggleAcc m e k hk'
      let a' := if h : a < T then
        if k % 2 = a % 2 ∧ ek = false ∧ slotPhase k = m ⟨a, h⟩ then a + 1 else a
        else a
      r ^ a' * toggleWeight α T m (k + 1) a' - r ^ T
    have hind : ∀ e v w, F (Function.update e ⟨k, hk⟩ v) w = F e w := by
      intro e v w
      have hacc : toggleAcc m (Function.update e ⟨k, hk⟩ v) k hk' = toggleAcc m e k hk' := by
        have hgen : ∀ (j : ℕ) (hj : j ≤ k),
            toggleAcc m (Function.update e ⟨k, hk⟩ v) j (hj.trans hk') =
              toggleAcc m e j (hj.trans hk') := by
          intro j; induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro hj; unfold toggleAcc; dsimp only; rw [ihj (Nat.le_of_succ_le hj)]
            have hne : (⟨j, lt_of_lt_of_le hj hk'⟩ : Fin N) ≠ ⟨k, hk⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp [Function.update_of_ne hne]
        exact hgen k le_rfl
      simp only [F, hacc]
    have hlhs : (fun e : Fin N → Bool =>
        r ^ (toggleAcc m e (k + 1) hk) * toggleWeight α T m (k + 1) (toggleAcc m e (k + 1) hk) - r ^ T) =
        fun e => F e (e ⟨k, hk⟩) := by
      funext e; rfl
    rw [hlhs, maskExpect_indep_coord hε hε' ⟨k, hk⟩ F hind]
    congr 1; funext e
    dsimp only [F]
    set a := toggleAcc m e k hk'
    by_cases h : a < T
    · simp only [h, ↓reduceDIte]
      by_cases hpar : k % 2 = a % 2
      · by_cases hph : slotPhase k = m ⟨a, h⟩
        · simp only [hpar, hph, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte, true_and]
          ring
        · simp only [hpar, hph, and_false, ↓reduceIte]; ring
      · simp only [hpar, false_and, ↓reduceIte]; ring
    · have haT : a = T := le_antisymm (toggleAcc_le m e k hk') (not_lt.mp h)
      simp only [h, ↓reduceDIte, haT, toggleWeight, lt_irrefl, mul_one, sub_self, mul_zero, add_zero]
  simp_rw [hstep_e]
  -- Swap `distExpect PM` and `maskExpect`, then bound each fixed `e` by averaging over `m_{a+1}`!
  have hswap (G : (Fin T → Bool) → (Fin N → Bool) → ℝ) :
      distExpect PM (fun m => maskExpect ε hε hε' (fun e => G m e)) =
      maskExpect ε hε hε' (fun e => distExpect PM (fun m => G m e)) := by
    unfold distExpect maskExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hswap, hswap, ← maskExpect_const_mul]
  apply maskExpect_mono
  intro e
  -- Decompose the advance term by the value `a ∈ Fin T` so we can average out `m ⟨a + 1, _⟩`!
  have havg_adv :
      distExpect PM (fun m =>
        let a := toggleAcc m e k hk'
        if h : a < T then
          if k % 2 = a % 2 ∧ slotPhase k = m ⟨a, h⟩ then
            (1 - ε) * (r ^ (a + 1) * toggleWeight α T m (k + 1) (a + 1))
          else 0
        else 0) ≤
      distExpect PM (fun m =>
        let a := toggleAcc m e k hk'
        if h : a < T then
          if k % 2 = a % 2 ∧ slotPhase k = m ⟨a, h⟩ then
            (1 - ε) * (r ^ (a + 1) * ((1 + α ^ 2) / 2))
          else 0
        else 0) := by
    -- Split by `a₀ : Fin T`
    have hsplit (W : (Fin T → Bool) → (a₀ : Fin T) → ℝ) :
        distExpect PM (fun m =>
          let a := toggleAcc m e k hk'
          if h : a < T then
            if k % 2 = a % 2 ∧ slotPhase k = m ⟨a, h⟩ then W m ⟨a, h⟩ else 0
          else 0) =
        ∑ a₀ : Fin T, distExpect PM (fun m =>
          if toggleAcc m e k hk' = a₀.val ∧ k % 2 = a₀.val % 2 ∧ slotPhase k = m a₀ then
            W m a₀ else 0) := by
      rw [← distExpect_finset_sum]
      congr 1; funext m
      by_cases h : toggleAcc m e k hk' < T
      · rw [Finset.sum_eq_single ⟨toggleAcc m e k hk', h⟩]
        · simp [h]
        · intro a₀ _ hne
          have hval : toggleAcc m e k hk' ≠ a₀.val := fun hv => hne (Fin.ext hv.symm)
          simp [hval]
        · simp
      · simp only [h, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero; intro a₀ _
        have hne : toggleAcc m e k hk' ≠ a₀.val := fun hv => h (hv ▸ a₀.isLt)
        simp [hne]
    rw [hsplit (fun m a₀ => (1 - ε) * (r ^ (a₀.val + 1) * toggleWeight α T m (k + 1) (a₀.val + 1))),
        hsplit (fun _ a₀ => (1 - ε) * (r ^ (a₀.val + 1) * ((1 + α ^ 2) / 2)))]
    apply Finset.sum_le_sum
    intro a₀ _
    by_cases h1 : a₀.val + 1 < T
    · let idx : Fin T := ⟨a₀.val + 1, h1⟩
      let G : (Fin T → Bool) → Bool → ℝ := fun m v =>
        if toggleAcc m e k hk' = a₀.val ∧ k % 2 = a₀.val % 2 ∧ slotPhase k = m a₀ then
          (1 - ε) * (r ^ (a₀.val + 1) * (if slotPhase (k + 1) = v then 1 else α ^ 2))
        else 0
      have hind : ∀ m v w, G (Function.update m idx v) w = G m w := by
        intro m v w
        have hne : a₀ ≠ idx := by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega
        have hacc_iff : toggleAcc (Function.update m idx v) e k hk' = a₀.val ↔
            toggleAcc m e k hk' = a₀.val := by
          constructor
          · intro hupd
            have hlt : toggleAcc (Function.update m idx v) e k hk' < idx.val := by
              change toggleAcc (Function.update m idx v) e k hk' < a₀.val + 1; omega
            have hback := toggleAcc_update_gt (Function.update m idx v) e idx (m idx) k hk' hlt
            have hrest : Function.update (Function.update m idx v) idx (m idx) = m := by
              funext j; by_cases hj : j = idx <;> simp [hj]
            rw [hrest] at hback
            rw [hback, hupd]
          · intro hcur
            have hlt : toggleAcc m e k hk' < idx.val := by
              change toggleAcc m e k hk' < a₀.val + 1; omega
            rw [toggleAcc_update_gt m e idx v k hk' hlt, hcur]
        simp only [G, hacc_iff, Function.update_of_ne hne]
      have hlhs_eq : (fun m : Fin T → Bool =>
          if toggleAcc m e k hk' = a₀.val ∧ k % 2 = a₀.val % 2 ∧ slotPhase k = m a₀ then
            (1 - ε) * (r ^ (a₀.val + 1) * toggleWeight α T m (k + 1) (a₀.val + 1))
          else 0) = fun m => G m (m idx) := by
        funext m
        dsimp only [G]
        by_cases hc : toggleAcc m e k hk' = a₀.val ∧ k % 2 = a₀.val % 2 ∧ slotPhase k = m a₀
        · simp only [hc, ↓reduceIte]
          have hpar1 : (k + 1) % 2 = (a₀.val + 1) % 2 := by omega
          simp only [toggleWeight, h1, ↓reduceDIte, hpar1, ↓reduceIte, idx]
        · simp only [hc, ↓reduceIte]
      rw [hlhs_eq, uniform_indep_coord idx G hind]
      apply le_of_eq
      congr 1; funext m
      dsimp only [G]
      by_cases hc : toggleAcc m e k hk' = a₀.val ∧ k % 2 = a₀.val % 2 ∧ slotPhase k = m a₀
      · simp only [hc, ↓reduceIte]
        cases slotPhase (k + 1) <;> simp <;> ring
      · simp only [hc, ↓reduceIte]; ring
    · -- `a₀.val + 1 = T`, so `toggleWeight = 1 ≤ (1 + α^2) / 2`!
      apply distExpect_mono
      intro m
      split_ifs with hc
      · simp only [toggleWeight, h1, ↓reduceDIte]
        have hle : (1 : ℝ) ≤ (1 + α ^ 2) / 2 := by nlinarith
        have hnn : 0 ≤ (1 - ε) * r ^ (a₀.val + 1) := by positivity
        nlinarith
      · exact le_rfl
  -- Now compare the remaining terms pointwise for each `m`!
  have hrew : distExpect PM (fun m =>
      let a := toggleAcc m e k hk'
      if h : a < T then
        if k % 2 = a % 2 then
          if slotPhase k = m ⟨a, h⟩ then
            (1 - ε) * (r ^ (a + 1) * toggleWeight α T m (k + 1) (a + 1)) +
            ε * (r ^ a * toggleWeight α T m (k + 1) a) - r ^ T
          else
            r ^ a * toggleWeight α T m (k + 1) a - r ^ T
        else
          r ^ a * toggleWeight α T m (k + 1) a - r ^ T
      else 0) =
      distExpect PM (fun m =>
        let a := toggleAcc m e k hk'
        if h : a < T then
          if k % 2 = a % 2 ∧ slotPhase k = m ⟨a, h⟩ then
            (1 - ε) * (r ^ (a + 1) * toggleWeight α T m (k + 1) (a + 1))
          else 0
        else 0) +
      distExpect PM (fun m =>
        let a := toggleAcc m e k hk'
        if h : a < T then
          if k % 2 = a % 2 then
            if slotPhase k = m ⟨a, h⟩ then
              ε * (r ^ a * toggleWeight α T m (k + 1) a) - r ^ T
            else
              r ^ a * toggleWeight α T m (k + 1) a - r ^ T
          else
            r ^ a * toggleWeight α T m (k + 1) a - r ^ T
        else 0) := by
    rw [← distExpect_add]
    congr 1; funext m
    dsimp only
    by_cases h : toggleAcc m e k hk' < T
    · simp only [h, ↓reduceDIte]
      by_cases h1 : k % 2 = toggleAcc m e k hk' % 2
      · by_cases h2 : slotPhase k = m ⟨toggleAcc m e k hk', h⟩
        · simp only [h1, h2, and_self, ↓reduceIte]; ring
        · simp only [h1, h2, and_false, ↓reduceIte]; ring
      · simp only [h1, false_and, ↓reduceIte]; ring
    · simp only [h, ↓reduceDIte, add_zero]
  rw [hrew]
  refine (add_le_add_left havg_adv _).trans ?_
  rw [← distExpect_add, ← distExpect_const_mul]
  apply distExpect_mono
  intro m
  dsimp only
  set a := toggleAcc m e k hk'
  by_cases ha : a < T
  · simp only [ha, ↓reduceDIte]
    have hra : 0 ≤ r ^ a := pow_nonneg hr0.le a
    have hrT_le : r ^ T ≤ r ^ a := pow_le_pow_of_le_one hr0.le hr1 ha.le
    by_cases hpar : k % 2 = a % 2
    · have hpar1 : ¬ ((k + 1) % 2 = a % 2) := by omega
      by_cases hph : slotPhase k = m ⟨a, ha⟩
      · -- ActiveGood: `toggleWeight k = 1`, `toggleWeight (k+1) a = α^3` (since `slotPhase (k+2) = !slotPhase k ≠ m a`)
        have hph2 : slotPhase (k + 2) ≠ m ⟨a, ha⟩ := by
          rw [slotPhase_add_two, hph]; cases m ⟨a, ha⟩ <;> simp
        have hw_k : toggleWeight α T m k a = 1 := by simp [toggleWeight, ha, hpar, hph]
        have hw_k1 : toggleWeight α T m (k + 1) a = α ^ 3 := by
          simp [toggleWeight, ha, hpar1, show k + 1 + 1 = k + 2 from rfl, hph2]
        simp only [hpar, hph, and_self, ↓reduceIte, hw_k, hw_k1, mul_one]
        have hcontr' : (1 - ε) * r * ((1 + α ^ 2) / 2) + ε * α ^ 3 ≤ α⁻¹ := by
          have h1 : α * ((1 - ε) * r * ((1 + α ^ 2) / 2) + ε * α ^ 3) ≤ α * α⁻¹ := by
            rw [mul_inv_cancel₀ hαpos.ne']; linarith [hcontr]
          exact le_of_mul_le_mul_left h1 hαpos
        have hmain : (1 - ε) * (r ^ (a + 1) * ((1 + α ^ 2) / 2)) + ε * (r ^ a * α ^ 3) ≤ α⁻¹ * r ^ a := by
          rw [pow_succ]
          have : (1 - ε) * (r ^ a * r * ((1 + α ^ 2) / 2)) + ε * (r ^ a * α ^ 3) =
              r ^ a * ((1 - ε) * r * ((1 + α ^ 2) / 2) + ε * α ^ 3) := by ring
          rw [this]
          nlinarith [hcontr', hra]
        have hinv_le : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
        nlinarith [hmain, pow_nonneg hr0.le T, hinv_le]
      · -- ActiveBad: `toggleWeight k = α^2`, `toggleWeight (k+1) a = α`
        have hph2 : slotPhase (k + 2) = m ⟨a, ha⟩ := by
          rw [slotPhase_add_two]; cases h1 : slotPhase k <;> cases h2 : m ⟨a, ha⟩ <;> simp_all
        have hw_k : toggleWeight α T m k a = α ^ 2 := by simp [toggleWeight, ha, hpar, hph]
        have hw_k1 : toggleWeight α T m (k + 1) a = α := by
          simp [toggleWeight, ha, hpar1, show k + 1 + 1 = k + 2 from rfl, hph2]
        simp only [hpar, hph, and_false, ↓reduceIte, zero_add, hw_k, hw_k1]
        have h1 : α⁻¹ * (r ^ a * α ^ 2) = r ^ a * α := by field_simp [hαpos.ne']
        have hinv_le : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
        nlinarith [h1, pow_nonneg hr0.le T, hinv_le]
    · -- Inactive speaker's turn: `(k + 1) % 2 = a % 2`
      have hpar1 : (k + 1) % 2 = a % 2 := by omega
      simp only [hpar, false_and, ↓reduceIte, zero_add]
      by_cases hph1 : slotPhase (k + 1) = m ⟨a, ha⟩
      · have hw_k : toggleWeight α T m k a = α := by simp [toggleWeight, ha, hpar, hph1]
        have hw_k1 : toggleWeight α T m (k + 1) a = 1 := by simp [toggleWeight, ha, hpar1, hph1]
        rw [hw_k, hw_k1]
        have h1 : α⁻¹ * (r ^ a * α) = r ^ a * 1 := by field_simp [hαpos.ne']
        have hinv_le : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
        nlinarith [h1, pow_nonneg hr0.le T, hinv_le]
      · have hw_k : toggleWeight α T m k a = α ^ 3 := by simp [toggleWeight, ha, hpar, hph1]
        have hw_k1 : toggleWeight α T m (k + 1) a = α ^ 2 := by simp [toggleWeight, ha, hpar1, hph1]
        rw [hw_k, hw_k1]
        have h1 : α⁻¹ * (r ^ a * α ^ 3) = r ^ a * α ^ 2 := by field_simp [hαpos.ne']
        have hinv_le : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
        nlinarith [h1, pow_nonneg hr0.le T, hinv_le]
  · have haT : a = T := le_antisymm (toggleAcc_le m e k hk') (not_lt.mp ha)
    simp [ha, haT, toggleWeight]

/-- Iterated MGF bound over all `N` slots. -/
private theorem toggle_mgf_bound {ε α r : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hα : 1 ≤ α) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcontr : α * ((1 - ε) * r * (1 + α ^ 2) / 2 + ε * α ^ 3) ≤ 1) (T N : ℕ) :
    let PM : ProbDist (Fin T → Bool) := ProbDist.uniform
    distExpect PM (fun m => maskExpect ε hε hε' (fun e : Fin N → Bool =>
        r ^ (toggleAcc m e N le_rfl) * toggleWeight α T m N (toggleAcc m e N le_rfl) - r ^ T)) ≤
      α⁻¹ ^ N * α ^ 3 := by
  intro PM
  have hαpos : 0 < α := by linarith
  have hrec : ∀ (k : ℕ) (hk : k ≤ N),
      distExpect PM (fun m => maskExpect ε hε hε' (fun e : Fin N → Bool =>
        r ^ (toggleAcc m e k hk) * toggleWeight α T m k (toggleAcc m e k hk) - r ^ T)) ≤
      α⁻¹ ^ k * α ^ 3 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (fun m : Fin T → Bool => maskExpect ε hε hε' (fun e : Fin N → Bool =>
          r ^ (toggleAcc m e 0 (Nat.zero_le N)) *
            toggleWeight α T m 0 (toggleAcc m e 0 (Nat.zero_le N)) - r ^ T)) =
          (fun m : Fin T → Bool => toggleWeight α T m 0 0 - r ^ T) := by
        funext m
        have hconst : (fun e : Fin N → Bool =>
            r ^ (toggleAcc m e 0 (Nat.zero_le N)) *
              toggleWeight α T m 0 (toggleAcc m e 0 (Nat.zero_le N)) - r ^ T) =
            fun _ => toggleWeight α T m 0 0 - r ^ T := by
          funext e; simp [toggleAcc]
        rw [hconst, maskExpect_const]
      rw [h0, pow_zero, one_mul]
      calc distExpect PM (fun m => toggleWeight α T m 0 0 - r ^ T)
          ≤ distExpect PM (fun _ => α ^ 3) := by
            apply distExpect_mono; intro m
            linarith [toggleWeight_le_cube hα T m 0 0, pow_nonneg hr0.le T]
        _ = α ^ 3 := distExpect_const PM _
    | succ k ih =>
      intro hk
      have h1 := toggle_mgf_step hε hε' hα hr0 hr1 hcontr T N k hk
      have h2 := ih (Nat.le_of_succ_le hk)
      rw [pow_succ', mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hαpos.le))
  exact hrec N le_rfl

/-- Existence of contraction parameters `(s, α = exp s, r = exp (-s / R₀))` for any `R₀ < (1-ε)/(2(1+ε))`. -/
private theorem exists_toggle_contraction {ε R₀ : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hR0 : 0 < R₀) (hRlt : R₀ < (1 - ε) / (2 * (1 + ε))) :
    ∃ s : ℝ, 0 < s ∧
      Real.exp s * ((1 - ε) * Real.exp (-s / R₀) * (1 + Real.exp s ^ 2) / 2 + ε * Real.exp s ^ 3) ≤ 1 := by
  let F : ℝ → ℝ := fun s =>
    Real.exp s * ((1 - ε) * Real.exp (-s / R₀) * (1 + Real.exp s ^ 2) / 2 + ε * Real.exp s ^ 3)
  have hF0 : F 0 = 1 := by simp [F]; ring
  have hderiv : HasDerivAt F (2 * (1 + ε) - (1 - ε) / R₀) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (1 - ε) / 2 * Real.exp ((1 - 1 / R₀) * s))
        ((1 - ε) / 2 * (1 - 1 / R₀)) 0 := by
      have ha : HasDerivAt (fun s : ℝ => (1 - 1 / R₀) * s) (1 - 1 / R₀) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (1 - 1 / R₀)
      have hb : HasDerivAt (fun s : ℝ => Real.exp ((1 - 1 / R₀) * s)) (Real.exp ((1 - 1 / R₀) * 0) * (1 - 1 / R₀)) 0 :=
        (Real.hasDerivAt_exp ((1 - 1 / R₀) * 0)).comp 0 ha
      simpa [mul_zero, Real.exp_zero] using hb.const_mul ((1 - ε) / 2)
    have h2 : HasDerivAt (fun s : ℝ => (1 - ε) / 2 * Real.exp ((3 - 1 / R₀) * s))
        ((1 - ε) / 2 * (3 - 1 / R₀)) 0 := by
      have ha : HasDerivAt (fun s : ℝ => (3 - 1 / R₀) * s) (3 - 1 / R₀) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (3 - 1 / R₀)
      have hb : HasDerivAt (fun s : ℝ => Real.exp ((3 - 1 / R₀) * s)) (Real.exp ((3 - 1 / R₀) * 0) * (3 - 1 / R₀)) 0 :=
        (Real.hasDerivAt_exp ((3 - 1 / R₀) * 0)).comp 0 ha
      simpa [mul_zero, Real.exp_zero] using hb.const_mul ((1 - ε) / 2)
    have h3 : HasDerivAt (fun s : ℝ => ε * Real.exp (4 * s)) (ε * 4) 0 := by
      have ha : HasDerivAt (fun s : ℝ => 4 * s) 4 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (4 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.exp (4 * s)) (Real.exp (4 * 0) * 4) 0 :=
        (Real.hasDerivAt_exp (4 * 0)).comp 0 ha
      simpa [mul_zero, Real.exp_zero] using hb.const_mul ε
    have hsum := (h1.add h2).add h3
    have hEq : F = fun s : ℝ => (1 - ε) / 2 * Real.exp ((1 - 1 / R₀) * s) +
        (1 - ε) / 2 * Real.exp ((3 - 1 / R₀) * s) + ε * Real.exp (4 * s) := by
      funext s
      dsimp only [F]
      have hp2 : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [← Real.exp_nat_mul]; ring_nf
      have hp3 : Real.exp s ^ 3 = Real.exp (3 * s) := by rw [← Real.exp_nat_mul]; ring_nf
      rw [hp2, hp3]
      have he1 : Real.exp s * Real.exp (-s / R₀) = Real.exp ((1 - 1 / R₀) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp s * Real.exp (-s / R₀) * Real.exp (2 * s) = Real.exp ((3 - 1 / R₀) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he3 : Real.exp s * Real.exp (3 * s) = Real.exp (4 * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp s * ((1 - ε) * Real.exp (-s / R₀) * (1 + Real.exp (2 * s)) / 2 + ε * Real.exp (3 * s))
          = (1 - ε) / 2 * (Real.exp s * Real.exp (-s / R₀)) +
            (1 - ε) / 2 * (Real.exp s * Real.exp (-s / R₀) * Real.exp (2 * s)) +
            ε * (Real.exp s * Real.exp (3 * s)) := by ring
        _ = _ := by rw [he2, he1, he3]
    rw [hEq]
    refine hsum.congr_deriv ?_
    ring
  have hneg : 2 * (1 + ε) - (1 - ε) / R₀ < 0 := by
    have hpos : 0 < 2 * (1 + ε) := by linarith
    have hmul : 2 * (1 + ε) * R₀ < 1 - ε := by linarith [(lt_div_iff₀ hpos).mp hRlt]
    have hdiv : 2 * (1 + ε) < (1 - ε) / R₀ := (lt_div_iff₀ hR0).mpr hmul
    linarith
  have htend := hderiv.tendsto_slope_zero_right
  have hev := (tendsto_order.mp htend).2 0 hneg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  refine ⟨δ / 2, by linarith, ?_⟩
  have hmem : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hslope := hδ hmem (show (0 : ℝ) < δ / 2 by linarith)
  simp only [smul_eq_mul, zero_add, hF0] at hslope
  have hneg' : F (δ / 2) - 1 < 0 := by
    have hinv : 0 < (δ / 2)⁻¹ := inv_pos.mpr (by linarith)
    nlinarith
  exact le_of_lt (show F (δ / 2) < 1 by linarith)

/-- **Theorem 5 (`thm:two-phase`, Private-coin two-phase toggle achievability).**
For every `ε ∈ (0, 1)`, `C_int(ε) ≥ (1 - ε) / (2 * (1 + ε))`. -/
theorem two_phase_toggle_achievability {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    (1 - ε) / (2 * (1 + ε)) ≤ privateCapacity ε hε.le hε'.le := by
  have htarget_pos : 0 < (1 - ε) / (2 * (1 + ε)) := div_pos (by linarith) (by linarith)
  have htarget_lt : (1 - ε) / (2 * (1 + ε)) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  -- Show every `R' ∈ (0, (1-ε)/(2(1+ε)))` is `PrivateAchievable`, then take `sSup`!
  have hach : ∀ R' ∈ Set.Ioo (0 : ℝ) ((1 - ε) / (2 * (1 + ε))),
      PrivateAchievable ε hε.le hε'.le R' := by
    intro R' ⟨hR'0, hR'lt⟩
    -- Pick `R` strictly between `R'` and `(1-ε)/(2(1+ε))`, and `R₀` strictly between `R` and `(1-ε)/(2(1+ε))`
    let R := (R' + (1 - ε) / (2 * (1 + ε))) / 2
    let R₀ := (R + (1 - ε) / (2 * (1 + ε))) / 2
    have hR'ltR : R' < R := by dsimp [R]; linarith
    have hR0_pos : 0 < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hRltR0 : R < R₀ := by dsimp [R₀, R]; linarith
    have hR0_lt : R₀ < (1 - ε) / (2 * (1 + ε)) := by dsimp [R₀, R]; linarith
    obtain ⟨s, hspos, hcontr⟩ := exists_toggle_contraction hε.le hε' (by linarith) hR0_lt
    let α := Real.exp s
    let r := Real.exp (-s / R₀)
    have hα : 1 ≤ α := Real.one_le_exp hspos.le
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by linarith))
    let f : (T : ℕ) → (Fin T → Bool) → (Fin T → Bool) → ℝ := fun T z K =>
      maskExpect ε hε.le hε'.le (fun e : Fin (Nat.floor ((T : ℝ) / R)) → Bool =>
        if toggleAcc (fun i => xor (z i) (K i)) e (Nat.floor ((T : ℝ) / R)) le_rfl = T then 0 else 1)
    let δ : ℕ → ℝ := fun T =>
      (α ^ 3 / (r⁻¹ - 1)) * Real.exp (-s * ((Nat.floor ((T : ℝ) / R) : ℝ) - (T : ℝ) / R₀))
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      -- Since `⌊T / R⌋ - T / R₀ ≥ (1/R - 1/R₀) * T - 1 → +∞`, `exp(-s * (...)) → 0`!
      have hslope : 0 < s * (1 / R - 1 / R₀) := by
        apply mul_pos hspos
        rw [sub_pos, one_div_lt_one_div (by linarith) hR0_pos]
        exact hRltR0
      have hdom : Tendsto (fun T : ℕ =>
          (α ^ 3 / (r⁻¹ - 1)) * Real.exp s * Real.exp (-(s * (1 / R - 1 / R₀)) * (T : ℝ)))
          atTop (𝓝 0) := by
        have h := (Real.tendsto_exp_neg_atTop_nhds_zero).comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hslope)
        have h2 := h.const_mul ((α ^ 3 / (r⁻¹ - 1)) * Real.exp s)
        simpa [Function.comp_apply] using h2
      apply squeeze_zero_norm' _ hdom
      filter_upwards with T
      have hr_inv : 0 < r⁻¹ - 1 := by
        rw [sub_pos, one_lt_inv₀ hr0]; exact hr1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hfl : (T : ℝ) / R - 1 < (Nat.floor ((T : ℝ) / R) : ℝ) := Nat.sub_one_lt_floor _
      have h1 : (T : ℝ) / R = (T : ℝ) * (1 / R) := by ring
      have h2 : (T : ℝ) / R₀ = (T : ℝ) * (1 / R₀) := by ring
      nlinarith
    have hmean : ∀ T z, distExpect (ProbDist.uniform : ProbDist (Fin T → Bool)) (f T z) ≤ δ T := by
      intro T z
      let N := Nat.floor ((T : ℝ) / R)
      -- Bijection `K ↦ (fun i => xor (z i) (K i))` preserves uniform expectation
      have hbij : distExpect (ProbDist.uniform : ProbDist (Fin T → Bool)) (f T z) =
          distExpect (ProbDist.uniform : ProbDist (Fin T → Bool)) (fun m =>
            maskExpect ε hε.le hε'.le (fun e : Fin N → Bool =>
              if toggleAcc m e N le_rfl = T then 0 else 1)) := by
        let eqv : (Fin T → Bool) ≃ (Fin T → Bool) :=
          { toFun := fun K i => xor (z i) (K i)
            invFun := fun m i => xor (z i) (m i)
            left_inv := fun K => by funext i; dsimp only; cases z i <;> cases K i <;> rfl
            right_inv := fun m => by funext i; dsimp only; cases z i <;> cases m i <;> rfl }
        unfold distExpect f
        rw [← eqv.sum_comp]
        refine Finset.sum_congr rfl fun K _ => by simp [ProbDist.uniform, eqv, N]
      rw [hbij]
      -- Markov on `r^(acc) * W - r^T`
      have hr_inv : 0 < r⁻¹ - 1 := by rw [sub_pos, one_lt_inv₀ hr0]; exact hr1
      have hgap : 0 < r ^ T * (r⁻¹ - 1) := mul_pos (pow_pos hr0 T) hr_inv
      have hpw : ∀ (m : Fin T → Bool) (e : Fin N → Bool),
          (r ^ T * (r⁻¹ - 1)) * (if toggleAcc m e N le_rfl = T then 0 else 1) ≤
            r ^ (toggleAcc m e N le_rfl) * toggleWeight α T m N (toggleAcc m e N le_rfl) - r ^ T := by
        intro m e
        by_cases hd : toggleAcc m e N le_rfl = T
        · simp [hd, toggleWeight]
        · rw [ite_eq_right hd, mul_one]
          have hlt : toggleAcc m e N le_rfl < T := lt_of_le_of_ne (toggleAcc_le m e N le_rfl) hd
          have hle1 : toggleAcc m e N le_rfl + 1 ≤ T := hlt
          have hpow : r ^ T ≤ r ^ (toggleAcc m e N le_rfl + 1) :=
            pow_le_pow_of_le_one hr0.le hr1.le hle1
          have hpow' : r ^ T * r⁻¹ ≤ r ^ (toggleAcc m e N le_rfl) := by
            rw [pow_succ] at hpow
            exact (mul_inv_le_iff₀ hr0).mpr hpow
          have hW := toggleWeight_ge_one hα T m N (toggleAcc m e N le_rfl)
          have hra : 0 ≤ r ^ (toggleAcc m e N le_rfl) := pow_nonneg hr0.le _
          nlinarith
      have hmarkov : (r ^ T * (r⁻¹ - 1)) *
          distExpect (ProbDist.uniform : ProbDist (Fin T → Bool)) (fun m =>
            maskExpect ε hε.le hε'.le (fun e : Fin N → Bool =>
              if toggleAcc m e N le_rfl = T then 0 else 1)) ≤
          α⁻¹ ^ N * α ^ 3 := by
        rw [← distExpect_const_mul]
        calc _ = distExpect (ProbDist.uniform : ProbDist (Fin T → Bool)) (fun m =>
              maskExpect ε hε.le hε'.le (fun e : Fin N → Bool =>
                (r ^ T * (r⁻¹ - 1)) * (if toggleAcc m e N le_rfl = T then 0 else 1))) := by
              congr 1; funext m; exact (maskExpect_const_mul _ _).symm
          _ ≤ distExpect (ProbDist.uniform : ProbDist (Fin T → Bool)) (fun m =>
              maskExpect ε hε.le hε'.le (fun e : Fin N → Bool =>
                r ^ (toggleAcc m e N le_rfl) * toggleWeight α T m N (toggleAcc m e N le_rfl) - r ^ T)) :=
              distExpect_mono _ fun m => maskExpect_mono fun e => hpw m e
          _ ≤ α⁻¹ ^ N * α ^ 3 := toggle_mgf_bound hε.le hε'.le hα hr0 hr1.le hcontr T N
      have hdiv := (le_div_iff₀' hgap).mpr hmarkov
      refine hdiv.trans_eq ?_
      have hα_pow : α⁻¹ ^ N = Real.exp (-s * (N : ℝ)) := by
        dsimp [α]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
      have hr_pow : r ^ T = Real.exp (-s * ((T : ℝ) / R₀)) := by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hα_pow, hr_pow]
      have hexp_div : Real.exp (-s * (N : ℝ)) / Real.exp (-s * ((T : ℝ) / R₀)) =
          Real.exp (-s * ((N : ℝ) - (T : ℝ) / R₀)) := by
        rw [← Real.exp_sub]; congr 1; ring
      have hrew : Real.exp (-s * (N : ℝ)) * α ^ 3 / (Real.exp (-s * ((T : ℝ) / R₀)) * (r⁻¹ - 1)) =
          (α ^ 3 / (r⁻¹ - 1)) * (Real.exp (-s * (N : ℝ)) / Real.exp (-s * ((T : ℝ) / R₀))) := by
        field_simp [(Real.exp_pos (-s * ((T : ℝ) / R₀))).ne', hr_inv.ne']
      rw [hrew, hexp_div]
    exact hoeffding_mask_derandomization hε.le hε' hR0_pos hR1 (fun T => T)
      (fun T => altSchedule (Nat.floor ((T : ℝ) / R)))
      (fun T K => twoPhaseStrategy T (Nat.floor ((T : ℝ) / R)) K)
      (fun _ _ => rfl)
      f
      (fun T z K => maskExpect_mono (fun _ => by split_ifs <;> norm_num) |>.trans_eq' (maskExpect_const 0) |> fun h => h)
      (fun T z K => (maskExpect_mono (fun _ => by split_ifs <;> norm_num)).trans_eq (maskExpect_const 1))
      (fun T K x y => maskExpect_mono fun e => by
        by_cases hd : toggleAcc (fun i => xor ((treeProtocol T).transcript x y i) (K i)) e
            (Nat.floor ((T : ℝ) / R)) le_rfl = T
        · rw [twoPhase_outputs_of_acc K x y e hd]; simp [hd]
        · simp only [hd, ↓reduceIte]; split_ifs <;> norm_num)
      δ hδ_tend hmean R' ⟨hR'0, hR'ltR⟩
  -- Conclude `(1 - ε) / (2 * (1 + ε)) ≤ privateCapacity ε` via `le_csSup`
  have hbdd : BddAbove (insert 0 {R | PrivateAchievable ε hε.le hε'.le R}) :=
    ⟨1, by rintro r (rfl | hr); exact zero_le_one; exact hr.1.2⟩
  apply le_of_forall_pos_lt_add
  intro η hη
  let R' := max ((1 - ε) / (2 * (1 + ε)) - η / 2) ((1 - ε) / (4 * (1 + ε)))
  have hR'0 : 0 < R' := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) (le_max_right _ _)
  have hR'lt : R' < (1 - ε) / (2 * (1 + ε)) := by
    apply max_lt (by linarith)
    have h1 : (1 - ε) / (4 * (1 + ε)) = ((1 - ε) / (2 * (1 + ε))) / 2 := by
      have hpos : (1 : ℝ) + ε ≠ 0 := by linarith
      field_simp [hpos]; ring
    linarith
  have hle : R' ≤ privateCapacity ε hε.le hε'.le :=
    le_csSup hbdd (Set.mem_insert_of_mem _ (hach R' ⟨hR'0, hR'lt⟩))
  have hmax : (1 - ε) / (2 * (1 + ε)) - η / 2 ≤ R' := le_max_left _ _
  linarith

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
