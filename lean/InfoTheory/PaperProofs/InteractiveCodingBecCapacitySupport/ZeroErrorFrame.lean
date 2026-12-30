import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Lemma 10 (`lem:zero-error-frame`): Zero-Error Frame Invariant for Theorem 4 -/

/-- Operating mode of a party in the Zero-Error Frame Protocol (Data Phase of Theorem 4). -/
inductive FrameMode where
  | normal
  | recInit (tEr : ℕ) (monOnes : ℕ)
  | recReply (tEr : ℕ)
  | abort
  deriving DecidableEq, Repr

/-- Classification of a party's own transmitted slot for exact rewind during `recReply`. -/
inductive FrameSlotKind where
  | data (bit : Bool)
  | stuffedZero
  | pairedSkip
  deriving DecidableEq, Repr

/-- Per-slot snapshot saved by a party before its own transmit turn. -/
structure FrameSnapshot where
  tau : List Bool
  kind : FrameSlotKind
  deriving DecidableEq

/-- Full state of one party during the `2F`-slot Data Phase. -/
structure FramePartyState where
  mode : FrameMode
  tau : List Bool
  own : ℕ
  opp : ℕ
  pairedSkipPending : Bool
  expectOppSkip : Bool
  /-- Saved snapshot before each slot `t` (only populated on own transmit turns). -/
  snaps : ℕ → FrameSnapshot
  /-- Saved listener classification of an erased slot `tEr` (`none` = data, `some true` = stuffed `0`,
  `some false` = paired skip), captured upon entering `recInit tEr 0`. -/
  erasedWasStuffed : Bool
  erasedWasSkip : Bool

def FramePartyState.init (tau0 : List Bool) : FramePartyState where
  mode := .normal
  tau := tau0
  own := 0
  opp := 0
  pairedSkipPending := false
  expectOppSkip := false
  snaps := fun _ => ⟨tau0, .pairedSkip⟩
  erasedWasStuffed := false
  erasedWasSkip := false

/-- Bit transmitted by party `P` at its own transmit turn `t` (with `t % 2 = party`). -/
def FramePartyState.txBit (L : ℕ) (K : ℕ → Bool) (eval : List Bool → Bool)
    (st : FramePartyState) (t : ℕ) : Bool :=
  match st.mode with
  | .normal =>
    if st.pairedSkipPending then false
    else if st.own = L - 1 then false
    else xor (eval st.tau) (K st.tau.length)
  | .recInit tEr _ =>
    if t ≤ tEr + 2 * L + 1 then true else false
  | .recReply tEr =>
    if t = tEr + 2 * L + 4 then false
    else if t = tEr + 2 * L + 6 then
      let snap := st.snaps tEr
      match snap.kind with
      | .data b => xor b (K snap.tau.length)
      | .stuffedZero => false
      | .pairedSkip => false
    else false
  | .abort => true

/-- State update for party `P` on its own transmit turn `t`. -/
def FramePartyState.stepTx (L : ℕ) (K : ℕ → Bool) (eval : List Bool → Bool)
    (st : FramePartyState) (t : ℕ) : FramePartyState :=
  match st.mode with
  | .normal =>
    if st.pairedSkipPending then
      let snap : FrameSnapshot := ⟨st.tau, .pairedSkip⟩
      { st with
        own := 0
        pairedSkipPending := false
        snaps := Function.update st.snaps t snap }
    else if st.own = L - 1 then
      let snap : FrameSnapshot := ⟨st.tau, .stuffedZero⟩
      { st with
        own := 0
        expectOppSkip := true
        snaps := Function.update st.snaps t snap }
    else
      let b := eval st.tau
      let c := xor b (K st.tau.length)
      let snap : FrameSnapshot := ⟨st.tau, .data b⟩
      { st with
        tau := st.tau ++ [b]
        own := if c then st.own + 1 else 0
        snaps := Function.update st.snaps t snap }
  | .recInit _ _ => st
  | .recReply tEr =>
    if t = tEr + 2 * L + 6 then
      let snap := st.snaps tEr
      match snap.kind with
      | .data b =>
        { st with
          mode := .normal
          tau := snap.tau ++ [b]
          own := 0
          opp := 0
          pairedSkipPending := false
          expectOppSkip := false }
      | .stuffedZero =>
        { st with
          mode := .normal
          tau := snap.tau
          own := 0
          opp := 0
          pairedSkipPending := false
          expectOppSkip := true }
      | .pairedSkip =>
        { st with
          mode := .normal
          tau := snap.tau
          own := 0
          opp := 0
          pairedSkipPending := false
          expectOppSkip := false }
    else st
  | .abort => st

/-- State update for party `P` on its receive turn `t` given `obs : Option Bool`. -/
def FramePartyState.stepRx (L F : ℕ) (K : ℕ → Bool)
    (st : FramePartyState) (t : ℕ) (obs : Option Bool) : FramePartyState :=
  match st.mode with
  | .normal =>
    match obs with
    | none =>
      if t + 2 * L + 6 ≥ 2 * F then
        { st with mode := .abort }
      else
        { st with
          mode := .recInit t 0
          erasedWasSkip := st.expectOppSkip
          erasedWasStuffed := !st.expectOppSkip && (st.opp == L - 1) }
    | some true =>
      let opp' := st.opp + 1
      let tau' := if !st.expectOppSkip && opp' ≤ L - 1 then
          st.tau ++ [xor true (K st.tau.length)]
        else st.tau
      { st with opp := opp', expectOppSkip := false, tau := tau' }
    | some false =>
      if st.opp = L then
        { st with mode := .abort }
      else if st.opp ≥ L + 1 then
        let tEr := t - 2 * (L + 1) - 1
        let snap := st.snaps tEr
        { st with
          mode := .recReply tEr
          tau := snap.tau
          own := 0
          opp := 0
          pairedSkipPending := false
          expectOppSkip := false }
      else if st.expectOppSkip then
        { st with opp := 0, expectOppSkip := false }
      else if st.opp = L - 1 then
        { st with opp := 0, pairedSkipPending := true }
      else
        { st with opp := 0, tau := st.tau ++ [xor false (K st.tau.length)] }
  | .recInit tEr mon =>
    if t ≤ tEr + 2 * L + 2 then
      match obs with
      | none => { st with mode := .abort }
      | some true =>
        if mon + 1 ≥ L then { st with mode := .abort }
        else { st with mode := .recInit tEr (mon + 1) }
      | some false => { st with mode := .recInit tEr 0 }
    else if t = tEr + 2 * L + 4 then
      match obs with
      | some false => st
      | _ => { st with mode := .abort }
    else if t = tEr + 2 * L + 6 then
      match obs with
      | none => { st with mode := .abort }
      | some v =>
        if st.erasedWasSkip then
          { st with
            mode := .normal
            own := 0
            opp := 0
            pairedSkipPending := false
            expectOppSkip := false }
        else if st.erasedWasStuffed then
          { st with
            mode := .normal
            own := 0
            opp := 0
            pairedSkipPending := true
            expectOppSkip := false }
        else
          { st with
            mode := .normal
            tau := st.tau ++ [xor v (K st.tau.length)]
            own := 0
            opp := 0
            pairedSkipPending := false
            expectOppSkip := false }
    else { st with mode := .abort }
  | .recReply tEr =>
    if t = tEr + 2 * L + 5 then
      match obs with
      | some false => st
      | _ => { st with mode := .abort }
    else { st with mode := .abort }
  | .abort => st

/-- Joint step of Alice (even slots) and Bob (odd slots) at slot `t` with erasure indicator `er`. -/
def frameJointStep (L F : ℕ) (K : ℕ → Bool) (evalA evalB : List Bool → Bool)
    (st : FramePartyState × FramePartyState) (t : ℕ) (er : Bool) :
    FramePartyState × FramePartyState :=
  if t % 2 = 0 then
    (st.1.stepTx L K evalA t,
      st.2.stepRx L F K t (if er then none else some (st.1.txBit L K evalA t)))
  else
    (st.1.stepRx L F K t (if er then none else some (st.2.txBit L K evalB t)),
      st.2.stepTx L K evalB t)

/-- Run the joint Data Phase from slot `t0` for `len` slots under erasure pattern `e : ℕ → Bool`. -/
def frameRunFrom (L F : ℕ) (K : ℕ → Bool) (evalA evalB : List Bool → Bool)
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t0 : ℕ) :
    ℕ → FramePartyState × FramePartyState
  | 0 => st
  | len + 1 =>
    let st' := frameJointStep L F K evalA evalB st t0 (e t0)
    frameRunFrom L F K evalA evalB e st' (t0 + 1) len

/-- Final candidate output of a party at the end of the Data Phase (`2F` slots):
`ok := (mode == normal)`, and if `tau.length` is odd, drop the final bit to restore even length. -/
def frameOutput (st : FramePartyState) : Bool × List Bool :=
  let ok := decide (st.mode = .normal)
  let cand := if st.tau.length % 2 = 1 then st.tau.dropLast else st.tau
  (ok, cand)

/-- Synchronized `NORMAL` invariant at slot `t0` relative to target transcript `z : List Bool`. -/
def FrameSyncAt (L : ℕ) (z : List Bool) (stA stB : FramePartyState) (t0 : ℕ) : Prop :=
  stA.mode = .normal ∧ stB.mode = .normal ∧
  stA.tau = stB.tau ∧
  stA.tau <+: z ∧
  stA.own < L ∧ stB.own < L ∧
  stA.own = stB.opp ∧ stB.own = stA.opp ∧
  stA.pairedSkipPending = stB.expectOppSkip ∧
  stB.pairedSkipPending = stA.expectOppSkip ∧
  ¬ (stA.pairedSkipPending = true ∧ stB.pairedSkipPending = true) ∧
  (if stA.pairedSkipPending || stB.pairedSkipPending then
    stA.tau.length % 2 ≠ t0 % 2
  else
    stA.tau.length % 2 = t0 % 2) ∧
  (stA.pairedSkipPending = true → t0 % 2 = 0) ∧
  (stB.pairedSkipPending = true → t0 % 2 = 1)

/-- `evalA` and `evalB` match the alternating protocol transcript `z` on all prefixes. -/
def EvalsMatchTranscript (z : List Bool) (evalA evalB : List Bool → Bool) : Prop :=
  ∀ (pref : List Bool), pref <+: z →
    ∀ h : pref.length < z.length,
      (pref.length % 2 = 0 → evalA pref = z[pref.length]'h) ∧
      (pref.length % 2 = 1 → evalB pref = z[pref.length]'h)

/-- Count of erasures in `[t0, t0 + len)`. -/
def erasureCount (e : ℕ → Bool) (t0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (if e t0 then 1 else 0) + erasureCount e (t0 + 1) len

/-- Count of synchronized NORMAL-mode bit-stuffings on an erasure-free segment `[t0, t0 + len)`. -/
def frameStuffCount (L F : ℕ) (K : ℕ → Bool) (evalA evalB : List Bool → Bool)
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 =>
    let isStuff :=
      if t0 % 2 = 0 then
        st.1.mode = .normal ∧ !st.1.pairedSkipPending ∧ st.1.own = L - 1
      else
        st.2.mode = .normal ∧ !st.2.pairedSkipPending ∧ st.2.own = L - 1
    let st' := frameJointStep L F K evalA evalB st t0 (e t0)
    (if isStuff then 1 else 0) + frameStuffCount L F K evalA evalB e st' (t0 + 1) len

/-- A party in `abort` mode stays in `abort` mode forever. -/
private theorem abort_sticky_tx (L : ℕ) (K : ℕ → Bool) (eval : List Bool → Bool)
    (st : FramePartyState) (t : ℕ) (h : st.mode = .abort) :
    (st.stepTx L K eval t).mode = .abort := by
  simp [FramePartyState.stepTx, h]

private theorem abort_sticky_rx (L F : ℕ) (K : ℕ → Bool)
    (st : FramePartyState) (t : ℕ) (obs : Option Bool) (h : st.mode = .abort) :
    (st.stepRx L F K t obs).mode = .abort := by
  simp [FramePartyState.stepRx, h]

private theorem abort_sticky_run (L F : ℕ) (K : ℕ → Bool) (evalA evalB : List Bool → Bool)
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t0 len : ℕ)
    (h : st.1.mode = .abort ∨ st.2.mode = .abort) :
    (frameRunFrom L F K evalA evalB e st t0 len).1.mode = .abort ∨
    (frameRunFrom L F K evalA evalB e st t0 len).2.mode = .abort := by
  induction len generalizing st t0 with
  | zero => exact h
  | succ len ih =>
    apply ih
    unfold frameJointStep
    by_cases hte : t0 % 2 = 0
    · simp only [hte, ↓reduceIte]
      rcases h with hA | hB
      · exact Or.inl (abort_sticky_tx L K evalA st.1 t0 hA)
      · exact Or.inr (abort_sticky_rx L F K st.2 t0 _ hB)
    · simp only [hte, ↓reduceIte]
      rcases h with hA | hB
      · exact Or.inl (abort_sticky_rx L F K st.1 t0 _ hA)
      · exact Or.inr (abort_sticky_tx L K evalB st.2 t0 hB)

/-- Initial synchronized state at slot `0` with even-length `tau0 <+: z`. -/
theorem frameSync_init {L : ℕ} (hL : 2 ≤ L) {z tau0 : List Bool}
    (heven : Even tau0.length) (hpref : tau0 <+: z) :
    FrameSyncAt L z (FramePartyState.init tau0) (FramePartyState.init tau0) 0 := by
  obtain ⟨k, hk⟩ := heven
  simp only [FrameSyncAt, FramePartyState.init, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_mod, and_self, true_and, hpref, hk]
  refine ⟨by omega, by omega, by simp, by omega, by simp, by simp⟩

/-- Additive splitting of `frameRunFrom`. -/
theorem frameRunFrom_add (L F : ℕ) (K : ℕ → Bool) (evalA evalB : List Bool → Bool)
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t0 m n : ℕ) :
    frameRunFrom L F K evalA evalB e st t0 (m + n) =
      frameRunFrom L F K evalA evalB e (frameRunFrom L F K evalA evalB e st t0 m) (t0 + m) n := by
  induction m generalizing st t0 with
  | zero => simp [frameRunFrom]
  | succ m ih =>
    have hadd : t0 + 1 + m = t0 + (m + 1) := by omega
    rw [Nat.succ_add, frameRunFrom, frameRunFrom, ih, hadd]

/-- Additive splitting of `erasureCount`. -/
theorem erasureCount_add (e : ℕ → Bool) (t0 m n : ℕ) :
    erasureCount e t0 (m + n) = erasureCount e t0 m + erasureCount e (t0 + m) n := by
  induction m generalizing t0 with
  | zero => simp [erasureCount]
  | succ m ih =>
    have hadd : t0 + 1 + m = t0 + (m + 1) := by omega
    rw [Nat.succ_add, erasureCount, erasureCount, ih, hadd, Nat.add_assoc]

/-- Additive splitting of `frameStuffCount`. -/
theorem frameStuffCount_add (L F : ℕ) (K : ℕ → Bool) (evalA evalB : List Bool → Bool)
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t0 m n : ℕ) :
    frameStuffCount L F K evalA evalB e st t0 (m + n) =
      frameStuffCount L F K evalA evalB e st t0 m +
      frameStuffCount L F K evalA evalB e (frameRunFrom L F K evalA evalB e st t0 m) (t0 + m) n := by
  induction m generalizing st t0 with
  | zero => simp [frameStuffCount, frameRunFrom]
  | succ m ih =>
    have hadd : t0 + 1 + m = t0 + (m + 1) := by omega
    rw [Nat.succ_add, frameStuffCount, frameStuffCount, frameRunFrom, ih, hadd, Nat.add_assoc]

/-- Potential `Ψ(st) = |τ| - (if any skip pending then 1 else 0)` for exact accounting. -/
private def framePotential (st : FramePartyState × FramePartyState) : ℕ :=
  st.1.tau.length - (if st.1.pairedSkipPending || st.2.pairedSkipPending then 1 else 0)

/-- Single erasure-free synchronized step preserves `FrameSyncAt` and advances
`framePotential + 2 * stuff` by `+1` (provided `tau.length < z.length` or padded). -/
theorem frameJointStep_sync_no_erasure {L F : ℕ} (hL : 2 ≤ L)
    (K : ℕ → Bool) {z : List Bool} {evalA evalB : List Bool → Bool}
    (heval : EvalsMatchTranscript z evalA evalB)
    (st : FramePartyState × FramePartyState) (t : ℕ)
    (hsync : FrameSyncAt L z st.1 st.2 t)
    (hlen : st.1.tau.length < z.length) :
    let st' := frameJointStep L F K evalA evalB st t false
    let isStuff :=
      if t % 2 = 0 then
        st.1.mode = .normal ∧ !st.1.pairedSkipPending ∧ st.1.own = L - 1
      else
        st.2.mode = .normal ∧ !st.2.pairedSkipPending ∧ st.2.own = L - 1
    FrameSyncAt L z st'.1 st'.2 (t + 1) ∧
    st.1.tau <+: st'.1.tau ∧
    st'.1.tau.length ≤ st.1.tau.length + 1 ∧
    st'.1.tau.length + 2 * (if isStuff then 1 else 0) +
      (if st.1.pairedSkipPending || st.2.pairedSkipPending then 1 else 0) =
      st.1.tau.length + 1 + (if st'.1.pairedSkipPending || st'.2.pairedSkipPending then 1 else 0) := by
  obtain ⟨hmA, hmB, htau, hpref, hownA, hownB, hAoB, hBoA, hspA, hspB, hnotBoth, hpar, hparA, hparB⟩ := hsync
  dsimp only
  unfold frameJointStep
  by_cases hte : t % 2 = 0
  · -- Alice speaks at even slot `t`
    simp only [hte, ↓reduceIte, Bool.false_eq_true]
    have hspB_f : st.2.pairedSkipPending = false := by
      cases h : st.2.pairedSkipPending
      · rfl
      · exfalso; have := hparB h; omega
    have hexpA_f : st.1.expectOppSkip = false := by rw [← hspB, hspB_f]
    by_cases hskip : st.1.pairedSkipPending = true
    · -- Paired skip by Alice
      have hexpB : st.2.expectOppSkip = true := by rw [← hspA, hskip]
      have htx : st.1.txBit L K evalA t = false := by simp [FramePartyState.txBit, hmA, hskip]
      rw [htx]
      simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip, hexpB, ↓reduceIte,
        Bool.not_true, false_and, and_false, hspB_f, Bool.true_or, Bool.false_or]
      have hopp_lt : st.2.opp < L := by omega
      have hneL : ¬ (st.2.opp = L) := by omega
      have hnge : ¬ (st.2.opp ≥ L + 1) := by omega
      simp only [hneL, hnge, ↓reduceIte]
      unfold FrameSyncAt; dsimp only
      refine ⟨⟨rfl, rfl, htau, hpref, by omega, hownB, rfl, hBoA, rfl, hspB_f ▸ hspB, by simp, ?_, by simp, by simp⟩,
        List.prefix_refl _, by omega, ?_⟩
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        simp only [hskip, Bool.true_or, ↓reduceIte] at hpar
        omega
      · simp only [Bool.false_or, Bool.false_eq_true, true_and, false_and, and_false, ↓reduceIte]
    · have hskip_f : st.1.pairedSkipPending = false := by cases h : st.1.pairedSkipPending <;> simp_all
      have hexpB_f : st.2.expectOppSkip = false := by rw [← hspA, hskip_f]
      by_cases hst : st.1.own = L - 1
      · -- Stuffed `0` by Alice
        have hoppB : st.2.opp = L - 1 := by omega
        have htx : st.1.txBit L K evalA t = false := by simp [FramePartyState.txBit, hmA, hskip_f, hst]
        rw [htx]
        simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpB_f,
          hoppB, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_self, hspB_f, Bool.false_or]
        have hneL : ¬ (L - 1 = L) := by omega
        have hnge : ¬ (L - 1 ≥ L + 1) := by omega
        simp only [hneL, hnge, ↓reduceIte]
        unfold FrameSyncAt; dsimp only
        refine ⟨⟨rfl, rfl, htau, hpref, by omega, hownB, rfl, hBoA, rfl, rfl, by simp, ?_, by simp, fun _ => by omega⟩,
          List.prefix_refl _, by omega, ?_⟩
        · simp only [Bool.or_true, ↓reduceIte]
          simp only [hskip_f, hspB_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpar
          omega
        · simp only [Bool.false_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      · -- Data bit by Alice
        have hoppB_ne : st.2.opp ≠ L - 1 := by omega
        have hoppB_lt : st.2.opp < L - 1 := by omega
        have hneL : ¬ (st.2.opp = L) := by omega
        have hnge : ¬ (st.2.opp ≥ L + 1) := by omega
        have hpar_eq : st.1.tau.length % 2 = 0 := by
          simp only [hskip_f, hspB_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hte] at hpar
          exact hpar
        have heval_eq : evalA st.1.tau = z[st.1.tau.length]'hlen :=
          (heval st.1.tau hpref hlen).1 hpar_eq
        have hpref_ext : st.1.tau ++ [evalA st.1.tau] <+: z := by
          rw [heval_eq]
          obtain ⟨suf, hsuf⟩ := hpref
          cases suf with
          | nil => exfalso; rw [List.append_nil] at hsuf; subst hsuf; omega
          | cons hd tl =>
            refine ⟨tl, ?_⟩
            have hhd : z[st.1.tau.length]'hlen = hd := by
              have h1 : (st.1.tau ++ hd :: tl)[st.1.tau.length]'(by rw [hsuf]; exact hlen) = hd := by
                simp
              simpa [hsuf] using h1
            rw [hhd, List.append_assoc, List.singleton_append, hsuf]
        set b := evalA st.1.tau
        set c := xor b (K st.1.tau.length)
        have htx : st.1.txBit L K evalA t = c := by
          simp [FramePartyState.txBit, hmA, hskip_f, hst, b, c]
        rw [htx]
        have hxor_c : xor c (K st.1.tau.length) = b := by
          dsimp only [c]; cases b <;> cases K st.1.tau.length <;> rfl
        cases hc : c
        · -- `c = false`
          simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpB_f,
            hneL, hnge, hoppB_ne, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_false,
            hspB_f, Bool.false_or, ← htau, b, c, hc]
          have hxor_f : xor false (K st.1.tau.length) = b := by rw [← hc]; exact hxor_c
          rw [hxor_f]
          unfold FrameSyncAt; dsimp only
          refine ⟨⟨rfl, rfl, rfl, hpref_ext, by omega, hownB, rfl, hBoA, by simpa [hskip_f] using hexpB_f.symm, by simpa [hspB_f] using hexpA_f.symm, by simp, ?_, by simp, by simp⟩,
            List.prefix_append _ _, by simp, by simp⟩
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
          omega
        · -- `c = true`
          simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpB_f,
            Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_false, hspB_f, Bool.false_or,
            ← htau, b, c, hc]
          have hle_opp : st.2.opp + 1 ≤ L - 1 := by omega
          have hxor_t : xor true (K st.1.tau.length) = b := by rw [← hc]; exact hxor_c
          simp only [hle_opp, ↓reduceIte, hxor_t]
          unfold FrameSyncAt; dsimp only
          refine ⟨⟨rfl, rfl, rfl, hpref_ext, by omega, hownB, by omega, hBoA, by simp [hskip_f, hexpB_f], hspB_f ▸ hspB, by simp, ?_, by simp, by simp⟩,
            List.prefix_append _ _, by simp, by simp⟩
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
          omega
  · -- Bob speaks at odd slot `t` (completely symmetric!)
    have hto : t % 2 = 1 := by omega
    simp only [hte, ↓reduceIte, Bool.false_eq_true]
    have hspA_f : st.1.pairedSkipPending = false := by
      cases h : st.1.pairedSkipPending
      · rfl
      · exfalso; have := hparA h; omega
    have hexpB_f : st.2.expectOppSkip = false := by rw [← hspA, hspA_f]
    by_cases hskip : st.2.pairedSkipPending = true
    · have hexpA : st.1.expectOppSkip = true := by rw [← hspB, hskip]
      have htx : st.2.txBit L K evalB t = false := by simp [FramePartyState.txBit, hmB, hskip]
      rw [htx]
      simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip, hexpA, ↓reduceIte,
        Bool.not_true, false_and, and_false, hspA_f, Bool.or_true, Bool.false_or]
      have hneL : ¬ (st.1.opp = L) := by omega
      have hnge : ¬ (st.1.opp ≥ L + 1) := by omega
      simp only [hneL, hnge, ↓reduceIte]
      unfold FrameSyncAt; dsimp only
      refine ⟨⟨rfl, rfl, htau, hpref, hownA, by omega, hAoB, rfl, hspA_f ▸ hspA, rfl, by simp, ?_, by simp, by simp⟩,
        List.prefix_refl _, by omega, ?_⟩
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        simp only [hskip, Bool.or_true, ↓reduceIte] at hpar
        omega
      · simp only [Bool.false_or, Bool.false_eq_true, true_and, false_and, and_false, ↓reduceIte]
    · have hskip_f : st.2.pairedSkipPending = false := by cases h : st.2.pairedSkipPending <;> simp_all
      have hexpA_f : st.1.expectOppSkip = false := by rw [← hspB, hskip_f]
      by_cases hst : st.2.own = L - 1
      · have hoppA : st.1.opp = L - 1 := by omega
        have htx : st.2.txBit L K evalB t = false := by simp [FramePartyState.txBit, hmB, hskip_f, hst]
        rw [htx]
        simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpA_f,
          hoppA, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_self, hspA_f, Bool.false_or]
        have hneL : ¬ (L - 1 = L) := by omega
        have hnge : ¬ (L - 1 ≥ L + 1) := by omega
        simp only [hneL, hnge, ↓reduceIte]
        unfold FrameSyncAt; dsimp only
        refine ⟨⟨rfl, rfl, htau, hpref, hownA, by omega, hAoB, rfl, rfl, rfl, by simp, ?_, fun _ => by omega, by simp⟩,
          List.prefix_refl _, by omega, ?_⟩
        · simp only [Bool.true_or, ↓reduceIte]
          simp only [hskip_f, hspA_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpar
          omega
        · simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      · have hoppA_ne : st.1.opp ≠ L - 1 := by omega
        have hoppA_lt : st.1.opp < L - 1 := by omega
        have hneL : ¬ (st.1.opp = L) := by omega
        have hnge : ¬ (st.1.opp ≥ L + 1) := by omega
        have hpar_eq : st.1.tau.length % 2 = 1 := by
          simp only [hskip_f, hspA_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hto] at hpar
          exact hpar
        have heval_eq : evalB st.1.tau = z[st.1.tau.length]'hlen :=
          (heval st.1.tau hpref hlen).2 hpar_eq
        have hpref_ext : st.1.tau ++ [evalB st.1.tau] <+: z := by
          rw [heval_eq]
          obtain ⟨suf, hsuf⟩ := hpref
          cases suf with
          | nil => exfalso; rw [List.append_nil] at hsuf; subst hsuf; omega
          | cons hd tl =>
            refine ⟨tl, ?_⟩
            have hhd : z[st.1.tau.length]'hlen = hd := by
              have h1 : (st.1.tau ++ hd :: tl)[st.1.tau.length]'(by rw [hsuf]; exact hlen) = hd := by simp
              simpa [hsuf] using h1
            rw [hhd, List.append_assoc, List.singleton_append, hsuf]
        set b := evalB st.1.tau
        set c := xor b (K st.1.tau.length)
        have htx : st.2.txBit L K evalB t = c := by
          simp [FramePartyState.txBit, hmB, hskip_f, hst, ← htau, b, c]
        rw [htx]
        have hxor_c : xor c (K st.1.tau.length) = b := by
          dsimp only [c]; cases b <;> cases K st.1.tau.length <;> rfl
        cases hc : c
        · simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpA_f,
            hneL, hnge, hoppA_ne, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_false,
            hspA_f, Bool.false_or, ← htau, b, c, hc]
          have hxor_f : xor false (K st.1.tau.length) = b := by rw [← hc]; exact hxor_c
          rw [hxor_f]
          unfold FrameSyncAt; dsimp only
          refine ⟨⟨rfl, rfl, rfl, hpref_ext, hownA, by omega, hAoB, rfl, by simpa [hspA_f] using hexpB_f.symm, by simpa [hskip_f] using hexpA_f.symm, by simp, ?_, by simp, by simp⟩,
            List.prefix_append _ _, by simp, by simp⟩
          simp only [hskip_f, hspA_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hto] at hpar
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
          omega
        · simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpA_f,
            Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_false, hspA_f, Bool.false_or,
            ← htau, b, c, hc]
          have hle_opp : st.1.opp + 1 ≤ L - 1 := by omega
          have hxor_t : xor true (K st.1.tau.length) = b := by rw [← hc]; exact hxor_c
          simp only [hle_opp, ↓reduceIte, hxor_t]
          unfold FrameSyncAt; dsimp only
          refine ⟨⟨rfl, rfl, rfl, hpref_ext, hownA, by omega, hAoB, by omega, hspA_f ▸ hspA, by simp [hskip_f, hexpA_f], by simp, ?_, by simp, by simp⟩,
            List.prefix_append _ _, by simp, by simp⟩
          simp only [hskip_f, hspA_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hto] at hpar
          simp only [Bool.false_or, Bool.false_eq_true, Bool.true_and, decide_true, ↓reduceIte,
            List.length_append, List.length_singleton]
          have : (t + 1) % 2 = 0 := by omega
          omega

/-- Multi-step erasure-free synchronized run. -/
private theorem frameRunFrom_sync_no_erasure {L F : ℕ} (hL : 2 ≤ L)
    (K : ℕ → Bool) {z : List Bool} {evalA evalB : List Bool → Bool}
    (heval : EvalsMatchTranscript z evalA evalB)
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t0 len : ℕ)
    (hsync : FrameSyncAt L z st.1 st.2 t0)
    (hlen : st.1.tau.length + len ≤ z.length)
    (hnoer : ∀ j < len, e (t0 + j) = false) :
    let st' := frameRunFrom L F K evalA evalB e st t0 len
    FrameSyncAt L z st'.1 st'.2 (t0 + len) ∧
    st.1.tau <+: st'.1.tau ∧
    st'.1.tau.length + 2 * frameStuffCount L F K evalA evalB e st t0 len +
      (if st.1.pairedSkipPending || st.2.pairedSkipPending then 1 else 0) =
      st.1.tau.length + len + (if st'.1.pairedSkipPending || st'.2.pairedSkipPending then 1 else 0) := by
  induction len generalizing st t0 with
  | zero =>
    simp only [frameRunFrom, frameStuffCount, add_zero, mul_zero]
    exact ⟨hsync, List.prefix_refl _, rfl⟩
  | succ len ih =>
    have he0 : e t0 = false := by simpa using hnoer 0 (Nat.zero_lt_succ len)
    have hlt : st.1.tau.length < z.length := by omega
    have hstep := frameJointStep_sync_no_erasure (F := F) hL K heval st t0 hsync hlt
    obtain ⟨hsync1, hpref1, hlen_step, hacc1⟩ := hstep
    have hlen1 : (frameJointStep L F K evalA evalB st t0 false).1.tau.length + len ≤ z.length := by omega
    have hnoer1 : ∀ j < len, e (t0 + 1 + j) = false := by
      intro j hj; have := hnoer (j + 1) (by omega); convert this using 2; omega
    obtain ⟨hsync2, hpref2, hacc2⟩ := ih _ (t0 + 1) hsync1 hlen1 hnoer1
    simp only [frameRunFrom, frameStuffCount, he0]
    refine ⟨by convert hsync2 using 1; omega, hpref1.trans hpref2, by omega⟩

/-- On a `stepTx` in `normal` mode, `snaps tEr` is preserved for `t ≠ tEr`, `mode` stays `normal`,
`own < L`, and if `txBit = false` then `own' = 0`, else `own' = own + 1`. -/
private theorem normal_stepTx_props {L : ℕ} (hL : 2 ≤ L) (K : ℕ → Bool) (eval : List Bool → Bool)
    (st : FramePartyState) (t tEr : ℕ) (hmode : st.mode = .normal) (hown : st.own < L) (hne : t ≠ tEr) :
    let st' := st.stepTx L K eval t
    st'.mode = .normal ∧
    st'.own < L ∧
    st'.snaps tEr = st.snaps tEr ∧
    (st.txBit L K eval t = false → st'.own = 0) ∧
    (st.txBit L K eval t = true → st'.own = st.own + 1) := by
  dsimp only
  simp only [FramePartyState.stepTx, FramePartyState.txBit, hmode]
  by_cases hskip : st.pairedSkipPending = true
  · simp [hskip, Function.update_of_ne hne.symm]; omega
  · have hskip_f : st.pairedSkipPending = false := by cases h : st.pairedSkipPending <;> simp_all
    by_cases hst : st.own = L - 1
    · simp [hskip_f, hst, Function.update_of_ne hne.symm]; omega
    · simp only [hskip_f, hst, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hne.symm]
      cases hc : xor (eval st.tau) (K st.tau.length) <;> simp <;> omega

/-- On a `stepRx` in `normal` mode receiving `some true`, `mode` stays `normal`, `opp` increments by `1`,
and `own`, `snaps` are unchanged. -/
private theorem normal_stepRx_true (L F : ℕ) (K : ℕ → Bool) (st : FramePartyState) (t : ℕ)
    (hmode : st.mode = .normal) :
    let st' := st.stepRx L F K t (some true)
    st'.mode = .normal ∧ st'.opp = st.opp + 1 ∧ st'.own = st.own ∧ st'.snaps = st.snaps := by
  simp [FramePartyState.stepRx, hmode]

/-- While in `recInit tEr mon` (or `abort`), a party transmits `true` on every own slot `t ≤ tEr + 2*L + 1`. -/
private theorem recInit_or_abort_tx_true (L : ℕ) (K : ℕ → Bool) (eval : List Bool → Bool)
    (st : FramePartyState) (tEr t : ℕ) (ht : t ≤ tEr + 2 * L + 1)
    (hmode : (∃ mon, st.mode = .recInit tEr mon) ∨ st.mode = .abort) :
    st.txBit L K eval t = true := by
  rcases hmode with ⟨mon, hm⟩ | hm
  · simp [FramePartyState.txBit, hm, ht]
  · simp [FramePartyState.txBit, hm]

/-- In `recInit tEr mon` (or `abort`), on own turn `stepTx` leaves `mode` unchanged. -/
private theorem recInit_or_abort_stepTx_mode (L : ℕ) (K : ℕ → Bool) (eval : List Bool → Bool)
    (st : FramePartyState) (tEr t : ℕ)
    (hmode : (∃ mon, st.mode = .recInit tEr mon) ∨ st.mode = .abort) :
    (st.stepTx L K eval t).mode = st.mode := by
  rcases hmode with ⟨mon, hm⟩ | hm
  · simp [FramePartyState.stepTx, hm]
  · simp [FramePartyState.stepTx, hm]

/-- Specifically, while `t ≤ tEr + 2*L + 4`, `recInit tEr _` or `abort` never returns to `normal`. -/
private theorem recInit_or_abort_stay_le (L F : ℕ) (K : ℕ → Bool)
    (st : FramePartyState) (tEr t : ℕ) (ht : t ≤ tEr + 2 * L + 4) (obs : Option Bool)
    (hmode : (∃ mon, st.mode = .recInit tEr mon) ∨ st.mode = .abort) :
    (∃ mon, (st.stepRx L F K t obs).mode = .recInit tEr mon) ∨ (st.stepRx L F K t obs).mode = .abort := by
  rcases hmode with ⟨mon, hm⟩ | hm
  · simp only [FramePartyState.stepRx, hm]
    by_cases h1 : t ≤ tEr + 2 * L + 2
    · simp only [h1, ↓reduceIte]
      cases obs with
      | none => exact Or.inr rfl
      | some b =>
        cases b
        · exact Or.inl ⟨0, rfl⟩
        · by_cases hge : mon + 1 ≥ L <;> simp [hge]
    · by_cases h2 : t = tEr + 2 * L + 4
      · have h1' : ¬ (tEr + 2 * L + 4 ≤ tEr + 2 * L + 2) := by omega
        simp only [h2, h1', ↓reduceIte]
        cases obs with
        | none => exact Or.inr rfl
        | some b =>
          cases b
          · exact Or.inl ⟨mon, hm⟩
          · exact Or.inr rfl
      · have h3 : ¬ (t = tEr + 2 * L + 6) := by omega
        simp [h1, h2, h3]
  · exact Or.inr (abort_sticky_rx L F K st t obs hm)

/-- Clean recovery across `[t1, t1 + 2*L + 7)` when `t1` is erased and `(t1, t1 + 2*L + 6]` is erasure-free. -/
theorem frameRunFrom_recovery_clean {L F : ℕ} (hL : 2 ≤ L)
    (K : ℕ → Bool) {z : List Bool} {evalA evalB : List Bool → Bool}
    (heval : EvalsMatchTranscript z evalA evalB)
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t1 : ℕ)
    (hsync : FrameSyncAt L z st.1 st.2 t1)
    (hlen : st.1.tau.length < z.length)
    (hfit : t1 + 2 * L + 6 < 2 * F)
    (her : e t1 = true)
    (hclean : ∀ j, 1 ≤ j → j ≤ 2 * L + 6 → e (t1 + j) = false) :
    let st' := frameRunFrom L F K evalA evalB e st t1 (2 * L + 7)
    FrameSyncAt L z st'.1 st'.2 (t1 + (2 * L + 7)) ∧
    st.1.tau <+: st'.1.tau ∧
    st'.1.tau.length ≤ st.1.tau.length + 1 ∧
    (st'.1.tau.length + 2 * (if
        (if t1 % 2 = 0 then
          st.1.mode = .normal ∧ !st.1.pairedSkipPending ∧ st.1.own = L - 1
        else
          st.2.mode = .normal ∧ !st.2.pairedSkipPending ∧ st.2.own = L - 1)
        then 1 else 0) +
      (if st.1.pairedSkipPending || st.2.pairedSkipPending then 1 else 0) ≥
      st.1.tau.length + (if st'.1.pairedSkipPending || st'.2.pairedSkipPending then 1 else 0)) ∧
    st'.1.own = 0 ∧ st'.2.own = 0 := by
  obtain ⟨hmA, hmB, htau, hpref, hownA, hownB, hAoB, hBoA, hspA, hspB, hnotBoth, hpar, hparA, hparB⟩ := hsync
  have hnge_fit : ¬ (t1 + 2 * L + 6 ≥ 2 * F) := by omega
  by_cases hte : t1 % 2 = 0
  · -- Alice speaks at `t1`, erased at Bob → Bob is `recInit t1`, Alice is responder (`normal` → `recReply t1`)
    have hspB_f : st.2.pairedSkipPending = false := by
      cases h : st.2.pairedSkipPending; rfl; exfalso; have := hparB h; omega
    -- Step at `t1`
    set st1 := frameJointStep L F K evalA evalB st t1 true
    have hst1_A : st1.1 = st.1.stepTx L K evalA t1 := by simp [st1, frameJointStep, hte]
    have hst1_B : st1.2 = st.2.stepRx L F K t1 none := by simp [st1, frameJointStep, hte]
    have hst1_B_mode : st1.2.mode = .recInit t1 0 := by
      rw [hst1_B]; simp [FramePartyState.stepRx, hmB, hnge_fit]
    have hst1_B_tau : st1.2.tau = st.1.tau := by
      rw [hst1_B]; simp [FramePartyState.stepRx, hmB, hnge_fit, htau]
    have hst1_B_skip : st1.2.erasedWasSkip = st.1.pairedSkipPending := by
      rw [hst1_B]; simp [FramePartyState.stepRx, hmB, hnge_fit, hspA]
    have hst1_B_stuff : st1.2.erasedWasStuffed = (!st.1.pairedSkipPending && (st.1.own == L - 1)) := by
      rw [hst1_B]; simp [FramePartyState.stepRx, hmB, hnge_fit, hspA, hAoB]
    have hst1_A_mode : st1.1.mode = .normal := by
      rw [hst1_A]; simp only [FramePartyState.stepTx, hmA]; split_ifs <;> rfl
    have hst1_A_own : st1.1.own < L := by
      rw [hst1_A]; simp only [FramePartyState.stepTx, hmA]
      split_ifs <;> dsimp only <;> omega
    -- Inductive invariant across the `L + 1` pairs `[t1 + 1, t1 + 2*L + 3)`
    have hloop : ∀ k ≤ L + 1,
        let cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        cur.1.mode = .normal ∧ cur.1.own < L ∧ cur.1.opp ≥ k ∧ cur.1.snaps t1 = st1.1.snaps t1 ∧
        (∃ mon, cur.2.mode = .recInit t1 mon ∧ mon ≤ cur.1.own) ∧
        cur.2.tau = st1.2.tau ∧ cur.2.erasedWasSkip = st1.2.erasedWasSkip ∧
        cur.2.erasedWasStuffed = st1.2.erasedWasStuffed := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [mul_zero, frameRunFrom]
        exact ⟨hst1_A_mode, hst1_A_own, Nat.zero_le _, trivial, ⟨0, hst1_B_mode, Nat.zero_le _⟩, trivial, trivial, trivial⟩
      | succ k ih =>
        intro hk
        obtain ⟨hAm, hAo, hAopp, hAsnap, ⟨mon, hBm, hmon⟩, hBtau, hBsk, hBst⟩ := ih (Nat.le_of_succ_le hk)
        have hstep_split : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstep_split, frameRunFrom_add]
        set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        have he1 : e (t1 + 1 + 2 * k) = false := by
          have := hclean (2 * k + 1) (by omega) (by omega); convert this using 2; omega
        have he2 : e (t1 + 1 + 2 * k + 1) = false := by
          have := hclean (2 * k + 2) (by omega) (by omega); convert this using 2; omega
        have hodd1 : ¬ ((t1 + 1 + 2 * k) % 2 = 0) := by omega
        have heven2 : (t1 + 1 + 2 * k + 1) % 2 = 0 := by omega
        have hle1 : t1 + 1 + 2 * k ≤ t1 + 2 * L + 1 := by omega
        have hle2 : t1 + 1 + 2 * k + 1 ≤ t1 + 2 * L + 2 := by omega
        have hne2 : t1 + 1 + 2 * k + 1 ≠ t1 := by omega
        -- Slot 1 (odd, Bob transmits `true`, Alice receives `some true`)
        have htxB : cur.2.txBit L K evalB (t1 + 1 + 2 * k) = true := by
          simp [FramePartyState.txBit, hBm, hle1]
        have hstep1 : frameJointStep L F K evalA evalB cur (t1 + 1 + 2 * k) false =
            (cur.1.stepRx L F K (t1 + 1 + 2 * k) (some true), cur.2) := by
          simp only [frameJointStep, hodd1, ↓reduceIte, Bool.false_eq_true, htxB, FramePartyState.stepTx, hBm]
        -- Slot 2 (even, Alice transmits `b`, Bob monitors `some b`)
        set midA := cur.1.stepRx L F K (t1 + 1 + 2 * k) (some true)
        have hmidA := normal_stepRx_true L F K cur.1 (t1 + 1 + 2 * k) hAm
        have hmidA_m : midA.mode = .normal := hmidA.1
        have hmidA_own : midA.own = cur.1.own := hmidA.2.2.1
        have htxA := normal_stepTx_props hL K evalA midA (t1 + 1 + 2 * k + 1) t1 hmidA_m (hmidA_own.symm ▸ hAo) hne2
        simp only [frameRunFrom, he1, he2, hstep1]
        simp only [frameJointStep, heven2, ↓reduceIte, Bool.false_eq_true]
        refine ⟨htxA.1, htxA.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- `opp` unchanged by `stepTx` in `normal` mode
          have hopp_eq : (midA.stepTx L K evalA (t1 + 1 + 2 * k + 1)).opp = midA.opp := by
            simp only [FramePartyState.stepTx, hmidA_m]; split_ifs <;> rfl
          have hmidA_opp : midA.opp = cur.1.opp + 1 := hmidA.2.1
          omega
        · rw [htxA.2.2.1, hmidA.2.2.2, hAsnap]
        · have hmidA_own : midA.own = cur.1.own := hmidA.2.2.1
          cases hb : midA.txBit L K evalA (t1 + 1 + 2 * k + 1)
          · refine ⟨0, ?_, Nat.zero_le _⟩
            simp [FramePartyState.stepRx, hBm, hle2]
          · have hown_inc := htxA.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            refine ⟨mon + 1, ?_, by omega⟩
            simp [FramePartyState.stepRx, hBm, hle2, hmon_lt]
        · have hmidA_own : midA.own = cur.1.own := hmidA.2.2.1
          simp only [FramePartyState.stepRx, hBm, hle2]
          cases hb : midA.txBit L K evalA (t1 + 1 + 2 * k + 1)
          · exact hBtau
          · have hown_inc := htxA.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            simp [hmon_lt, hBtau]
        · have hmidA_own : midA.own = cur.1.own := hmidA.2.2.1
          simp only [FramePartyState.stepRx, hBm, hle2]
          cases hb : midA.txBit L K evalA (t1 + 1 + 2 * k + 1)
          · exact hBsk
          · have hown_inc := htxA.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            simp [hmon_lt, hBsk]
        · have hmidA_own : midA.own = cur.1.own := hmidA.2.2.1
          simp only [FramePartyState.stepRx, hBm, hle2]
          cases hb : midA.txBit L K evalA (t1 + 1 + 2 * k + 1)
          · exact hBst
          · have hown_inc := htxA.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            simp [hmon_lt, hBst]
    -- Split `2*L + 7 = 1 + (2*(L+1)) + 4`
    have hsplit : 2 * L + 7 = (1 + 2 * (L + 1)) + 4 := by omega
    dsimp only
    rw [hsplit, frameRunFrom_add, frameRunFrom_add]
    have h1 : frameRunFrom L F K evalA evalB e st t1 1 = st1 := by simp [frameRunFrom, her, st1]
    rw [h1]
    obtain ⟨hAm, hAo, hAopp, hAsnap, ⟨mon, hBm, _⟩, hBtau, hBsk, hBst⟩ := hloop (L + 1) le_rfl
    set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * (L + 1))
    -- 4 final recovery slots: `t1 + 2*L + 3`, `t1 + 2*L + 4`, `t1 + 2*L + 5`, `t1 + 2*L + 6`
    have he3 : e (t1 + (1 + 2 * (L + 1))) = false := by
      have := hclean (2 * L + 3) (by omega) (by omega); convert this using 2; omega
    have he4 : e (t1 + (1 + 2 * (L + 1)) + 1) = false := by
      have := hclean (2 * L + 4) (by omega) (by omega); convert this using 2; omega
    have he5 : e (t1 + (1 + 2 * (L + 1)) + 1 + 1) = false := by
      have := hclean (2 * L + 5) (by omega) (by omega); convert this using 2; omega
    have he6 : e (t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1) = false := by
      have := hclean (2 * L + 6) (by omega) (by omega); convert this using 2; omega
    have hpar3 : ¬ ((t1 + (1 + 2 * (L + 1))) % 2 = 0) := by omega
    have hpar4 : (t1 + (1 + 2 * (L + 1)) + 1) % 2 = 0 := by omega
    have hpar5 : ¬ ((t1 + (1 + 2 * (L + 1)) + 1 + 1) % 2 = 0) := by omega
    have hpar6 : (t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1) % 2 = 0 := by omega
    have hneL : ¬ (cur.1.opp = L) := by omega
    have hgeL1 : cur.1.opp ≥ L + 1 := by omega
    have ht3_not_le : ¬ (t1 + (1 + 2 * (L + 1)) ≤ t1 + 2 * L + 1) := by omega
    have ht3_sub : t1 + (1 + 2 * (L + 1)) - 2 * (L + 1) - 1 = t1 := by omega
    have ht4_eq : t1 + (1 + 2 * (L + 1)) + 1 = t1 + 2 * L + 4 := by omega
    have ht4_not_le : ¬ (t1 + (1 + 2 * (L + 1)) + 1 ≤ t1 + 2 * L + 2) := by omega
    have ht4_not_le' : ¬ (t1 + 2 * L + 4 ≤ t1 + 2 * L + 2) := by omega
    have ht4_ne6 : ¬ (t1 + 2 * L + 4 = t1 + 2 * L + 6) := by omega
    have ht5_eq : t1 + (1 + 2 * (L + 1)) + 1 + 1 = t1 + 2 * L + 5 := by omega
    have ht5_not_le : ¬ (t1 + (1 + 2 * (L + 1)) + 1 + 1 ≤ t1 + 2 * L + 1) := by omega
    have ht5_not_le' : ¬ (t1 + 2 * L + 5 ≤ t1 + 2 * L + 1) := by omega
    have ht6_eq : t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1 = t1 + 2 * L + 6 := by omega
    have ht6_not_le : ¬ (t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1 ≤ t1 + 2 * L + 2) := by omega
    have ht6_not_le' : ¬ (t1 + 2 * L + 6 ≤ t1 + 2 * L + 2) := by omega
    have ht6_ne4 : ¬ (t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1 = t1 + 2 * L + 4) := by omega
    have ht6_ne4' : ¬ (t1 + 2 * L + 6 = t1 + 2 * L + 4) := by omega
    simp only [frameRunFrom, he3, he4, he5, he6, frameJointStep, hpar3, hpar4, hpar5, hpar6,
      ↓reduceIte, Bool.false_eq_true]
    -- Reduce all 4 steps
    have hsnap_eq : cur.1.snaps t1 = st1.1.snaps t1 := hAsnap
    have hst1_snap : st1.1.snaps t1 =
        if st.1.pairedSkipPending then ⟨st.1.tau, .pairedSkip⟩
        else if st.1.own = L - 1 then ⟨st.1.tau, .stuffedZero⟩
        else ⟨st.1.tau, .data (evalA st.1.tau)⟩ := by
      rw [hst1_A]; simp only [FramePartyState.stepTx, hmA]; split_ifs <;> simp [Function.update_self]
    simp only [FramePartyState.txBit, FramePartyState.stepTx, FramePartyState.stepRx,
      hBm, hAm, ht3_not_le, hneL, hgeL1, ht3_sub, ht4_eq, ht4_not_le, ht4_not_le', ht4_ne6,
      ht5_eq, ht5_not_le, ht5_not_le', ht6_eq, ht6_not_le, ht6_not_le', ht6_ne4', ↓reduceIte,
      Bool.false_eq_true, hsnap_eq, hst1_snap, hBtau, hst1_B_tau, hBsk, hst1_B_skip, hBst, hst1_B_stuff]
    -- Split by the 3 cases of slot `t1` (`pairedSkipPending`, `own = L - 1`, or `data`)
    by_cases hskip : st.1.pairedSkipPending = true
    · simp only [hskip, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true, hspB_f,
        Bool.true_or, Bool.false_or, hte, false_and, and_false]
      unfold FrameSyncAt
      refine ⟨⟨rfl, rfl, rfl, hpref, by dsimp only; omega, by dsimp only; omega, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by simp⟩,
        List.prefix_refl _, by omega, by simp, by simp, by simp⟩
      simp only [hskip, Bool.true_or, ↓reduceIte] at hpar
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]; omega
    · have hskip_f : st.1.pairedSkipPending = false := by cases h : st.1.pairedSkipPending <;> simp_all
      by_cases hst : st.1.own = L - 1
      · simp only [hskip_f, hst, Bool.false_eq_true, ↓reduceIte, Bool.not_false, beq_self_eq_true,
          Bool.and_self, hspB_f, Bool.false_or, Bool.or_true, hte, hmA, true_and, and_self]
        unfold FrameSyncAt
        refine ⟨⟨rfl, rfl, rfl, hpref, by dsimp only; omega, by dsimp only; omega, rfl, rfl, rfl, rfl, by simp, ?_, by simp, fun _ => by omega⟩,
          List.prefix_refl _, by omega, by simp, trivial⟩
        simp only [hskip_f, hspB_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpar
        simp only [Bool.or_true, ↓reduceIte]; omega
      · have hbeq : (st.1.own == L - 1) = false := beq_false_of_ne hst
        have hpar_eq : st.1.tau.length % 2 = 0 := by
          simp only [hskip_f, hspB_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hte] at hpar
          exact hpar
        have heval_eq : evalA st.1.tau = z[st.1.tau.length]'hlen :=
          (heval st.1.tau hpref hlen).1 hpar_eq
        have hpref_ext : st.1.tau ++ [evalA st.1.tau] <+: z := by
          rw [heval_eq]
          obtain ⟨suf, hsuf⟩ := hpref
          cases suf with
          | nil => exfalso; rw [List.append_nil] at hsuf; subst hsuf; omega
          | cons hd tl =>
            refine ⟨tl, ?_⟩
            have hhd : z[st.1.tau.length]'hlen = hd := by
              have h1 : (st.1.tau ++ hd :: tl)[st.1.tau.length]'(by rw [hsuf]; exact hlen) = hd := by simp
              simpa [hsuf] using h1
            rw [hhd, List.append_assoc, List.singleton_append, hsuf]
        have hxor : xor (xor (evalA st.1.tau) (K st.1.tau.length)) (K st.1.tau.length) = evalA st.1.tau := by
          cases evalA st.1.tau <;> cases K st.1.tau.length <;> rfl
        simp only [hskip_f, hst, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_false,
          hspB_f, Bool.false_or, hte, hxor, and_false]
        unfold FrameSyncAt
        refine ⟨⟨rfl, rfl, rfl, hpref_ext, by dsimp only; omega, by dsimp only; omega, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by simp⟩,
          List.prefix_append _ _, by simp, by simp, by simp, by simp⟩
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]; omega
  · -- Bob speaks at `t1` (`t1 % 2 = 1`), erased at Alice → Alice is `recInit t1`, Bob is responder
    have hto : t1 % 2 = 1 := by omega
    have hspA_f : st.1.pairedSkipPending = false := by
      cases h : st.1.pairedSkipPending; rfl; exfalso; have := hparA h; omega
    set st1 := frameJointStep L F K evalA evalB st t1 true
    have hst1_A : st1.1 = st.1.stepRx L F K t1 none := by simp [st1, frameJointStep, hte]
    have hst1_B : st1.2 = st.2.stepTx L K evalB t1 := by simp [st1, frameJointStep, hte]
    have hst1_A_mode : st1.1.mode = .recInit t1 0 := by
      rw [hst1_A]; simp [FramePartyState.stepRx, hmA, hnge_fit]
    have hst1_A_tau : st1.1.tau = st.1.tau := by
      rw [hst1_A]; simp [FramePartyState.stepRx, hmA, hnge_fit]
    have hst1_A_skip : st1.1.erasedWasSkip = st.2.pairedSkipPending := by
      rw [hst1_A]; simp [FramePartyState.stepRx, hmA, hnge_fit, hspB]
    have hst1_A_stuff : st1.1.erasedWasStuffed = (!st.2.pairedSkipPending && (st.2.own == L - 1)) := by
      rw [hst1_A]; simp [FramePartyState.stepRx, hmA, hnge_fit, hspB, hBoA]
    have hst1_B_mode : st1.2.mode = .normal := by
      rw [hst1_B]; simp only [FramePartyState.stepTx, hmB]; split_ifs <;> rfl
    have hst1_B_own : st1.2.own < L := by
      rw [hst1_B]; simp only [FramePartyState.stepTx, hmB]
      split_ifs <;> dsimp only <;> omega
    have hloop : ∀ k ≤ L + 1,
        let cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        cur.2.mode = .normal ∧ cur.2.own < L ∧ cur.2.opp ≥ k ∧ cur.2.snaps t1 = st1.2.snaps t1 ∧
        (∃ mon, cur.1.mode = .recInit t1 mon ∧ mon ≤ cur.2.own) ∧
        cur.1.tau = st1.1.tau ∧ cur.1.erasedWasSkip = st1.1.erasedWasSkip ∧
        cur.1.erasedWasStuffed = st1.1.erasedWasStuffed := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [mul_zero, frameRunFrom]
        exact ⟨hst1_B_mode, hst1_B_own, Nat.zero_le _, trivial, ⟨0, hst1_A_mode, Nat.zero_le _⟩, trivial, trivial, trivial⟩
      | succ k ih =>
        intro hk
        obtain ⟨hBm, hBo, hBopp, hBsnap, ⟨mon, hAm, hmon⟩, hAtau, hAsk, hAst⟩ := ih (Nat.le_of_succ_le hk)
        have hstep_split : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstep_split, frameRunFrom_add]
        set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        have he1 : e (t1 + 1 + 2 * k) = false := by
          have := hclean (2 * k + 1) (by omega) (by omega); convert this using 2; omega
        have he2 : e (t1 + 1 + 2 * k + 1) = false := by
          have := hclean (2 * k + 2) (by omega) (by omega); convert this using 2; omega
        have heven1 : (t1 + 1 + 2 * k) % 2 = 0 := by omega
        have hodd2 : ¬ ((t1 + 1 + 2 * k + 1) % 2 = 0) := by omega
        have hle1 : t1 + 1 + 2 * k ≤ t1 + 2 * L + 1 := by omega
        have hle2 : t1 + 1 + 2 * k + 1 ≤ t1 + 2 * L + 2 := by omega
        have hne2 : t1 + 1 + 2 * k + 1 ≠ t1 := by omega
        have htxA : cur.1.txBit L K evalA (t1 + 1 + 2 * k) = true := by
          simp [FramePartyState.txBit, hAm, hle1]
        have hstep1 : frameJointStep L F K evalA evalB cur (t1 + 1 + 2 * k) false =
            (cur.1, cur.2.stepRx L F K (t1 + 1 + 2 * k) (some true)) := by
          simp only [frameJointStep, heven1, ↓reduceIte, Bool.false_eq_true, htxA, FramePartyState.stepTx, hAm]
        set midB := cur.2.stepRx L F K (t1 + 1 + 2 * k) (some true)
        have hmidB := normal_stepRx_true L F K cur.2 (t1 + 1 + 2 * k) hBm
        have hmidB_m : midB.mode = .normal := hmidB.1
        have hmidB_own : midB.own = cur.2.own := hmidB.2.2.1
        have htxB := normal_stepTx_props hL K evalB midB (t1 + 1 + 2 * k + 1) t1 hmidB_m (hmidB_own.symm ▸ hBo) hne2
        simp only [frameRunFrom, he1, he2, hstep1]
        simp only [frameJointStep, hodd2, ↓reduceIte, Bool.false_eq_true]
        refine ⟨htxB.1, htxB.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hopp_eq : (midB.stepTx L K evalB (t1 + 1 + 2 * k + 1)).opp = midB.opp := by
            simp only [FramePartyState.stepTx, hmidB_m]; split_ifs <;> rfl
          have hmidB_opp : midB.opp = cur.2.opp + 1 := hmidB.2.1
          omega
        · rw [htxB.2.2.1, hmidB.2.2.2, hBsnap]
        · have hmidB_own : midB.own = cur.2.own := hmidB.2.2.1
          cases hb : midB.txBit L K evalB (t1 + 1 + 2 * k + 1)
          · refine ⟨0, ?_, Nat.zero_le _⟩
            simp [FramePartyState.stepRx, hAm, hle2]
          · have hown_inc := htxB.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            refine ⟨mon + 1, ?_, by omega⟩
            simp [FramePartyState.stepRx, hAm, hle2, hmon_lt]
        · have hmidB_own : midB.own = cur.2.own := hmidB.2.2.1
          simp only [FramePartyState.stepRx, hAm, hle2]
          cases hb : midB.txBit L K evalB (t1 + 1 + 2 * k + 1)
          · exact hAtau
          · have hown_inc := htxB.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            simp [hmon_lt, hAtau]
        · have hmidB_own : midB.own = cur.2.own := hmidB.2.2.1
          simp only [FramePartyState.stepRx, hAm, hle2]
          cases hb : midB.txBit L K evalB (t1 + 1 + 2 * k + 1)
          · exact hAsk
          · have hown_inc := htxB.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            simp [hmon_lt, hAsk]
        · have hmidB_own : midB.own = cur.2.own := hmidB.2.2.1
          simp only [FramePartyState.stepRx, hAm, hle2]
          cases hb : midB.txBit L K evalB (t1 + 1 + 2 * k + 1)
          · exact hAst
          · have hown_inc := htxB.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            simp [hmon_lt, hAst]
    have hsplit : 2 * L + 7 = (1 + 2 * (L + 1)) + 4 := by omega
    dsimp only
    rw [hsplit, frameRunFrom_add, frameRunFrom_add]
    have h1 : frameRunFrom L F K evalA evalB e st t1 1 = st1 := by simp [frameRunFrom, her, st1]
    rw [h1]
    obtain ⟨hBm, hBo, hBopp, hBsnap, ⟨mon, hAm, _⟩, hAtau, hAsk, hAst⟩ := hloop (L + 1) le_rfl
    set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * (L + 1))
    have he3 : e (t1 + (1 + 2 * (L + 1))) = false := by
      have := hclean (2 * L + 3) (by omega) (by omega); convert this using 2; omega
    have he4 : e (t1 + (1 + 2 * (L + 1)) + 1) = false := by
      have := hclean (2 * L + 4) (by omega) (by omega); convert this using 2; omega
    have he5 : e (t1 + (1 + 2 * (L + 1)) + 1 + 1) = false := by
      have := hclean (2 * L + 5) (by omega) (by omega); convert this using 2; omega
    have he6 : e (t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1) = false := by
      have := hclean (2 * L + 6) (by omega) (by omega); convert this using 2; omega
    have hpar3 : (t1 + (1 + 2 * (L + 1))) % 2 = 0 := by omega
    have hpar4 : ¬ ((t1 + (1 + 2 * (L + 1)) + 1) % 2 = 0) := by omega
    have hpar5 : (t1 + (1 + 2 * (L + 1)) + 1 + 1) % 2 = 0 := by omega
    have hpar6 : ¬ ((t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1) % 2 = 0) := by omega
    have hneL : ¬ (cur.2.opp = L) := by omega
    have hgeL1 : cur.2.opp ≥ L + 1 := by omega
    have ht3_not_le : ¬ (t1 + (1 + 2 * (L + 1)) ≤ t1 + 2 * L + 1) := by omega
    have ht3_sub : t1 + (1 + 2 * (L + 1)) - 2 * (L + 1) - 1 = t1 := by omega
    have ht4_eq : t1 + (1 + 2 * (L + 1)) + 1 = t1 + 2 * L + 4 := by omega
    have ht4_not_le : ¬ (t1 + (1 + 2 * (L + 1)) + 1 ≤ t1 + 2 * L + 2) := by omega
    have ht4_not_le' : ¬ (t1 + 2 * L + 4 ≤ t1 + 2 * L + 2) := by omega
    have ht4_ne6 : ¬ (t1 + 2 * L + 4 = t1 + 2 * L + 6) := by omega
    have ht5_eq : t1 + (1 + 2 * (L + 1)) + 1 + 1 = t1 + 2 * L + 5 := by omega
    have ht5_not_le : ¬ (t1 + (1 + 2 * (L + 1)) + 1 + 1 ≤ t1 + 2 * L + 1) := by omega
    have ht5_not_le' : ¬ (t1 + 2 * L + 5 ≤ t1 + 2 * L + 1) := by omega
    have ht6_eq : t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1 = t1 + 2 * L + 6 := by omega
    have ht6_not_le : ¬ (t1 + (1 + 2 * (L + 1)) + 1 + 1 + 1 ≤ t1 + 2 * L + 2) := by omega
    have ht6_not_le' : ¬ (t1 + 2 * L + 6 ≤ t1 + 2 * L + 2) := by omega
    have ht6_ne4' : ¬ (t1 + 2 * L + 6 = t1 + 2 * L + 4) := by omega
    simp only [frameRunFrom, he3, he4, he5, he6, frameJointStep, hpar3, hpar4, hpar5, hpar6,
      ↓reduceIte, Bool.false_eq_true]
    have hsnap_eq : cur.2.snaps t1 = st1.2.snaps t1 := hBsnap
    have hst1_snap : st1.2.snaps t1 =
        if st.2.pairedSkipPending then ⟨st.1.tau, .pairedSkip⟩
        else if st.2.own = L - 1 then ⟨st.1.tau, .stuffedZero⟩
        else ⟨st.1.tau, .data (evalB st.1.tau)⟩ := by
      rw [hst1_B]; simp only [FramePartyState.stepTx, hmB, ← htau]; split_ifs <;> simp [Function.update_self]
    simp only [FramePartyState.txBit, FramePartyState.stepTx, FramePartyState.stepRx,
      hAm, hBm, ht3_not_le, hneL, hgeL1, ht3_sub, ht4_eq, ht4_not_le, ht4_not_le', ht4_ne6,
      ht5_eq, ht5_not_le, ht5_not_le', ht6_eq, ht6_not_le, ht6_not_le', ht6_ne4', ↓reduceIte,
      Bool.false_eq_true, hsnap_eq, hst1_snap, hAtau, hst1_A_tau, hAsk, hst1_A_skip, hAst, hst1_A_stuff]
    by_cases hskip : st.2.pairedSkipPending = true
    · simp only [hskip, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true, hspA_f,
        Bool.or_true, Bool.false_or, hte, false_and, and_false]
      unfold FrameSyncAt
      refine ⟨⟨rfl, rfl, rfl, hpref, by dsimp only; omega, by dsimp only; omega, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by simp⟩,
        List.prefix_refl _, by omega, by simp, by simp, by simp⟩
      simp only [hskip, Bool.or_true, ↓reduceIte] at hpar
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]; omega
    · have hskip_f : st.2.pairedSkipPending = false := by cases h : st.2.pairedSkipPending <;> simp_all
      by_cases hst : st.2.own = L - 1
      · simp only [hskip_f, hst, Bool.false_eq_true, ↓reduceIte, Bool.not_false, beq_self_eq_true,
          Bool.and_self, hspA_f, Bool.false_or, Bool.true_or, hte, hmB, true_and, and_self]
        unfold FrameSyncAt
        refine ⟨⟨rfl, rfl, rfl, hpref, by dsimp only; omega, by dsimp only; omega, rfl, rfl, rfl, rfl, by simp, ?_, fun _ => by omega, by simp⟩,
          List.prefix_refl _, by omega, by simp, trivial⟩
        simp only [hskip_f, hspA_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpar
        simp only [Bool.true_or, ↓reduceIte]; omega
      · have hbeq : (st.2.own == L - 1) = false := beq_false_of_ne hst
        have hpar_eq : st.1.tau.length % 2 = 1 := by
          simp only [hskip_f, hspA_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hto] at hpar
          exact hpar
        have heval_eq : evalB st.1.tau = z[st.1.tau.length]'hlen :=
          (heval st.1.tau hpref hlen).2 hpar_eq
        have hpref_ext : st.1.tau ++ [evalB st.1.tau] <+: z := by
          rw [heval_eq]
          obtain ⟨suf, hsuf⟩ := hpref
          cases suf with
          | nil => exfalso; rw [List.append_nil] at hsuf; subst hsuf; omega
          | cons hd tl =>
            refine ⟨tl, ?_⟩
            have hhd : z[st.1.tau.length]'hlen = hd := by
              have h1 : (st.1.tau ++ hd :: tl)[st.1.tau.length]'(by rw [hsuf]; exact hlen) = hd := by simp
              simpa [hsuf] using h1
            rw [hhd, List.append_assoc, List.singleton_append, hsuf]
        have hxor : xor (xor (evalB st.1.tau) (K st.1.tau.length)) (K st.1.tau.length) = evalB st.1.tau := by
          cases evalB st.1.tau <;> cases K st.1.tau.length <;> rfl
        simp only [hskip_f, hst, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_false,
          hspA_f, Bool.false_or, hte, hxor, and_false]
        unfold FrameSyncAt
        refine ⟨⟨rfl, rfl, rfl, hpref_ext, by dsimp only; omega, by dsimp only; omega, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by simp⟩,
          List.prefix_append _ _, by simp, by simp, by simp, by simp⟩
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]; omega

/-- Helper (`t1` even, `u = 1`): if `A` is in `recInit (t1 + 1) _` or `abort`, and `B` is in
`recInit t1 mB` (with `mB < L` and `mB + k ≥ L`) or `abort`, running `2 * k` slots from
`t1 + 2 + 2*(L - k)` forces `B` into `abort`! -/
private theorem double_recInit_u1_even {L F : ℕ} (hL : 2 ≤ L)
    (K : ℕ → Bool) (evalA evalB : List Bool → Bool) (e : ℕ → Bool)
    (t1 : ℕ) (hte : t1 % 2 = 0) :
    ∀ (k : ℕ) (hk : k ≤ L) (st : FramePartyState × FramePartyState),
      ((∃ mA, st.1.mode = .recInit (t1 + 1) mA) ∨ st.1.mode = .abort) →
      ((∃ mB, st.2.mode = .recInit t1 mB ∧ mB < L ∧ mB + k ≥ L) ∨ st.2.mode = .abort) →
      (frameRunFrom L F K evalA evalB e st (t1 + 2 + 2 * (L - k)) (2 * k)).2.mode = .abort := by
  intro k
  induction k with
  | zero =>
    intro _ st _ hB
    simp only [mul_zero, frameRunFrom]
    rcases hB with ⟨mB, _, hlt, hge⟩ | hB
    · omega
    · exact hB
  | succ k ih =>
    intro hk st hA hB
    have hstep : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hstep, frameRunFrom_add]
    have htime : t1 + 2 + 2 * (L - (k + 1)) + 2 = t1 + 2 + 2 * (L - k) := by omega
    rw [htime]
    set t := t1 + 2 + 2 * (L - (k + 1))
    have ht_even : t % 2 = 0 := by omega
    have ht1_odd : ¬ ((t + 1) % 2 = 0) := by omega
    have ht_leA : t ≤ (t1 + 1) + 2 * L + 1 := by omega
    have ht_leB : t ≤ t1 + 2 * L + 2 := by omega
    have ht1_leA : t + 1 ≤ (t1 + 1) + 2 * L + 4 := by omega
    -- Step 1 (even `t`): `A` transmits `true`, `B` receives `none` or `some true`
    have htxA : st.1.txBit L K evalA t = true := recInit_or_abort_tx_true L K evalA st.1 (t1 + 1) t ht_leA hA
    set st1 := frameJointStep L F K evalA evalB st t (e t)
    have hA1 : (∃ mA, st1.1.mode = .recInit (t1 + 1) mA) ∨ st1.1.mode = .abort := by
      have hm : st1.1.mode = st.1.mode := by
        simp only [st1, frameJointStep, ht_even, ↓reduceIte]
        exact recInit_or_abort_stepTx_mode L K evalA st.1 (t1 + 1) t hA
      rw [hm]; exact hA
    have hB1 : (∃ mB, st1.2.mode = .recInit t1 mB ∧ mB < L ∧ mB + k ≥ L) ∨ st1.2.mode = .abort := by
      simp only [st1, frameJointStep, ht_even, ↓reduceIte, htxA]
      rcases hB with ⟨mB, hmB, hlt, hge⟩ | hBab
      · cases e t
        · simp only [Bool.false_eq_true, ↓reduceIte, FramePartyState.stepRx, hmB, ht_leB]
          by_cases hge1 : mB + 1 ≥ L
          · exact Or.inr (by simp [hge1])
          · exact Or.inl ⟨mB + 1, by simp [hge1], by omega, by omega⟩
        · exact Or.inr (by simp [FramePartyState.stepRx, hmB, ht_leB])
      · exact Or.inr (abort_sticky_rx L F K st.2 t _ hBab)
    -- Step 2 (odd `t + 1`): `B` speaks (keeps mode), `A` receives (keeps `recInit (t1+1) _` or `abort`)
    set st2 := frameJointStep L F K evalA evalB st1 (t + 1) (e (t + 1))
    have hA2 : (∃ mA, st2.1.mode = .recInit (t1 + 1) mA) ∨ st2.1.mode = .abort := by
      simp only [st2, frameJointStep, ht1_odd, ↓reduceIte]
      exact recInit_or_abort_stay_le L F K st1.1 (t1 + 1) (t + 1) ht1_leA _ hA1
    have hB2 : (∃ mB, st2.2.mode = .recInit t1 mB ∧ mB < L ∧ mB + k ≥ L) ∨ st2.2.mode = .abort := by
      have hm : st2.2.mode = st1.2.mode := by
        simp only [st2, frameJointStep, ht1_odd, ↓reduceIte]
        rcases hB1 with ⟨mB, hmB, _, _⟩ | hBab
        · exact recInit_or_abort_stepTx_mode L K evalB st1.2 t1 (t + 1) (Or.inl ⟨mB, hmB⟩)
        · exact (abort_sticky_tx L K evalB st1.2 (t + 1) hBab).trans hBab.symm
      rw [hm]; exact hB1
    simpa [frameRunFrom, st1, st2] using ih (Nat.le_of_succ_le hk) st2 hA2 hB2

/-- Symmetric helper (`t1` odd, `u = 1`). -/
private theorem double_recInit_u1_odd {L F : ℕ} (hL : 2 ≤ L)
    (K : ℕ → Bool) (evalA evalB : List Bool → Bool) (e : ℕ → Bool)
    (t1 : ℕ) (hto : t1 % 2 = 1) :
    ∀ (k : ℕ) (hk : k ≤ L) (st : FramePartyState × FramePartyState),
      ((∃ mB, st.2.mode = .recInit (t1 + 1) mB) ∨ st.2.mode = .abort) →
      ((∃ mA, st.1.mode = .recInit t1 mA ∧ mA < L ∧ mA + k ≥ L) ∨ st.1.mode = .abort) →
      (frameRunFrom L F K evalA evalB e st (t1 + 2 + 2 * (L - k)) (2 * k)).1.mode = .abort := by
  intro k
  induction k with
  | zero =>
    intro _ st _ hA
    simp only [mul_zero, frameRunFrom]
    rcases hA with ⟨mA, _, hlt, hge⟩ | hA
    · omega
    · exact hA
  | succ k ih =>
    intro hk st hB hA
    have hstep : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hstep, frameRunFrom_add]
    have htime : t1 + 2 + 2 * (L - (k + 1)) + 2 = t1 + 2 + 2 * (L - k) := by omega
    rw [htime]
    set t := t1 + 2 + 2 * (L - (k + 1))
    have ht_odd : ¬ (t % 2 = 0) := by omega
    have ht1_even : (t + 1) % 2 = 0 := by omega
    have ht_leB : t ≤ (t1 + 1) + 2 * L + 1 := by omega
    have ht_leA : t ≤ t1 + 2 * L + 2 := by omega
    have ht1_leB : t + 1 ≤ (t1 + 1) + 2 * L + 4 := by omega
    have htxB : st.2.txBit L K evalB t = true := recInit_or_abort_tx_true L K evalB st.2 (t1 + 1) t ht_leB hB
    set st1 := frameJointStep L F K evalA evalB st t (e t)
    have hB1 : (∃ mB, st1.2.mode = .recInit (t1 + 1) mB) ∨ st1.2.mode = .abort := by
      have hm : st1.2.mode = st.2.mode := by
        simp only [st1, frameJointStep, ht_odd, ↓reduceIte]
        exact recInit_or_abort_stepTx_mode L K evalB st.2 (t1 + 1) t hB
      rw [hm]; exact hB
    have hA1 : (∃ mA, st1.1.mode = .recInit t1 mA ∧ mA < L ∧ mA + k ≥ L) ∨ st1.1.mode = .abort := by
      simp only [st1, frameJointStep, ht_odd, ↓reduceIte, htxB]
      rcases hA with ⟨mA, hmA, hlt, hge⟩ | hAab
      · cases e t
        · simp only [Bool.false_eq_true, ↓reduceIte, FramePartyState.stepRx, hmA, ht_leA]
          by_cases hge1 : mA + 1 ≥ L
          · exact Or.inr (by simp [hge1])
          · exact Or.inl ⟨mA + 1, by simp [hge1], by omega, by omega⟩
        · exact Or.inr (by simp [FramePartyState.stepRx, hmA, ht_leA])
      · exact Or.inr (abort_sticky_rx L F K st.1 t _ hAab)
    set st2 := frameJointStep L F K evalA evalB st1 (t + 1) (e (t + 1))
    have hB2 : (∃ mB, st2.2.mode = .recInit (t1 + 1) mB) ∨ st2.2.mode = .abort := by
      simp only [st2, frameJointStep, ht1_even, ↓reduceIte]
      exact recInit_or_abort_stay_le L F K st1.2 (t1 + 1) (t + 1) ht1_leB _ hB1
    have hA2 : (∃ mA, st2.1.mode = .recInit t1 mA ∧ mA < L ∧ mA + k ≥ L) ∨ st2.1.mode = .abort := by
      have hm : st2.1.mode = st1.1.mode := by
        simp only [st2, frameJointStep, ht1_even, ↓reduceIte]
        rcases hA1 with ⟨mA, hmA, _, _⟩ | hAab
        · exact recInit_or_abort_stepTx_mode L K evalA st1.1 t1 (t + 1) (Or.inl ⟨mA, hmA⟩)
        · exact (abort_sticky_tx L K evalA st1.1 (t + 1) hAab).trans hAab.symm
      rw [hm]; exact hA1
    simpa [frameRunFrom, st1, st2] using ih (Nat.le_of_succ_le hk) st2 hB2 hA2

/-- Helper: preserving `recInit`/`abort` across any interval `[tStart, tEnd)` where `tEnd ≤ tEr + 2*L + 5`. -/
private theorem recInit_or_abort_run_stay {L F : ℕ} (K : ℕ → Bool) (evalA evalB : List Bool → Bool)
    (e : ℕ → Bool) (tEr : ℕ) :
    ∀ (len tStart : ℕ) (st : FramePartyState × FramePartyState),
      tStart + len ≤ tEr + 2 * L + 5 →
      (((∃ m, st.1.mode = .recInit tEr m) ∨ st.1.mode = .abort) →
        (∃ m, (frameRunFrom L F K evalA evalB e st tStart len).1.mode = .recInit tEr m) ∨
        (frameRunFrom L F K evalA evalB e st tStart len).1.mode = .abort) ∧
      (((∃ m, st.2.mode = .recInit tEr m) ∨ st.2.mode = .abort) →
        (∃ m, (frameRunFrom L F K evalA evalB e st tStart len).2.mode = .recInit tEr m) ∨
        (frameRunFrom L F K evalA evalB e st tStart len).2.mode = .abort) := by
  intro len
  induction len with
  | zero => intro _ _ _; exact ⟨id, id⟩
  | succ len ih =>
    intro tStart st hle
    have hstepA : ((∃ m, st.1.mode = .recInit tEr m) ∨ st.1.mode = .abort) →
        ((∃ m, (frameJointStep L F K evalA evalB st tStart (e tStart)).1.mode = .recInit tEr m) ∨
        (frameJointStep L F K evalA evalB st tStart (e tStart)).1.mode = .abort) := by
      intro h; unfold frameJointStep; by_cases hp : tStart % 2 = 0
      · simp only [hp, ↓reduceIte]
        rw [recInit_or_abort_stepTx_mode L K evalA st.1 tEr tStart h]; exact h
      · simp only [hp, ↓reduceIte]
        exact recInit_or_abort_stay_le L F K st.1 tEr tStart (by omega) _ h
    have hstepB : ((∃ m, st.2.mode = .recInit tEr m) ∨ st.2.mode = .abort) →
        ((∃ m, (frameJointStep L F K evalA evalB st tStart (e tStart)).2.mode = .recInit tEr m) ∨
        (frameJointStep L F K evalA evalB st tStart (e tStart)).2.mode = .abort) := by
      intro h; unfold frameJointStep; by_cases hp : tStart % 2 = 0
      · simp only [hp, ↓reduceIte]
        exact recInit_or_abort_stay_le L F K st.2 tEr tStart (by omega) _ h
      · simp only [hp, ↓reduceIte]
        rw [recInit_or_abort_stepTx_mode L K evalB st.2 tEr tStart h]; exact h
    have hnext := ih (tStart + 1) (frameJointStep L F K evalA evalB st tStart (e tStart)) (by omega)
    exact ⟨fun h => hnext.1 (hstepA h), fun h => hnext.2 (hstepB h)⟩

/-- Case 2 of Lemma 10: if `t1` is erased and there is another erasure in `(t1, t1 + 2*L + 6]`,
then by `t1 + 2*L + 7` at least one party is in `abort` mode. -/
private theorem frameRunFrom_recovery_double_erasure {L F : ℕ} (hL : 2 ≤ L)
    (K : ℕ → Bool) {z : List Bool} {evalA evalB : List Bool → Bool}
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t1 : ℕ)
    (hsync : FrameSyncAt L z st.1 st.2 t1)
    (hfit : t1 + 2 * L + 6 < 2 * F)
    (her : e t1 = true)
    (hdouble : ∃ j, 1 ≤ j ∧ j ≤ 2 * L + 6 ∧ e (t1 + j) = true) :
    let st' := frameRunFrom L F K evalA evalB e st t1 (2 * L + 7)
    st'.1.mode = .abort ∨ st'.2.mode = .abort := by
  classical
  -- Take the FIRST `j ∈ [1, 2*L+6]` with `e (t1 + j) = true`
  have hex : ∃ j, 1 ≤ j ∧ j ≤ 2 * L + 6 ∧ e (t1 + j) = true := hdouble
  let j0 := Nat.find hex
  have hj0_spec := Nat.find_spec hex
  have hj0_ge : 1 ≤ j0 := hj0_spec.1
  have hj0_le : j0 ≤ 2 * L + 6 := hj0_spec.2.1
  have hj0_er : e (t1 + j0) = true := hj0_spec.2.2
  have hj0_min : ∀ j, 1 ≤ j → j < j0 → e (t1 + j) = false := by
    intro j hj1 hjlt
    have hnot := Nat.find_min hex hjlt
    cases h : e (t1 + j)
    · rfl
    · exfalso; exact hnot ⟨hj1, by omega, h⟩
  obtain ⟨hmA, hmB, _, _, hownA, hownB, _, _, _, _, _, _, _, _⟩ := hsync
  have hnge_fit : ¬ (t1 + 2 * L + 6 ≥ 2 * F) := by omega
  by_cases hte : t1 % 2 = 0
  · -- Alice speaks at `t1` (even); Bob enters `recInit t1 0` at `t1`, Alice stays `normal`
    set st1 := frameJointStep L F K evalA evalB st t1 true
    have hst1_A_mode : st1.1.mode = .normal := by
      simp only [st1, frameJointStep, hte, ↓reduceIte, FramePartyState.stepTx, hmA]; split_ifs <;> rfl
    have hst1_A_own : st1.1.own < L := by
      simp only [st1, frameJointStep, hte, ↓reduceIte, FramePartyState.stepTx, hmA]
      split_ifs <;> dsimp only <;> omega
    have hst1_B_mode : st1.2.mode = .recInit t1 0 := by
      simp [st1, frameJointStep, hte, FramePartyState.stepRx, hmB, hnge_fit]
    -- Helper: clean loop up to `k` pairs (`2*k < j0` and `k ≤ L + 1`)
    have hloop : ∀ k, k ≤ L + 1 → 2 * k < j0 →
        let cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        cur.1.mode = .normal ∧ cur.1.own < L ∧ cur.1.opp ≥ k ∧
        (∃ mon, cur.2.mode = .recInit t1 mon ∧ mon ≤ cur.1.own) := by
      intro k
      induction k with
      | zero =>
        intro _ _
        simp only [mul_zero, frameRunFrom]
        exact ⟨hst1_A_mode, hst1_A_own, Nat.zero_le _, ⟨0, hst1_B_mode, Nat.zero_le _⟩⟩
      | succ k ih =>
        intro hk hlt
        obtain ⟨hAm, hAo, hAopp, ⟨mon, hBm, hmon⟩⟩ := ih (Nat.le_of_succ_le hk) (by omega)
        have hstep_split : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstep_split, frameRunFrom_add]
        set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        have he1 : e (t1 + 1 + 2 * k) = false := by
          have := hj0_min (2 * k + 1) (by omega) (by omega); convert this using 2; omega
        have he2 : e (t1 + 1 + 2 * k + 1) = false := by
          have := hj0_min (2 * k + 2) (by omega) (by omega); convert this using 2; omega
        have hodd1 : ¬ ((t1 + 1 + 2 * k) % 2 = 0) := by omega
        have heven2 : (t1 + 1 + 2 * k + 1) % 2 = 0 := by omega
        have hle1 : t1 + 1 + 2 * k ≤ t1 + 2 * L + 1 := by omega
        have hle2 : t1 + 1 + 2 * k + 1 ≤ t1 + 2 * L + 2 := by omega
        have htxB : cur.2.txBit L K evalB (t1 + 1 + 2 * k) = true := by
          simp [FramePartyState.txBit, hBm, hle1]
        have hstep1 : frameJointStep L F K evalA evalB cur (t1 + 1 + 2 * k) false =
            (cur.1.stepRx L F K (t1 + 1 + 2 * k) (some true), cur.2) := by
          simp only [frameJointStep, hodd1, ↓reduceIte, Bool.false_eq_true, htxB, FramePartyState.stepTx, hBm]
        set midA := cur.1.stepRx L F K (t1 + 1 + 2 * k) (some true)
        have hmidA := normal_stepRx_true L F K cur.1 (t1 + 1 + 2 * k) hAm
        have hmidA_m : midA.mode = .normal := hmidA.1
        have hmidA_own : midA.own = cur.1.own := hmidA.2.2.1
        have htxA := normal_stepTx_props hL K evalA midA (t1 + 1 + 2 * k + 1) t1 hmidA_m (hmidA_own.symm ▸ hAo) (by omega)
        simp only [frameRunFrom, he1, he2, hstep1]
        simp only [frameJointStep, heven2, ↓reduceIte, Bool.false_eq_true]
        refine ⟨htxA.1, htxA.2.1, ?_, ?_⟩
        · have hopp_eq : (midA.stepTx L K evalA (t1 + 1 + 2 * k + 1)).opp = midA.opp := by
            simp only [FramePartyState.stepTx, hmidA_m]; split_ifs <;> rfl
          have hmidA_opp : midA.opp = cur.1.opp + 1 := hmidA.2.1
          omega
        · cases hb : midA.txBit L K evalA (t1 + 1 + 2 * k + 1)
          · exact ⟨0, by simp [FramePartyState.stepRx, hBm, hle2], Nat.zero_le _⟩
          · have hown_inc := htxA.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            exact ⟨mon + 1, by simp [FramePartyState.stepRx, hBm, hle2, hmon_lt], by omega⟩
    -- Split by `j0`:
    -- (a) `j0` even (Alice slot erased at Bob): Bob is in `recInit t1 _` at `t1 + j0` and receives `none` → `abort`!
    -- (b) `j0 = 2*L + 5` (Bob slot erased at Alice while Alice is in `recReply t1`): Alice receives `none` → `abort`!
    -- (c) `j0 = 2*u - 1` (`1 ≤ u ≤ L + 2`, Bob slot erased at Alice while Alice is in `normal`)!
    by_cases hj0_even : j0 % 2 = 0
    · -- `j0` even: split at `j0 + 1`
      have hsplit : 2 * L + 7 = (1 + j0) + (2 * L + 6 - j0) := by omega
      dsimp only
      rw [hsplit, frameRunFrom_add]
      apply abort_sticky_run
      -- At `t1 + j0`, Bob is in `recInit t1 _` or `abort`
      have hsplit2 : 1 + j0 = (1 + (j0 - 1)) + 1 := by omega
      rw [hsplit2, frameRunFrom_add]
      have h1 : frameRunFrom L F K evalA evalB e st t1 (1 + (j0 - 1)) =
          frameRunFrom L F K evalA evalB e st1 (t1 + 1) (j0 - 1) := by
        rw [frameRunFrom_add]; simp [frameRunFrom, her, st1]
      rw [h1]
      have hstay : (∃ m, (frameRunFrom L F K evalA evalB e st1 (t1 + 1) (j0 - 1)).2.mode = .recInit t1 m) ∨
          (frameRunFrom L F K evalA evalB e st1 (t1 + 1) (j0 - 1)).2.mode = .abort := by
        by_cases hj26 : j0 = 2 * L + 6
        · have hsp : j0 - 1 = (2 * L + 4) + 1 := by omega
          rw [hsp, frameRunFrom_add]
          have h1' := (recInit_or_abort_run_stay (L := L) (F := F) K evalA evalB e t1 (2 * L + 4) (t1 + 1) st1 (by omega)).2
            (Or.inl ⟨0, hst1_B_mode⟩)
          set cur5 := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * L + 4)
          have hodd5 : ¬ ((t1 + 1 + (2 * L + 4)) % 2 = 0) := by omega
          simp only [frameRunFrom, frameJointStep, hodd5, ↓reduceIte]
          rw [recInit_or_abort_stepTx_mode L K evalB cur5.2 t1 (t1 + 1 + (2 * L + 4)) h1']
          exact h1'
        · exact (recInit_or_abort_run_stay (L := L) K evalA evalB e t1 (j0 - 1) (t1 + 1) st1 (by omega)).2
            (Or.inl ⟨0, hst1_B_mode⟩)
      set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (j0 - 1)
      have ht_eq : t1 + (1 + (j0 - 1)) = t1 + j0 := by omega
      rw [ht_eq]
      have ht_even : (t1 + j0) % 2 = 0 := by omega
      simp only [frameRunFrom, hj0_er, frameJointStep, ht_even, ↓reduceIte]
      right
      rcases hstay with ⟨mon, hmB⟩ | hBab
      · simp only [FramePartyState.stepRx, hmB]; split_ifs <;> rfl
      · exact abort_sticky_rx L F K cur.2 (t1 + j0) none hBab
    · by_cases hj0_25 : j0 = 2 * L + 5
      · -- `j0 = 2*L + 5`: Alice entered `recReply t1` at `t1 + 2*L + 3` and receives `none` at `t1 + 2*L + 5`!
        have hsplit : 2 * L + 7 = ((1 + 2 * (L + 1)) + 3) + 1 := by omega
        dsimp only
        rw [hsplit, frameRunFrom_add]
        apply abort_sticky_run
        rw [frameRunFrom_add, frameRunFrom_add]
        have h1 : frameRunFrom L F K evalA evalB e st t1 1 = st1 := by simp [frameRunFrom, her, st1]
        rw [h1]
        obtain ⟨hAm, _, hAopp, ⟨mon, hBm, _⟩⟩ := hloop (L + 1) le_rfl (by omega)
        set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * (L + 1))
        have he3 : e (t1 + (1 + 2 * (L + 1))) = false := by
          have := hj0_min (2 * L + 3) (by omega) (by omega); convert this using 2; omega
        have he4 : e (t1 + (1 + 2 * (L + 1)) + 1) = false := by
          have := hj0_min (2 * L + 4) (by omega) (by omega); convert this using 2; omega
        have he5 : e (t1 + (1 + 2 * (L + 1)) + 1 + 1) = true := by
          convert hj0_er using 2; omega
        have hpar3 : ¬ ((t1 + (1 + 2 * (L + 1))) % 2 = 0) := by omega
        have hpar4 : (t1 + (1 + 2 * (L + 1)) + 1) % 2 = 0 := by omega
        have hpar5 : ¬ ((t1 + (1 + 2 * (L + 1)) + 1 + 1) % 2 = 0) := by omega
        have hneL : ¬ (cur.1.opp = L) := by omega
        have hgeL1 : cur.1.opp ≥ L + 1 := by omega
        have ht3_not_le : ¬ (t1 + (1 + 2 * (L + 1)) ≤ t1 + 2 * L + 1) := by omega
        have ht3_ne5 : ¬ (t1 + (1 + 2 * (L + 1)) = t1 + 2 * L + 5) := by omega
        have ht3_sub : t1 + (1 + 2 * (L + 1)) - 2 * (L + 1) - 1 = t1 := by omega
        have ht4_ne6 : ¬ (t1 + (1 + 2 * (L + 1)) + 1 = t1 + 2 * L + 6) := by omega
        have ht5_eq : t1 + (1 + 2 * (L + 1)) + 1 + 1 = t1 + 2 * L + 5 := by omega
        have he5' : e (t1 + 2 * L + 5) = true := by convert hj0_er using 2; omega
        have hpar5' : ¬ ((t1 + 2 * L + 5) % 2 = 0) := by omega
        left
        simp [frameRunFrom, he3, he4, he5, he5', frameJointStep, hpar3, hpar4, hpar5, hpar5',
          FramePartyState.txBit, FramePartyState.stepTx, FramePartyState.stepRx,
          hBm, hAm, ht3_not_le, ht3_ne5, hneL, hgeL1, ht3_sub, ht4_ne6, ht5_eq]
      · -- `j0 = 2*k + 1` with `0 ≤ k ≤ L + 1` (`t2 = t1 + 2*k + 1`, odd): Alice is `normal` at `t2`!
        let k := (j0 - 1) / 2
        have hj0_eq : j0 = 2 * k + 1 := by omega
        have hk_le : k ≤ L + 1 := by omega
        obtain ⟨hAm, _, _, ⟨mon, hBm, _⟩⟩ := hloop k hk_le (by omega)
        set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        -- Advance to `t1 + j0 + 1` (`t2 = t1 + 2*k + 1`)
        have hpre : frameRunFrom L F K evalA evalB e st t1 (1 + 2 * k) = cur := by
          rw [frameRunFrom_add]; simp [frameRunFrom, her, st1, cur]
        set st2 := frameJointStep L F K evalA evalB cur (t1 + (1 + 2 * k)) true
        have ht2_eq : t1 + (1 + 2 * k) = t1 + j0 := by omega
        have ht2_odd : ¬ ((t1 + (1 + 2 * k)) % 2 = 0) := by omega
        have ht2_odd' : ¬ ((t1 + j0) % 2 = 0) := by omega
        have hB2_mode : st2.2.mode = .recInit t1 mon := by
          simp [st2, frameJointStep, ht2_odd, FramePartyState.stepTx, hBm]
        by_cases hfit2 : (t1 + j0) + 2 * L + 6 ≥ 2 * F
        · -- Alice immediately aborts at `t1 + j0`!
          have hsplit : 2 * L + 7 = ((1 + 2 * k) + 1) + (2 * L + 6 - (1 + 2 * k)) := by omega
          dsimp only
          rw [hsplit, frameRunFrom_add]
          apply abort_sticky_run
          rw [frameRunFrom_add, hpre]
          left
          have her2 : e (t1 + (1 + 2 * k)) = true := by rw [ht2_eq]; exact hj0_er
          simp [frameRunFrom, her2, hj0_er, frameJointStep, ht2_odd, ht2_odd', FramePartyState.stepRx, hAm, ht2_eq, hfit2]
        · -- Alice enters `recInit (t1 + j0) 0` at `t1 + j0`!
          have hA2_mode : st2.1.mode = .recInit (t1 + j0) 0 := by
            simp [st2, frameJointStep, ht2_odd, ht2_odd', FramePartyState.stepRx, hAm, ht2_eq, hfit2]
          by_cases hk0 : k = 0
          · -- `u = 1` (`j0 = 1`, `t2 = t1 + 1`): run `2*L` slots using `double_recInit_u1_even`!
            have hj0_1 : j0 = 1 := by omega
            have hsplit : 2 * L + 7 = (2 + 2 * L) + 5 := by omega
            dsimp only
            rw [hsplit, frameRunFrom_add]
            apply abort_sticky_run
            rw [frameRunFrom_add]
            have h2 : frameRunFrom L F K evalA evalB e st t1 2 = st2 := by
              have : (2 : ℕ) = 1 + 1 := rfl
              rw [this, frameRunFrom_add]
              have h1 : frameRunFrom L F K evalA evalB e st t1 1 = st1 := by simp [frameRunFrom, her, st1]
              rw [h1]
              have her1 : e (t1 + 1) = true := by rw [← hj0_1]; exact hj0_er
              simp [frameRunFrom, her1, st2, cur, hk0]
            rw [h2]
            right
            have hA2' : (∃ mA, st2.1.mode = .recInit (t1 + 1) mA) ∨ st2.1.mode = .abort :=
              Or.inl ⟨0, by rw [← hj0_1]; exact hA2_mode⟩
            have hB2' : (∃ mB, st2.2.mode = .recInit t1 mB ∧ mB < L ∧ mB + L ≥ L) ∨ st2.2.mode = .abort := by
              have hmon_lt : mon < L := by
                have : mon = 0 := by
                  have h0 : cur = st1 := by simp [cur, hk0, frameRunFrom]
                  rw [h0, hst1_B_mode] at hBm
                  injection hBm with _ hmon0
                  exact hmon0.symm
                omega
              exact Or.inl ⟨mon, hB2_mode, hmon_lt, by omega⟩
            simpa using double_recInit_u1_even (F := F) hL K evalA evalB e t1 hte L le_rfl st2 hA2' hB2'
          · -- `2 ≤ u ≤ L + 2` (`k ≥ 1`, `3 ≤ j0 ≤ 2*L + 3`): run to `t1 + 2*L + 4`, where Alice sends `true` and Bob aborts!
            have hsplit : 2 * L + 7 = (((1 + 2 * k) + 1) + (2 * L + 2 - 2 * k) + 1) + 2 := by omega
            dsimp only
            rw [hsplit, frameRunFrom_add]
            apply abort_sticky_run
            rw [frameRunFrom_add, frameRunFrom_add, frameRunFrom_add, hpre]
            have her2 : e (t1 + (1 + 2 * k)) = true := by rw [ht2_eq]; exact hj0_er
            have hstep2 : frameRunFrom L F K evalA evalB e cur (t1 + (1 + 2 * k)) 1 = st2 := by
              simp [frameRunFrom, her2, st2]
            rw [hstep2]
            set tStart := t1 + (1 + 2 * k) + 1
            set lenMid := 2 * L + 2 - 2 * k
            have hmid_A := (recInit_or_abort_run_stay (L := L) (F := F) K evalA evalB e (t1 + j0) lenMid tStart st2 (by dsimp only [tStart, lenMid]; omega)).1
              (Or.inl ⟨0, hA2_mode⟩)
            have hmid_B := (recInit_or_abort_run_stay (L := L) (F := F) K evalA evalB e t1 lenMid tStart st2 (by dsimp only [tStart, lenMid]; omega)).2
              (Or.inl ⟨mon, hB2_mode⟩)
            set stMid := frameRunFrom L F K evalA evalB e st2 tStart lenMid
            have ht4_eq : t1 + (1 + 2 * k + 1 + (2 * L + 2 - 2 * k)) = t1 + 2 * L + 4 := by omega
            have ht4_even : (t1 + 2 * L + 4) % 2 = 0 := by omega
            have ht4_leA : t1 + 2 * L + 4 ≤ (t1 + j0) + 2 * L + 1 := by omega
            have htxA : stMid.1.txBit L K evalA (t1 + 2 * L + 4) = true :=
              recInit_or_abort_tx_true L K evalA stMid.1 (t1 + j0) (t1 + 2 * L + 4) ht4_leA hmid_A
            have ht4_nle : ¬ (t1 + 2 * L + 4 ≤ t1 + 2 * L + 2) := by omega
            right
            have ht_rw : t1 + (1 + 2 * k) + 1 + (2 * L + 2 - 2 * k) = t1 + 2 * L + 4 := by omega
            have hmid_eq : frameRunFrom L F K evalA evalB e st2 (t1 + (1 + 2 * k + 1)) lenMid = stMid := by
              dsimp only [stMid, tStart]; congr 1
            have hrun_eq : frameRunFrom L F K evalA evalB e (frameRunFrom L F K evalA evalB e st2 (t1 + (1 + 2 * k + 1)) lenMid)
                (t1 + (1 + 2 * k + 1 + lenMid)) 1 =
                frameJointStep L F K evalA evalB stMid (t1 + 2 * L + 4) (e (t1 + 2 * L + 4)) := by
              rw [hmid_eq, ht4_eq]; simp [frameRunFrom]
            rw [hrun_eq]
            simp only [frameJointStep, ht4_even, ↓reduceIte, htxA]
            rcases hmid_B with ⟨mB, hmB⟩ | hBab
            · cases e (t1 + 2 * L + 4) <;> simp [FramePartyState.stepRx, hmB, ht4_nle]
            · exact abort_sticky_rx L F K stMid.2 (t1 + 2 * L + 4) _ hBab
  · -- Bob speaks at `t1` (odd); Alice enters `recInit t1 0` at `t1`, Bob stays `normal` (symmetric!)
    have hto : t1 % 2 = 1 := by omega
    set st1 := frameJointStep L F K evalA evalB st t1 true
    have hst1_B_mode : st1.2.mode = .normal := by
      simp only [st1, frameJointStep, hte, ↓reduceIte, FramePartyState.stepTx, hmB]; split_ifs <;> rfl
    have hst1_B_own : st1.2.own < L := by
      simp only [st1, frameJointStep, hte, ↓reduceIte, FramePartyState.stepTx, hmB]
      split_ifs <;> dsimp only <;> omega
    have hst1_A_mode : st1.1.mode = .recInit t1 0 := by
      simp [st1, frameJointStep, hte, FramePartyState.stepRx, hmA, hnge_fit]
    have hloop : ∀ k, k ≤ L + 1 → 2 * k < j0 →
        let cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        cur.2.mode = .normal ∧ cur.2.own < L ∧ cur.2.opp ≥ k ∧
        (∃ mon, cur.1.mode = .recInit t1 mon ∧ mon ≤ cur.2.own) := by
      intro k
      induction k with
      | zero =>
        intro _ _
        simp only [mul_zero, frameRunFrom]
        exact ⟨hst1_B_mode, hst1_B_own, Nat.zero_le _, ⟨0, hst1_A_mode, Nat.zero_le _⟩⟩
      | succ k ih =>
        intro hk hlt
        obtain ⟨hBm, hBo, hBopp, ⟨mon, hAm, hmon⟩⟩ := ih (Nat.le_of_succ_le hk) (by omega)
        have hstep_split : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstep_split, frameRunFrom_add]
        set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        have he1 : e (t1 + 1 + 2 * k) = false := by
          have := hj0_min (2 * k + 1) (by omega) (by omega); convert this using 2; omega
        have he2 : e (t1 + 1 + 2 * k + 1) = false := by
          have := hj0_min (2 * k + 2) (by omega) (by omega); convert this using 2; omega
        have heven1 : (t1 + 1 + 2 * k) % 2 = 0 := by omega
        have hodd2 : ¬ ((t1 + 1 + 2 * k + 1) % 2 = 0) := by omega
        have hle1 : t1 + 1 + 2 * k ≤ t1 + 2 * L + 1 := by omega
        have hle2 : t1 + 1 + 2 * k + 1 ≤ t1 + 2 * L + 2 := by omega
        have htxA : cur.1.txBit L K evalA (t1 + 1 + 2 * k) = true := by
          simp [FramePartyState.txBit, hAm, hle1]
        have hstep1 : frameJointStep L F K evalA evalB cur (t1 + 1 + 2 * k) false =
            (cur.1, cur.2.stepRx L F K (t1 + 1 + 2 * k) (some true)) := by
          simp only [frameJointStep, heven1, ↓reduceIte, Bool.false_eq_true, htxA, FramePartyState.stepTx, hAm]
        set midB := cur.2.stepRx L F K (t1 + 1 + 2 * k) (some true)
        have hmidB := normal_stepRx_true L F K cur.2 (t1 + 1 + 2 * k) hBm
        have hmidB_m : midB.mode = .normal := hmidB.1
        have hmidB_own : midB.own = cur.2.own := hmidB.2.2.1
        have htxB := normal_stepTx_props hL K evalB midB (t1 + 1 + 2 * k + 1) t1 hmidB_m (hmidB_own.symm ▸ hBo) (by omega)
        simp only [frameRunFrom, he1, he2, hstep1]
        simp only [frameJointStep, hodd2, ↓reduceIte, Bool.false_eq_true]
        refine ⟨htxB.1, htxB.2.1, ?_, ?_⟩
        · have hopp_eq : (midB.stepTx L K evalB (t1 + 1 + 2 * k + 1)).opp = midB.opp := by
            simp only [FramePartyState.stepTx, hmidB_m]; split_ifs <;> rfl
          have hmidB_opp : midB.opp = cur.2.opp + 1 := hmidB.2.1
          omega
        · cases hb : midB.txBit L K evalB (t1 + 1 + 2 * k + 1)
          · exact ⟨0, by simp [FramePartyState.stepRx, hAm, hle2], Nat.zero_le _⟩
          · have hown_inc := htxB.2.2.2.2 hb
            have hmon_lt : ¬ (mon + 1 ≥ L) := by omega
            exact ⟨mon + 1, by simp [FramePartyState.stepRx, hAm, hle2, hmon_lt], by omega⟩
    by_cases hj0_even : j0 % 2 = 0
    · have hsplit : 2 * L + 7 = (1 + j0) + (2 * L + 6 - j0) := by omega
      dsimp only
      rw [hsplit, frameRunFrom_add]
      apply abort_sticky_run
      have hsplit2 : 1 + j0 = (1 + (j0 - 1)) + 1 := by omega
      rw [hsplit2, frameRunFrom_add]
      have h1 : frameRunFrom L F K evalA evalB e st t1 (1 + (j0 - 1)) =
          frameRunFrom L F K evalA evalB e st1 (t1 + 1) (j0 - 1) := by
        rw [frameRunFrom_add]; simp [frameRunFrom, her, st1]
      rw [h1]
      have hstay : (∃ m, (frameRunFrom L F K evalA evalB e st1 (t1 + 1) (j0 - 1)).1.mode = .recInit t1 m) ∨
          (frameRunFrom L F K evalA evalB e st1 (t1 + 1) (j0 - 1)).1.mode = .abort := by
        by_cases hj26 : j0 = 2 * L + 6
        · have hsp : j0 - 1 = (2 * L + 4) + 1 := by omega
          rw [hsp, frameRunFrom_add]
          have h1' := (recInit_or_abort_run_stay (L := L) (F := F) K evalA evalB e t1 (2 * L + 4) (t1 + 1) st1 (by omega)).1
            (Or.inl ⟨0, hst1_A_mode⟩)
          set cur5 := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * L + 4)
          have heven5 : (t1 + 1 + (2 * L + 4)) % 2 = 0 := by omega
          simp only [frameRunFrom, frameJointStep, heven5, ↓reduceIte]
          rw [recInit_or_abort_stepTx_mode L K evalA cur5.1 t1 (t1 + 1 + (2 * L + 4)) h1']
          exact h1'
        · exact (recInit_or_abort_run_stay (L := L) K evalA evalB e t1 (j0 - 1) (t1 + 1) st1 (by omega)).1
            (Or.inl ⟨0, hst1_A_mode⟩)
      set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (j0 - 1)
      have ht_eq : t1 + (1 + (j0 - 1)) = t1 + j0 := by omega
      rw [ht_eq]
      have ht_odd : ¬ ((t1 + j0) % 2 = 0) := by omega
      simp only [frameRunFrom, hj0_er, frameJointStep, ht_odd, ↓reduceIte]
      left
      rcases hstay with ⟨mon, hmA⟩ | hAab
      · simp only [FramePartyState.stepRx, hmA]; split_ifs <;> rfl
      · exact abort_sticky_rx L F K cur.1 (t1 + j0) none hAab
    · by_cases hj0_25 : j0 = 2 * L + 5
      · have hsplit : 2 * L + 7 = ((1 + 2 * (L + 1)) + 3) + 1 := by omega
        dsimp only
        rw [hsplit, frameRunFrom_add]
        apply abort_sticky_run
        rw [frameRunFrom_add, frameRunFrom_add]
        have h1 : frameRunFrom L F K evalA evalB e st t1 1 = st1 := by simp [frameRunFrom, her, st1]
        rw [h1]
        obtain ⟨hBm, _, hBopp, ⟨mon, hAm, _⟩⟩ := hloop (L + 1) le_rfl (by omega)
        set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * (L + 1))
        have he3 : e (t1 + (1 + 2 * (L + 1))) = false := by
          have := hj0_min (2 * L + 3) (by omega) (by omega); convert this using 2; omega
        have he4 : e (t1 + (1 + 2 * (L + 1)) + 1) = false := by
          have := hj0_min (2 * L + 4) (by omega) (by omega); convert this using 2; omega
        have he5 : e (t1 + (1 + 2 * (L + 1)) + 1 + 1) = true := by
          convert hj0_er using 2; omega
        have hpar3 : (t1 + (1 + 2 * (L + 1))) % 2 = 0 := by omega
        have hpar4 : ¬ ((t1 + (1 + 2 * (L + 1)) + 1) % 2 = 0) := by omega
        have hpar5 : (t1 + (1 + 2 * (L + 1)) + 1 + 1) % 2 = 0 := by omega
        have hneL : ¬ (cur.2.opp = L) := by omega
        have hgeL1 : cur.2.opp ≥ L + 1 := by omega
        have ht3_not_le : ¬ (t1 + (1 + 2 * (L + 1)) ≤ t1 + 2 * L + 1) := by omega
        have ht3_ne5 : ¬ (t1 + (1 + 2 * (L + 1)) = t1 + 2 * L + 5) := by omega
        have ht3_sub : t1 + (1 + 2 * (L + 1)) - 2 * (L + 1) - 1 = t1 := by omega
        have ht4_ne6 : ¬ (t1 + (1 + 2 * (L + 1)) + 1 = t1 + 2 * L + 6) := by omega
        have ht5_eq : t1 + (1 + 2 * (L + 1)) + 1 + 1 = t1 + 2 * L + 5 := by omega
        have he5' : e (t1 + 2 * L + 5) = true := by convert hj0_er using 2; omega
        have hpar5' : (t1 + 2 * L + 5) % 2 = 0 := by omega
        right
        simp [frameRunFrom, he3, he4, he5, he5', frameJointStep, hpar3, hpar4, hpar5, hpar5',
          FramePartyState.txBit, FramePartyState.stepTx, FramePartyState.stepRx,
          hAm, hBm, ht3_not_le, ht3_ne5, hneL, hgeL1, ht3_sub, ht4_ne6, ht5_eq]
      · let k := (j0 - 1) / 2
        have hj0_eq : j0 = 2 * k + 1 := by omega
        have hk_le : k ≤ L + 1 := by omega
        obtain ⟨hBm, _, _, ⟨mon, hAm, _⟩⟩ := hloop k hk_le (by omega)
        set cur := frameRunFrom L F K evalA evalB e st1 (t1 + 1) (2 * k)
        have hpre : frameRunFrom L F K evalA evalB e st t1 (1 + 2 * k) = cur := by
          rw [frameRunFrom_add]; simp [frameRunFrom, her, st1, cur]
        set st2 := frameJointStep L F K evalA evalB cur (t1 + (1 + 2 * k)) true
        have ht2_eq : t1 + (1 + 2 * k) = t1 + j0 := by omega
        have ht2_even : (t1 + (1 + 2 * k)) % 2 = 0 := by omega
        have ht2_even' : (t1 + j0) % 2 = 0 := by omega
        have hA2_mode : st2.1.mode = .recInit t1 mon := by
          simp [st2, frameJointStep, ht2_even, FramePartyState.stepTx, hAm]
        by_cases hfit2 : (t1 + j0) + 2 * L + 6 ≥ 2 * F
        · have hsplit : 2 * L + 7 = ((1 + 2 * k) + 1) + (2 * L + 6 - (1 + 2 * k)) := by omega
          dsimp only
          rw [hsplit, frameRunFrom_add]
          apply abort_sticky_run
          rw [frameRunFrom_add, hpre]
          right
          have her2 : e (t1 + (1 + 2 * k)) = true := by rw [ht2_eq]; exact hj0_er
          simp [frameRunFrom, her2, hj0_er, frameJointStep, ht2_even, ht2_even', FramePartyState.stepRx, hBm, ht2_eq, hfit2]
        · have hB2_mode : st2.2.mode = .recInit (t1 + j0) 0 := by
            simp [st2, frameJointStep, ht2_even, ht2_even', FramePartyState.stepRx, hBm, ht2_eq, hfit2]
          by_cases hk0 : k = 0
          · have hj0_1 : j0 = 1 := by omega
            have hsplit : 2 * L + 7 = (2 + 2 * L) + 5 := by omega
            dsimp only
            rw [hsplit, frameRunFrom_add]
            apply abort_sticky_run
            rw [frameRunFrom_add]
            have h2 : frameRunFrom L F K evalA evalB e st t1 2 = st2 := by
              have : (2 : ℕ) = 1 + 1 := rfl
              rw [this, frameRunFrom_add]
              have h1 : frameRunFrom L F K evalA evalB e st t1 1 = st1 := by simp [frameRunFrom, her, st1]
              rw [h1]
              have her1 : e (t1 + 1) = true := by rw [← hj0_1]; exact hj0_er
              simp [frameRunFrom, her1, st2, cur, hk0]
            rw [h2]
            left
            have hB2' : (∃ mB, st2.2.mode = .recInit (t1 + 1) mB) ∨ st2.2.mode = .abort :=
              Or.inl ⟨0, by rw [← hj0_1]; exact hB2_mode⟩
            have hA2' : (∃ mA, st2.1.mode = .recInit t1 mA ∧ mA < L ∧ mA + L ≥ L) ∨ st2.1.mode = .abort := by
              have hmon_lt : mon < L := by
                have : mon = 0 := by
                  have h0 : cur = st1 := by simp [cur, hk0, frameRunFrom]
                  rw [h0, hst1_A_mode] at hAm
                  injection hAm with _ hmon0
                  exact hmon0.symm
                omega
              exact Or.inl ⟨mon, hA2_mode, hmon_lt, by omega⟩
            simpa using double_recInit_u1_odd (F := F) hL K evalA evalB e t1 hto L le_rfl st2 hB2' hA2'
          · have hsplit : 2 * L + 7 = (((1 + 2 * k) + 1) + (2 * L + 2 - 2 * k) + 1) + 2 := by omega
            dsimp only
            rw [hsplit, frameRunFrom_add]
            apply abort_sticky_run
            rw [frameRunFrom_add, frameRunFrom_add, frameRunFrom_add, hpre]
            have her2 : e (t1 + (1 + 2 * k)) = true := by rw [ht2_eq]; exact hj0_er
            have hstep2 : frameRunFrom L F K evalA evalB e cur (t1 + (1 + 2 * k)) 1 = st2 := by
              simp [frameRunFrom, her2, st2]
            rw [hstep2]
            set tStart := t1 + (1 + 2 * k) + 1
            set lenMid := 2 * L + 2 - 2 * k
            have hmid_B := (recInit_or_abort_run_stay (L := L) (F := F) K evalA evalB e (t1 + j0) lenMid tStart st2 (by dsimp only [tStart, lenMid]; omega)).2
              (Or.inl ⟨0, hB2_mode⟩)
            have hmid_A := (recInit_or_abort_run_stay (L := L) (F := F) K evalA evalB e t1 lenMid tStart st2 (by dsimp only [tStart, lenMid]; omega)).1
              (Or.inl ⟨mon, hA2_mode⟩)
            set stMid := frameRunFrom L F K evalA evalB e st2 tStart lenMid
            have ht4_eq : t1 + (1 + 2 * k + 1 + (2 * L + 2 - 2 * k)) = t1 + 2 * L + 4 := by omega
            have ht4_odd : ¬ ((t1 + 2 * L + 4) % 2 = 0) := by omega
            have ht4_leB : t1 + 2 * L + 4 ≤ (t1 + j0) + 2 * L + 1 := by omega
            have htxB : stMid.2.txBit L K evalB (t1 + 2 * L + 4) = true :=
              recInit_or_abort_tx_true L K evalB stMid.2 (t1 + j0) (t1 + 2 * L + 4) ht4_leB hmid_B
            have ht4_nle : ¬ (t1 + 2 * L + 4 ≤ t1 + 2 * L + 2) := by omega
            left
            have hmid_eq : frameRunFrom L F K evalA evalB e st2 (t1 + (1 + 2 * k + 1)) lenMid = stMid := by
              dsimp only [stMid, tStart]; congr 1
            have hrun_eq : frameRunFrom L F K evalA evalB e (frameRunFrom L F K evalA evalB e st2 (t1 + (1 + 2 * k + 1)) lenMid)
                (t1 + (1 + 2 * k + 1 + lenMid)) 1 =
                frameJointStep L F K evalA evalB stMid (t1 + 2 * L + 4) (e (t1 + 2 * L + 4)) := by
              rw [hmid_eq, ht4_eq]; simp [frameRunFrom]
            rw [hrun_eq]
            simp only [frameJointStep, ht4_odd, ↓reduceIte, htxB]
            rcases hmid_A with ⟨mA, hmA⟩ | hAab
            · cases e (t1 + 2 * L + 4) <;> simp [FramePartyState.stepRx, hmA, ht4_nle]
            · exact abort_sticky_rx L F K stMid.1 (t1 + 2 * L + 4) _ hAab

/-- Clean-frame erasure spacing predicate: no erasure in the last `2*L + 6` slots, and no two
erasures within distance `2*L + 6`. -/
def CleanFrameErasures (L F : ℕ) (e : ℕ → Bool) : Prop :=
  (∀ t, t < 2 * F → e t = true → t + 2 * L + 6 < 2 * F) ∧
  (∀ t₁ t₂, t₁ < t₂ → t₂ < 2 * F → e t₁ = true → e t₂ = true → t₁ + 2 * L + 6 < t₂)

/-- **Lemma 10 (`lem:zero-error-frame`, Zero-Error Frame Invariant for Theorem 4).**
For any `L ≥ 2`, `F`, mask `K`, valid transcript `z` (with `|τ₀| + 2F ≤ |z|`), and ANY erasure
pattern `e`:
1. If both parties finish with `ok_A = ok_B = true`, their outputs are identically equal,
   even-length, valid prefixes of `z` extending `τ₀`.
2. If `CleanFrameErasures L F e` holds, both parties finish with `ok_A = ok_B = true` and advance
   the transcript by at least `2*F - (2*L + 7) * E_frame - 2 * S_frame`. -/
theorem zero_error_frame_invariant {L F : ℕ} (hL : 2 ≤ L)
    (K : ℕ → Bool) {z tau0 : List Bool} {evalA evalB : List Bool → Bool}
    (heval : EvalsMatchTranscript z evalA evalB)
    (heven : Even tau0.length) (hpref : tau0 <+: z)
    (hlen : tau0.length + 2 * F ≤ z.length) (e : ℕ → Bool) :
    let stEnd := frameRunFrom L F K evalA evalB e
      (FramePartyState.init tau0, FramePartyState.init tau0) 0 (2 * F)
    let outA := frameOutput stEnd.1
    let outB := frameOutput stEnd.2
    (outA.1 = true ∧ outB.1 = true →
      outA.2 = outB.2 ∧ Even outA.2.length ∧ outA.2 <+: z ∧ tau0 <+: outA.2) ∧
    (CleanFrameErasures L F e →
      outA.1 = true ∧ outB.1 = true ∧
      outA.2.length + (2 * L + 7) * erasureCount e 0 (2 * F) +
        2 * frameStuffCount L F K evalA evalB e
          (FramePartyState.init tau0, FramePartyState.init tau0) 0 (2 * F) ≥
        tau0.length + 2 * F) := by
  classical
  -- Strong induction on `rem = 2 * F - t0` from any synchronized state `st` at `t0 ≤ 2 * F` with `tau0 <+: st.1.tau`!
  have hmain : ∀ (rem : ℕ), ∀ (t0 : ℕ) (st : FramePartyState × FramePartyState),
      t0 + rem = 2 * F →
      FrameSyncAt L z st.1 st.2 t0 →
      tau0 <+: st.1.tau →
      st.1.tau.length + rem ≤ z.length →
      let stEnd := frameRunFrom L F K evalA evalB e st t0 rem
      let outA := frameOutput stEnd.1
      let outB := frameOutput stEnd.2
      (outA.1 = true ∧ outB.1 = true →
        outA.2 = outB.2 ∧ Even outA.2.length ∧ outA.2 <+: z ∧ tau0 <+: outA.2) ∧
      (CleanFrameErasures L F e →
        outA.1 = true ∧ outB.1 = true ∧
        outA.2.length + (2 * L + 7) * erasureCount e t0 rem +
          2 * frameStuffCount L F K evalA evalB e st t0 rem +
          (if st.1.pairedSkipPending || st.2.pairedSkipPending then 1 else 0) ≥
          st.1.tau.length + rem) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro t0 st hsum hsync htau0_pref hlen_rem
      by_cases hnoer : ∀ j < rem, e (t0 + j) = false
      · -- Case 0: no erasure in `[t0, 2*F)`!
        have hrun := frameRunFrom_sync_no_erasure (F := F) hL K heval e st t0 rem hsync hlen_rem hnoer
        obtain ⟨hsyncEnd, hprefEnd, haccEnd⟩ := hrun
        set stEnd := frameRunFrom L F K evalA evalB e st t0 rem
        obtain ⟨hmA, hmB, htauE, hprefE, _, _, _, _, _, _, _, hparE, _, _⟩ := hsyncEnd
        have hlen_out : (frameOutput stEnd.1).2.length +
            (if stEnd.1.pairedSkipPending || stEnd.2.pairedSkipPending then 1 else 0) =
            stEnd.1.tau.length := by
          unfold frameOutput; dsimp only
          have h2F_even : (t0 + rem) % 2 = 0 := by omega
          by_cases hsk : (stEnd.1.pairedSkipPending || stEnd.2.pairedSkipPending) = true
          · simp only [hsk, ↓reduceIte] at hparE ⊢
            have hodd : stEnd.1.tau.length % 2 = 1 := by omega
            simp only [hodd, ↓reduceIte, List.length_dropLast]
            omega
          · have hsk_f : (stEnd.1.pairedSkipPending || stEnd.2.pairedSkipPending) = false := by
              cases h : (stEnd.1.pairedSkipPending || stEnd.2.pairedSkipPending) <;> simp_all
            simp only [hsk_f, Bool.false_eq_true, ↓reduceIte] at hparE ⊢
            have hev : ¬ (stEnd.1.tau.length % 2 = 1) := by omega
            simp [hev]
        have heven_out : Even (frameOutput stEnd.1).2.length := by
          unfold frameOutput; dsimp only
          by_cases hodd : stEnd.1.tau.length % 2 = 1
          · simp only [hodd, ↓reduceIte, List.length_dropLast]
            exact ⟨(stEnd.1.tau.length - 1) / 2, by omega⟩
          · simp only [hodd, ↓reduceIte]
            exact ⟨stEnd.1.tau.length / 2, by omega⟩
        have hpref_out : (frameOutput stEnd.1).2 <+: z := by
          unfold frameOutput; dsimp only
          split_ifs
          · exact (List.dropLast_prefix _).trans hprefE
          · exact hprefE
        have heq_out : (frameOutput stEnd.1).2 = (frameOutput stEnd.2).2 := by
          simp [frameOutput, htauE]
        have htau0_out : tau0 <+: (frameOutput stEnd.1).2 := by
          have htot : tau0 <+: stEnd.1.tau := htau0_pref.trans hprefEnd
          unfold frameOutput; dsimp only
          by_cases hodd : stEnd.1.tau.length % 2 = 1
          · simp only [hodd, ↓reduceIte]
            obtain ⟨suf, hsuf⟩ := htot
            cases hsuf_rev : suf.reverse with
            | nil =>
              have hsuf0 : suf = [] := by simpa using congrArg List.reverse hsuf_rev
              rw [hsuf0, List.append_nil] at hsuf
              obtain ⟨k, hk⟩ := heven
              rw [← hsuf] at hodd; omega
            | cons last rev_init =>
              have hsuf_eq : suf = rev_init.reverse ++ [last] := by
                have := congrArg List.reverse hsuf_rev
                simpa using this
              rw [hsuf_eq, ← List.append_assoc] at hsuf
              have hdrop : stEnd.1.tau.dropLast = tau0 ++ rev_init.reverse := by
                rw [← hsuf, List.dropLast_concat]
              rw [hdrop]; exact List.prefix_append _ _
          · simp only [hodd, ↓reduceIte]; exact htot
        have her0 : erasureCount e t0 rem = 0 := by
          have hgen : ∀ (n tA : ℕ), (∀ j < n, e (tA + j) = false) → erasureCount e tA n = 0 := by
            intro n; induction n with
            | zero => intro _ _; rfl
            | succ n ihn =>
              intro tA hn
              have h0 : e tA = false := by simpa using hn 0 (Nat.zero_lt_succ n)
              have hr : ∀ j < n, e (tA + 1 + j) = false := fun j hj => by
                have := hn (j + 1) (by omega); convert this using 2; omega
              simp [erasureCount, h0, ihn (tA + 1) hr]
          exact hgen rem t0 hnoer
        refine ⟨fun _ => ⟨heq_out, heven_out, hpref_out, htau0_out⟩, fun _ => ?_⟩
        refine ⟨by simp [frameOutput, hmA], by simp [frameOutput, hmB], ?_⟩
        rw [her0]; omega
      · -- Case 1: there exists a first erasure at `t1 = t0 + d` with `d < rem`!
        have hex : ∃ j, j < rem ∧ e (t0 + j) = true := by
          push Not at hnoer
          obtain ⟨j, hj, hne⟩ := hnoer
          exact ⟨j, hj, by cases h : e (t0 + j) <;> simp_all⟩
        let d := Nat.find hex
        have hd_spec := Nat.find_spec hex
        have hd_lt : d < rem := hd_spec.1
        have hd_er : e (t0 + d) = true := hd_spec.2
        have hd_min : ∀ j < d, e (t0 + j) = false := by
          intro j hj
          have hnot := Nat.find_min hex hj
          cases h : e (t0 + j)
          · rfl
          · exfalso; exact hnot ⟨lt_trans hj hd_lt, h⟩
        -- Advance erasure-free across `[t0, t0 + d)`
        have hpre := frameRunFrom_sync_no_erasure (F := F) hL K heval e st t0 d hsync (by omega) hd_min
        obtain ⟨hsync1, hpref1, hacc1⟩ := hpre
        set t1 := t0 + d
        set st1 := frameRunFrom L F K evalA evalB e st t0 d
        change st1.1.tau.length + 2 * frameStuffCount L F K evalA evalB e st t0 d +
          (if st.1.pairedSkipPending || st.2.pairedSkipPending then 1 else 0) =
          st.1.tau.length + d + (if st1.1.pairedSkipPending || st1.2.pairedSkipPending then 1 else 0) at hacc1
        have hrem_split : rem = d + (rem - d) := by omega
        have hlen1 : st1.1.tau.length + (rem - d) ≤ z.length := by
          have hle_step : ∀ (n tA : ℕ) (sA : FramePartyState × FramePartyState),
              FrameSyncAt L z sA.1 sA.2 tA → sA.1.tau.length + n ≤ z.length →
              (∀ j < n, e (tA + j) = false) →
              (frameRunFrom L F K evalA evalB e sA tA n).1.tau.length ≤ sA.1.tau.length + n := by
            intro n; induction n with
            | zero => intro _ _ _ _ _; simp [frameRunFrom]
            | succ n ihn =>
              intro tA sA hsA hlenA hnoA
              have he0 : e tA = false := by simpa using hnoA 0 (Nat.zero_lt_succ n)
              have hstep := frameJointStep_sync_no_erasure (F := F) hL K heval sA tA hsA (by omega)
              have hnoA1 : ∀ j < n, e (tA + 1 + j) = false := fun j hj => by
                have := hnoA (j + 1) (by omega); convert this using 2; omega
              have hih := ihn (tA + 1) _ hstep.1 (by omega) hnoA1
              simp only [frameRunFrom, he0]
              omega
          have hle1 : st1.1.tau.length ≤ st.1.tau.length + d := hle_step d t0 st hsync (by omega) hd_min
          omega
        by_cases hfit : t1 + 2 * L + 6 < 2 * F
        · -- Fits inside frame: check whether `(t1, t1 + 2*L + 6]` is erasure-free
          by_cases hclean1 : ∀ j, 1 ≤ j → j ≤ 2 * L + 6 → e (t1 + j) = false
          · -- Subcase 1a: clean recovery across `[t1, t1 + 2*L + 7)`!
            have hrec := frameRunFrom_recovery_clean (F := F) hL K heval e st1 t1 hsync1 (by omega) hfit hd_er hclean1
            obtain ⟨hsync2, hpref2, hlen_rec, hacc2, _, _⟩ := hrec
            set st2 := frameRunFrom L F K evalA evalB e st1 t1 (2 * L + 7)
            set rem2 := rem - d - (2 * L + 7)
            have hrem2_lt : rem2 < rem := by omega
            have hsum2 : (t1 + (2 * L + 7)) + rem2 = 2 * F := by omega
            have hlen2 : st2.1.tau.length + rem2 ≤ z.length := by omega
            obtain ⟨ih1, ih2⟩ := ih rem2 hrem2_lt (t1 + (2 * L + 7)) st2 hsum2 hsync2
              ((htau0_pref.trans hpref1).trans hpref2) hlen2
            have hrun_eq : frameRunFrom L F K evalA evalB e st t0 rem =
                frameRunFrom L F K evalA evalB e st2 (t1 + (2 * L + 7)) rem2 := by
              have hsp : rem = d + ((2 * L + 7) + rem2) := by omega
              rw [hsp, frameRunFrom_add, frameRunFrom_add]
            dsimp only
            rw [hrun_eq]
            refine ⟨ih1, fun hcl => ?_⟩
            obtain ⟨hokA, hokB, hadv2⟩ := ih2 hcl
            refine ⟨hokA, hokB, ?_⟩
            have her_split : erasureCount e t0 rem = erasureCount e t0 d + erasureCount e t1 (2 * L + 7) + erasureCount e (t1 + (2 * L + 7)) rem2 := by
              have hsp : rem = d + ((2 * L + 7) + rem2) := by omega
              rw [hsp, erasureCount_add, erasureCount_add]
              simp only [t1, add_assoc]
            have her_d : erasureCount e t0 d = 0 := by
              have hgen : ∀ (n tA : ℕ), (∀ j < n, e (tA + j) = false) → erasureCount e tA n = 0 := by
                intro n; induction n with
                | zero => intro _ _; rfl
                | succ n ihn =>
                  intro tA hn
                  have h0 : e tA = false := by simpa using hn 0 (Nat.zero_lt_succ n)
                  have hr : ∀ j < n, e (tA + 1 + j) = false := fun j hj => by
                    have := hn (j + 1) (by omega); convert this using 2; omega
                  simp [erasureCount, h0, ihn (tA + 1) hr]
              exact hgen d t0 hd_min
            have her_rec : erasureCount e t1 (2 * L + 7) = 1 := by
              have hsp : 2 * L + 7 = 1 + (2 * L + 6) := by omega
              rw [hsp, erasureCount_add]
              have h1 : erasureCount e t1 1 = 1 := by simp [erasureCount, hd_er]
              have h2 : erasureCount e (t1 + 1) (2 * L + 6) = 0 := by
                have hgen : ∀ (m : ℕ), m ≤ 2 * L + 6 → erasureCount e (t1 + 1) m = 0 := by
                  intro m; induction m with
                  | zero => intro _; rfl
                  | succ m ihm =>
                    intro hm
                    have hsp' : m + 1 = m + 1 := rfl
                    rw [erasureCount_add, ihm (by omega)]
                    have hem : e (t1 + 1 + m) = false := by
                      have := hclean1 (m + 1) (by omega) (by omega); convert this using 2; omega
                    simp [erasureCount, hem]
                exact hgen (2 * L + 6) le_rfl
              omega
            have hst_split : frameStuffCount L F K evalA evalB e st t0 rem =
                frameStuffCount L F K evalA evalB e st t0 d +
                frameStuffCount L F K evalA evalB e st1 t1 (2 * L + 7) +
                frameStuffCount L F K evalA evalB e st2 (t1 + (2 * L + 7)) rem2 := by
              have hsp : rem = d + ((2 * L + 7) + rem2) := by omega
              rw [hsp, frameStuffCount_add, frameStuffCount_add]
              simp only [t1, st1, st2, add_assoc]
            have hst_rec : frameStuffCount L F K evalA evalB e st1 t1 (2 * L + 7) ≥
                (if (if t1 % 2 = 0 then
                    st1.1.mode = .normal ∧ !st1.1.pairedSkipPending ∧ st1.1.own = L - 1
                  else
                    st1.2.mode = .normal ∧ !st1.2.pairedSkipPending ∧ st1.2.own = L - 1)
                then 1 else 0) := by
              have hsp : 2 * L + 7 = 1 + (2 * L + 6) := by omega
              rw [hsp, frameStuffCount_add]
              simp only [frameStuffCount, add_zero]
              omega
            change st2.1.tau.length + 2 * (if
                (if t1 % 2 = 0 then
                  st1.1.mode = .normal ∧ !st1.1.pairedSkipPending ∧ st1.1.own = L - 1
                else
                  st1.2.mode = .normal ∧ !st1.2.pairedSkipPending ∧ st1.2.own = L - 1)
                then 1 else 0) +
              (if st1.1.pairedSkipPending || st1.2.pairedSkipPending then 1 else 0) ≥
              st1.1.tau.length + (if st2.1.pairedSkipPending || st2.2.pairedSkipPending then 1 else 0) at hacc2
            rw [her_split, her_d, her_rec, hst_split]
            simp only [zero_add, mul_add, mul_one]
            have hrem2_def : rem = d + (2 * L + 7) + rem2 := by dsimp [rem2]; omega
            have h1 := hacc1; have h2 := hacc2; have h3 := hadv2; have h4 := hst_rec
            omega
          · -- Subcase 1b: double erasure in `(t1, t1 + 2*L + 6]`!
            have hdouble : ∃ j, 1 ≤ j ∧ j ≤ 2 * L + 6 ∧ e (t1 + j) = true := by
              push Not at hclean1
              obtain ⟨j, hj1, hj2, hne⟩ := hclean1
              exact ⟨j, hj1, hj2, by cases h : e (t1 + j); exact absurd h hne; rfl⟩
            have hab := frameRunFrom_recovery_double_erasure (F := F) (evalA := evalA) (evalB := evalB) hL K e st1 t1 hsync1 hfit hd_er hdouble
            have hsp : rem = d + ((2 * L + 7) + (rem - d - (2 * L + 7))) := by omega
            dsimp only
            rw [hsp, frameRunFrom_add, frameRunFrom_add]
            have habEnd := abort_sticky_run L F K evalA evalB e
              (frameRunFrom L F K evalA evalB e st1 t1 (2 * L + 7))
              (t1 + (2 * L + 7)) (rem - d - (2 * L + 7)) hab
            refine ⟨fun ⟨hA, hB⟩ => ?_, fun hcl => ?_⟩
            · exfalso
              simp only [st1, t1] at habEnd
              rcases habEnd with h | h
              · simp [frameOutput, h] at hA
              · simp [frameOutput, h] at hB
            · exfalso
              obtain ⟨j, hj1, hj2, hj_er⟩ := hdouble
              have := hcl.2 t1 (t1 + j) (by omega) (by omega) hd_er hj_er
              omega
        · -- `t1 + 2*L + 6 ≥ 2*F`: listener immediately enters `abort` at `t1`!
          have hsp : rem = d + (1 + (rem - d - 1)) := by omega
          dsimp only
          rw [hsp, frameRunFrom_add, frameRunFrom_add]
          have hab1 : (frameRunFrom L F K evalA evalB e st1 t1 1).1.mode = .abort ∨
              (frameRunFrom L F K evalA evalB e st1 t1 1).2.mode = .abort := by
            obtain ⟨hmA1, hmB1, _⟩ := hsync1
            simp only [frameRunFrom, hd_er, frameJointStep]
            by_cases hte : t1 % 2 = 0
            · right; simp [hte, FramePartyState.stepRx, hmB1, show t1 + 2 * L + 6 ≥ 2 * F by omega]
            · left; simp [hte, FramePartyState.stepRx, hmA1, show t1 + 2 * L + 6 ≥ 2 * F by omega]
          have habEnd := abort_sticky_run L F K evalA evalB e
            (frameRunFrom L F K evalA evalB e st1 t1 1) (t1 + 1) (rem - d - 1) hab1
          refine ⟨fun ⟨hA, hB⟩ => ?_, fun hcl => ?_⟩
          · exfalso
            simp only [st1, t1] at habEnd
            rcases habEnd with h | h
            · simp [frameOutput, h] at hA
            · simp [frameOutput, h] at hB
          · exfalso
            have := hcl.1 t1 (by omega) hd_er
            omega
  have h0 := hmain (2 * F) 0 (FramePartyState.init tau0, FramePartyState.init tau0) (by omega)
    (frameSync_init hL heven hpref) (List.prefix_refl _) hlen
  refine ⟨h0.1, fun hcl => ?_⟩
  obtain ⟨hA, hB, hadv⟩ := h0.2 hcl
  simp only [FramePartyState.init, Bool.false_or, Bool.false_eq_true, ↓reduceIte, add_zero] at hadv
  exact ⟨hA, hB, hadv⟩

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
