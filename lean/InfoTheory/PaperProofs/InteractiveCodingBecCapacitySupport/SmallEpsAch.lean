import Mathlib.Analysis.SpecialFunctions.Log.Base
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.ZeroErrorFrame
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Mod3Sync
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Derand

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Theorem 4 (`thm:small-eps-ach`): Self-Contained Small-`ε` Achievability
`C_int(ε) ≥ 1 - 24 * ε * log_2(1 / ε)` for `ε ∈ (0, 2^{-12})`. -/

/-! #### 1. Frame-and-Checkpoint Strategy (combining Lemmas 10 and 11) -/

/-- Checkpoint encoding of `CheckpointMsg` (`eMod3 ∈ {0, 1, 2}`, `ok : Bool`) into 3 bits:
bit 0 = `decide (eMod3 = 1)`, bit 1 = `decide (eMod3 = 2)`, bit 2 = `ok`. -/
def encodeCkptBit (msg : CheckpointMsg) (j : Fin 3) : Bool :=
  match j.val with
  | 0 => decide (msg.eMod3 = 1)
  | 1 => decide (msg.eMod3 = 2)
  | _ => msg.ok

/-- 12-slot 4-fold repetition encoding of `CheckpointMsg`: slot `s ∈ Fin 12` sends bit `s / 4`. -/
def encodeCkpt12 (msg : CheckpointMsg) (s : Fin 12) : Bool :=
  encodeCkptBit msg ⟨s.val / 4, by omega⟩

/-- Decode 12-slot 4-fold repetition observation into `Option CheckpointMsg`. -/
def decodeCkpt12 (obs : Fin 12 → Option Bool) : Option CheckpointMsg :=
  let getBit (j : Fin 3) : Option Bool :=
    match obs ⟨4 * j.val, by omega⟩, obs ⟨4 * j.val + 1, by omega⟩,
          obs ⟨4 * j.val + 2, by omega⟩, obs ⟨4 * j.val + 3, by omega⟩ with
    | some b, _, _, _ => some b
    | none, some b, _, _ => some b
    | none, none, some b, _ => some b
    | none, none, none, some b => some b
    | none, none, none, none => none
  match getBit 0, getBit 1, getBit 2 with
  | some b0, some b1, some ok =>
    let eMod3 := if b0 then 1 else if b1 then 2 else 0
    some ⟨eMod3, ok⟩
  | _, _, _ => none

/-- A 12-slot checkpoint channel erasure vector `er : Fin 12 → Bool` succeeds iff every bit
`j ∈ Fin 3` has at least one unerased copy among `{4*j, 4*j+1, 4*j+2, 4*j+3}`. -/
def ckpt12Good (er : Fin 12 → Bool) : Prop :=
  ∀ j : Fin 3, ∃ k : Fin 4, er ⟨4 * j.val + k.val, by omega⟩ = false

theorem decodeCkpt12_of_good (msg : CheckpointMsg)
    (er : Fin 12 → Bool) (hgood : ckpt12Good er) :
    decodeCkpt12 (fun s => if er s then none else some (encodeCkpt12 msg s)) = some msg := by
  have hbit (j : Fin 3) :
      (match (if er ⟨4 * j.val, by omega⟩ then none else some (encodeCkpt12 msg ⟨4 * j.val, by omega⟩)),
             (if er ⟨4 * j.val + 1, by omega⟩ then none else some (encodeCkpt12 msg ⟨4 * j.val + 1, by omega⟩)),
             (if er ⟨4 * j.val + 2, by omega⟩ then none else some (encodeCkpt12 msg ⟨4 * j.val + 2, by omega⟩)),
             (if er ⟨4 * j.val + 3, by omega⟩ then none else some (encodeCkpt12 msg ⟨4 * j.val + 3, by omega⟩)) with
       | some b, _, _, _ => some b
       | none, some b, _, _ => some b
       | none, none, some b, _ => some b
       | none, none, none, some b => some b
       | none, none, none, none => none) = some (encodeCkptBit msg j) := by
    have h0 : encodeCkpt12 msg ⟨4 * j.val, by omega⟩ = encodeCkptBit msg j := by
      simp [encodeCkpt12, show (4 * j.val) / 4 = j.val by omega]
    have h1 : encodeCkpt12 msg ⟨4 * j.val + 1, by omega⟩ = encodeCkptBit msg j := by
      simp [encodeCkpt12, show (4 * j.val + 1) / 4 = j.val by omega]
    have h2 : encodeCkpt12 msg ⟨4 * j.val + 2, by omega⟩ = encodeCkptBit msg j := by
      simp [encodeCkpt12, show (4 * j.val + 2) / 4 = j.val by omega]
    have h3 : encodeCkpt12 msg ⟨4 * j.val + 3, by omega⟩ = encodeCkptBit msg j := by
      simp [encodeCkpt12, show (4 * j.val + 3) / 4 = j.val by omega]
    rw [h0, h1, h2, h3]
    obtain ⟨k, hk⟩ := hgood j
    cases h_e0 : er ⟨4 * j.val, by omega⟩ <;>
    cases h_e1 : er ⟨4 * j.val + 1, by omega⟩ <;>
    cases h_e2 : er ⟨4 * j.val + 2, by omega⟩ <;>
    cases h_e3 : er ⟨4 * j.val + 3, by omega⟩ <;>
    simp_all
    fin_cases k <;> simp_all
  unfold decodeCkpt12
  dsimp only
  rw [hbit 0, hbit 1, hbit 2]
  simp only [encodeCkptBit]
  rcases msg with ⟨eMod3, ok⟩
  fin_cases eMod3 <;> simp

/-- If `¬ ckpt12Good er`, then `decodeCkpt12` returns `none`. -/
theorem decodeCkpt12_of_not_good (msg : CheckpointMsg) (er : Fin 12 → Bool) (hg : ¬ ckpt12Good er) :
    decodeCkpt12 (fun s => if er s then none else some (encodeCkpt12 msg s)) = none := by
  unfold ckpt12Good at hg; push_neg at hg
  obtain ⟨j, hj⟩ := hg
  have hnone :
      (match (if er ⟨4 * j.val, by omega⟩ then none else some (encodeCkpt12 msg ⟨4 * j.val, by omega⟩)),
             (if er ⟨4 * j.val + 1, by omega⟩ then none else some (encodeCkpt12 msg ⟨4 * j.val + 1, by omega⟩)),
             (if er ⟨4 * j.val + 2, by omega⟩ then none else some (encodeCkpt12 msg ⟨4 * j.val + 2, by omega⟩)),
             (if er ⟨4 * j.val + 3, by omega⟩ then none else some (encodeCkpt12 msg ⟨4 * j.val + 3, by omega⟩)) with
       | some b, _, _, _ => some b
       | none, some b, _, _ => some b
       | none, none, some b, _ => some b
       | none, none, none, some b => some b
       | none, none, none, none => none) = none := by
    have h0 : er ⟨4 * j.val, by omega⟩ = true := by have := hj 0; cases h : er _ <;> simp_all
    have h1 : er ⟨4 * j.val + 1, by omega⟩ = true := by have := hj 1; cases h : er _ <;> simp_all
    have h2 : er ⟨4 * j.val + 2, by omega⟩ = true := by have := hj 2; cases h : er _ <;> simp_all
    have h3 : er ⟨4 * j.val + 3, by omega⟩ = true := by have := hj 3; cases h : er _ <;> simp_all
    simp [h0, h1, h2, h3]
  unfold decodeCkpt12; dsimp only
  fin_cases j
  · simp only [Fin.zero_eta, Fin.val_zero, mul_zero, zero_add] at hnone ⊢
    rw [hnone]
  · simp only [Fin.mk_one, Fin.val_one, mul_one] at hnone ⊢
    rw [hnone]; simp
  · simp only [Fin.reduceFinMk, Fin.val_two] at hnone ⊢
    rw [hnone]; simp

/-- Either `decodeCkpt12` returns `none` or it returns `some msg` (zero-error erasure decoding!). -/
theorem decodeCkpt12_sound (msg : CheckpointMsg) (er : Fin 12 → Bool) :
    decodeCkpt12 (fun s => if er s then none else some (encodeCkpt12 msg s)) = none ∨
    decodeCkpt12 (fun s => if er s then none else some (encodeCkpt12 msg s)) = some msg := by
  by_cases hg : ckpt12Good er
  · exact Or.inr (decodeCkpt12_of_good msg er hg)
  · exact Or.inl (decodeCkpt12_of_not_good msg er hg)

/-- Single-party Data Phase execution across `t` slots (`0 ≤ t ≤ 2*F`) given own party index
(`party = false` for Alice, `true` for Bob) and received observations `obs : Fin t → Option Bool`. -/
def runPartyDataPhase (L F : ℕ) (K : ℕ → Bool) (party : Bool) (evalOwn : List Bool → Bool)
    (initTau : List Bool) : (t : ℕ) → (Fin t → Option Bool) → FramePartyState
  | 0, _ => FramePartyState.init initTau
  | t + 1, obs =>
    let prev := runPartyDataPhase L F K party evalOwn initTau t (fun i => obs ⟨i.val, by omega⟩)
    if decide (t % 2 = 1) = party then
      prev.stepTx L K evalOwn t
    else
      prev.stepRx L F K t (obs ⟨t, by omega⟩)

/-- Run `r` completed frames of length `frameLen = 2 * F + 24` for a single party. -/
def runPartyFrames (L F : ℕ) (K : ℕ → Bool) (party : Bool) (evalOwn : List Bool → Bool) :
    (r : ℕ) → (Fin ((2 * F + 24) * r) → Option Bool) → PartyCommitState
  | 0, _ => ⟨0, [], .ready, []⟩
  | r + 1, hist =>
    let prev := runPartyFrames L F K party evalOwn r (fun i => hist ⟨i.val, by nlinarith [i.isLt]⟩)
    let base := (2 * F + 24) * r
    let dataObs : Fin (2 * F) → Option Bool := fun j => hist ⟨base + j.val, by
      dsimp only [base]; nlinarith [j.isLt]⟩
    let (ok, cand) :=
      if prev.mode = .ready then
        frameOutput (runPartyDataPhase L F K party evalOwn prev.tau (2 * F) dataObs)
      else
        (false, prev.tau)
    let ckptObs : Fin 12 → Option Bool := fun s =>
      let offset := if party = false then 2 * s.val + 1 else 2 * s.val
      hist ⟨base + 2 * F + offset, by
        have hs := s.isLt
        dsimp only [base, offset]
        split_ifs <;> nlinarith⟩
    prev.step ok cand (decodeCkpt12 ckptObs)

/-- Eval function for `treeProtocol T` padded with `false` past `T`. -/
def evalTreePadded (T : ℕ) (party : Bool) (x : TreeInput T 0) (y : TreeInput T 1)
    (pref : List Bool) : Bool :=
  if h : pref.length < T then
    let v : Fin pref.length → Bool := fun j => pref[j.val]'j.isLt
    if hpar : pref.length % 2 = 0 then
      if party = false then x ⟨⟨pref.length, h⟩, hpar⟩ v else false
    else
      if party = true then y ⟨⟨pref.length, h⟩, by dsimp; omega⟩ v else false
  else false

/-- Padded `T + 2*F`-bit transcript list for `treeProtocol T`. -/
def paddedTreeList (T pad : ℕ) (x : TreeInput T 0) (y : TreeInput T 1) : List Bool :=
  List.ofFn (fun i : Fin T => (treeProtocol T).transcript x y i) ++ List.replicate pad false

private theorem prefix_castLE_eq {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T) (x : X) (y : Y)
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ T) (i : Fin k) :
    p.prefix x y m hm (Fin.castLE hkm i) = p.prefix x y k (hkm.trans hm) i := by
  induction m with
  | zero => exact Fin.elim0 (Fin.castLE hkm i)
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hl
    · rfl
    · rw [AlternatingProtocol.prefix]
      have hcast : Fin.castLE hkm i = (Fin.castLE (Nat.le_of_lt_succ hl) i).castSucc := rfl
      rw [hcast]
      exact (Fin.lastCases_castSucc (Fin.castLE (Nat.le_of_lt_succ hl) i)).trans
        (ih (Nat.le_of_lt_succ hl) (Nat.le_of_succ_le hm))

private theorem transcript_step_eq {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T) (x : X) (y : Y)
    (t : Fin T) :
    p.transcript x y t =
      if t.val % 2 = 0 then p.alice t x (p.prefix x y t.val t.isLt.le)
      else p.bob t y (p.prefix x y t.val t.isLt.le) := by
  have h1 := prefix_castLE_eq p x y t.isLt le_rfl (Fin.last t.val)
  change p.transcript x y t = p.prefix x y (t.val + 1) t.isLt (Fin.last t.val) at h1
  rw [h1, AlternatingProtocol.prefix]
  simp

theorem evalTreePadded_matches (T pad : ℕ) (x : TreeInput T 0) (y : TreeInput T 1) :
    EvalsMatchTranscript (paddedTreeList T pad x y)
      (evalTreePadded T false x y) (evalTreePadded T true x y) := by
  intro pref hpref hlen
  have hlen_z : (paddedTreeList T pad x y).length = T + pad := by simp [paddedTreeList]
  constructor
  · intro hev
    unfold evalTreePadded
    by_cases hlt : pref.length < T
    · simp only [hlt, ↓reduceDIte, hev, ↓reduceIte]
      have hidx : (paddedTreeList T pad x y)[pref.length]'hlen =
          (treeProtocol T).transcript x y ⟨pref.length, hlt⟩ := by
        simp only [paddedTreeList]
        rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      rw [hidx]
      have hstep := transcript_step_eq (treeProtocol T) x y ⟨pref.length, hlt⟩
      rw [hstep]
      simp only [hev, ↓reduceIte, treeProtocol, ↓reduceDIte]
      congr 1; funext j
      obtain ⟨suf, hsuf⟩ := hpref
      have h1 : pref[j.val]'j.isLt = (paddedTreeList T pad x y)[j.val]'(by omega) := by
        have h' : (pref ++ suf)[j.val]'(by simp; omega) = pref[j.val]'j.isLt := List.getElem_append_left j.isLt
        simpa [hsuf] using h'.symm
      rw [h1]
      simp only [paddedTreeList]
      rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      exact prefix_castLE_eq (treeProtocol T) x y hlt.le le_rfl j
    · simp only [hlt, ↓reduceDIte]
      simp only [paddedTreeList]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  · intro hodd
    have hne0 : ¬ (pref.length % 2 = 0) := by omega
    unfold evalTreePadded
    by_cases hlt : pref.length < T
    · simp only [hlt, ↓reduceDIte, hne0, ↓reduceIte]
      have hidx : (paddedTreeList T pad x y)[pref.length]'hlen =
          (treeProtocol T).transcript x y ⟨pref.length, hlt⟩ := by
        simp only [paddedTreeList]
        rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      rw [hidx]
      have hstep := transcript_step_eq (treeProtocol T) x y ⟨pref.length, hlt⟩
      rw [hstep]
      simp only [hne0, ↓reduceIte, treeProtocol, hodd, ↓reduceDIte]
      congr 1; funext j
      obtain ⟨suf, hsuf⟩ := hpref
      have h1 : pref[j.val]'j.isLt = (paddedTreeList T pad x y)[j.val]'(by omega) := by
        have h' : (pref ++ suf)[j.val]'(by simp; omega) = pref[j.val]'j.isLt := List.getElem_append_left j.isLt
        simpa [hsuf] using h'.symm
      rw [h1]
      simp only [paddedTreeList]
      rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      exact prefix_castLE_eq (treeProtocol T) x y hlt.le le_rfl j
    · simp only [hlt, ↓reduceDIte]
      simp only [paddedTreeList]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- Full shared-mask `OrderedStrategy` of length `N` (with `Rtot = N / (2 * F + 24)` active frames,
and trailing padding slots if `N` is not a multiple of `2 * F + 24`). -/
def frameCheckpointStrategy (L F T N : ℕ) (K : Fin (T + 2 * F) → Bool) :
    OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N where
  schedule := fun t => decide (t.val % 2 = 1)
  alice t x hist :=
    let frameLen := 2 * F + 24
    let r := t.val / frameLen
    let pos := t.val % frameLen
    let Kfn : ℕ → Bool := fun i => if h : i < T + 2 * F then K ⟨i, h⟩ else false
    let prevHist : Fin (frameLen * r) → Option Bool := fun i =>
      hist ⟨i.val, lt_of_lt_of_le i.isLt (by
        dsimp only [r, frameLen]; exact Nat.mul_div_le t.val (2 * F + 24))⟩
    let evalA : List Bool → Bool := fun pref =>
      if h : pref.length < T then
        if hpar : pref.length % 2 = 0 then
          x ⟨⟨pref.length, h⟩, hpar⟩ (fun j => pref[j.val]'j.isLt)
        else false
      else false
    let stPrev := runPartyFrames L F Kfn false evalA r prevHist
    if hpos : pos < 2 * F then
      if stPrev.mode = .ready then
        let dataObs : Fin pos → Option Bool := fun j =>
          hist ⟨frameLen * r + j.val, by
            have := Nat.div_add_mod t.val frameLen
            dsimp only [r, pos, frameLen] at this ⊢; omega⟩
        let dp := runPartyDataPhase L F Kfn false evalA stPrev.tau pos dataObs
        dp.txBit L Kfn evalA pos
      else false
    else
      let dataObs : Fin (2 * F) → Option Bool := fun j =>
        hist ⟨frameLen * r + j.val, by
          have := Nat.div_add_mod t.val frameLen
          dsimp only [r, pos, frameLen] at this hpos ⊢; omega⟩
      let ok :=
        if stPrev.mode = .ready then
          (frameOutput (runPartyDataPhase L F Kfn false evalA stPrev.tau (2 * F) dataObs)).1
        else false
      let sIdx : Fin 12 := ⟨(pos - 2 * F) / 2, by
        have hlt : pos < 2 * F + 24 := Nat.mod_lt t.val (by omega)
        omega⟩
      encodeCkpt12 (stPrev.msg ok) sIdx
  bob t y hist :=
    let frameLen := 2 * F + 24
    let r := t.val / frameLen
    let pos := t.val % frameLen
    let Kfn : ℕ → Bool := fun i => if h : i < T + 2 * F then K ⟨i, h⟩ else false
    let prevHist : Fin (frameLen * r) → Option Bool := fun i =>
      hist ⟨i.val, lt_of_lt_of_le i.isLt (by
        dsimp only [r, frameLen]; exact Nat.mul_div_le t.val (2 * F + 24))⟩
    let evalB : List Bool → Bool := fun pref =>
      if h : pref.length < T then
        if hpar : pref.length % 2 = 1 then
          y ⟨⟨pref.length, h⟩, hpar⟩ (fun j => pref[j.val]'j.isLt)
        else false
      else false
    let stPrev := runPartyFrames L F Kfn true evalB r prevHist
    if hpos : pos < 2 * F then
      if stPrev.mode = .ready then
        let dataObs : Fin pos → Option Bool := fun j =>
          hist ⟨frameLen * r + j.val, by
            have := Nat.div_add_mod t.val frameLen
            dsimp only [r, pos, frameLen] at this ⊢; omega⟩
        let dp := runPartyDataPhase L F Kfn true evalB stPrev.tau pos dataObs
        dp.txBit L Kfn evalB pos
      else false
    else
      let dataObs : Fin (2 * F) → Option Bool := fun j =>
        hist ⟨frameLen * r + j.val, by
          have := Nat.div_add_mod t.val frameLen
          dsimp only [r, pos, frameLen] at this hpos ⊢; omega⟩
      let ok :=
        if stPrev.mode = .ready then
          (frameOutput (runPartyDataPhase L F Kfn true evalB stPrev.tau (2 * F) dataObs)).1
        else false
      let sIdx : Fin 12 := ⟨(pos - 2 * F) / 2, by
        have hlt : pos < 2 * F + 24 := Nat.mod_lt t.val (by omega)
        omega⟩
      encodeCkpt12 (stPrev.msg ok) sIdx
  decodeAlice x hist :=
    let frameLen := 2 * F + 24
    let Rtot := N / frameLen
    let Kfn : ℕ → Bool := fun i => if h : i < T + 2 * F then K ⟨i, h⟩ else false
    let evalA : List Bool → Bool := fun pref =>
      if h : pref.length < T then
        if hpar : pref.length % 2 = 0 then
          x ⟨⟨pref.length, h⟩, hpar⟩ (fun j => pref[j.val]'j.isLt)
        else false
      else false
    let stEnd := runPartyFrames L F Kfn false evalA Rtot
      (fun i => hist ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_div_le N frameLen)⟩)
    fun i => stEnd.tau.getD i.val false
  decodeBob y hist :=
    let frameLen := 2 * F + 24
    let Rtot := N / frameLen
    let Kfn : ℕ → Bool := fun i => if h : i < T + 2 * F then K ⟨i, h⟩ else false
    let evalB : List Bool → Bool := fun pref =>
      if h : pref.length < T then
        if hpar : pref.length % 2 = 1 then
          y ⟨⟨pref.length, h⟩, hpar⟩ (fun j => pref[j.val]'j.isLt)
        else false
      else false
    let stEnd := runPartyFrames L F Kfn true evalB Rtot
      (fun i => hist ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_div_le N frameLen)⟩)
    fun i => stEnd.tau.getD i.val false

/-! #### 2. Channel-only good-frame event and 1-dependent Chebyshev concentration -/

/-- Erasure pattern restricted to the `2*F` Data Phase slots of frame `r`. -/
def frameDataErasures (F N : ℕ) (e : Fin N → Bool) (r : ℕ) (t : ℕ) : Bool :=
  if h : (2 * F + 24) * r + t < N then e ⟨(2 * F + 24) * r + t, h⟩ else false

/-- Erasure pattern restricted to Alice's 12 checkpoint slots of frame `r` (even offsets in `[2F, 2F+24)`). -/
def frameCkptA (F N : ℕ) (e : Fin N → Bool) (r : ℕ) (s : Fin 12) : Bool :=
  if h : (2 * F + 24) * r + 2 * F + 2 * s.val < N then
    e ⟨(2 * F + 24) * r + 2 * F + 2 * s.val, h⟩
  else false

/-- Erasure pattern restricted to Bob's 12 checkpoint slots of frame `r` (odd offsets in `[2F, 2F+24)`). -/
def frameCkptB (F N : ℕ) (e : Fin N → Bool) (r : ℕ) (s : Fin 12) : Bool :=
  if h : (2 * F + 24) * r + 2 * F + 2 * s.val + 1 < N then
    e ⟨(2 * F + 24) * r + 2 * F + 2 * s.val + 1, h⟩
  else false

/-- Clean frame predicate: Data Phase is clean (`CleanFrameErasures`) AND both checkpoints succeed. -/
def isCleanFrame (L F N : ℕ) (e : Fin N → Bool) (r : ℕ) : Prop :=
  CleanFrameErasures L F (frameDataErasures F N e r) ∧
  ckpt12Good (frameCkptA F N e r) ∧
  ckpt12Good (frameCkptB F N e r)

/-- Strongly good frame predicate (`r ∈ G(E)`): both checkpoints in frame `r - 1` succeeded
(vacuous for `r = 0`) AND `isCleanFrame L F N e r` holds. -/
def isStrongGoodFrame (L F N : ℕ) (e : Fin N → Bool) (r : ℕ) : Prop :=
  (r = 0 ∨ (ckpt12Good (frameCkptA F N e (r - 1)) ∧ ckpt12Good (frameCkptB F N e (r - 1)))) ∧
  isCleanFrame L F N e r

/-- Channel-only advance credit `X_r(e) := 1_{r ∈ G(E)} * (2F - (6L + 21) * E_{frame, r})`. -/
noncomputable def frameCredit (L F N : ℕ) (e : Fin N → Bool) (r : ℕ) : ℝ :=
  if isStrongGoodFrame L F N e r then
    (2 * F : ℝ) - (6 * L + 21 : ℝ) * (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ)
  else 0

/-- Mask-only bit-stuffing upper bound `S_tot(z, K)`: number of indices `i ∈ [2*(L-1), T + 2F)`
whose `L - 1` preceding same-parity bits all satisfy `z_j ⊕ K_j = 1`. -/
def maskStuffCount (L F T : ℕ) (z : Fin T → Bool) (K : Fin (T + 2 * F) → Bool) : ℕ :=
  let zPad : Fin (T + 2 * F) → Bool := fun i => if h : i.val < T then z ⟨i.val, h⟩ else false
  (Finset.univ.filter fun i : Fin (T + 2 * F) =>
    2 * (L - 1) ≤ i.val ∧
    ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true).card

/-! #### 3. Parameter arithmetic for `ε ∈ (0, 2^{-12})` -/

/-- Exact arithmetic check for Theorem 4:
for `ε ∈ (0, 2^{-12})`, `L = ⌈log_2(1/ε)⌉ + 6`, `F = ⌈1/ε⌉`,
`(1 - (12.02 * L + 39.06) * ε - 12 * ε^4) / ((1 + 12 * ε) * (1 + ε / 8)) > 1 - 24 * ε * log_2(1 / ε)`. -/
theorem small_eps_rate_margin {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-12 : ℤ)) :
    let L : ℕ := Nat.ceil (Real.logb 2 (1 / ε)) + 6
    let R0 : ℝ := (1 - (12.02 * (L : ℝ) + 39.06) * ε - 12 * ε ^ 4) / ((1 + 12 * ε) * (1 + ε / 8))
    1 - 24 * ε * Real.logb 2 (1 / ε) < R0 ∧ R0 < 1 := by
  intro L R0
  have hε_small : ε < 1 / 4096 := by
    have hpow : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
    rwa [hpow] at hε1
  have hlog_ge12 : 12 < Real.logb 2 (1 / ε) := by
    have h4096 : (4096 : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε0]; linarith
    have hlog4096 : Real.logb 2 (4096 : ℝ) = 12 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [← hlog4096]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) h4096
  have hL_lt : (L : ℝ) < Real.logb 2 (1 / ε) + 7 := by
    have hceil : (Nat.ceil (Real.logb 2 (1 / ε)) : ℝ) < Real.logb 2 (1 / ε) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    dsimp [L]; push_cast; linarith
  have hL_ge : (18 : ℝ) ≤ (L : ℝ) := by
    have hceil : 12 ≤ Nat.ceil (Real.logb 2 (1 / ε)) := by
      have h1 : (12 : ℝ) ≤ (Nat.ceil (Real.logb 2 (1 / ε)) : ℝ) :=
        le_trans hlog_ge12.le (Nat.le_ceil _)
      exact_mod_cast h1
    dsimp [L]; exact_mod_cast (show 18 ≤ Nat.ceil (Real.logb 2 (1 / ε)) + 6 by omega)
  have hden_pos : 0 < (1 + 12 * ε) * (1 + ε / 8) := by positivity
  have hR0_lt1 : R0 < 1 := by
    dsimp [R0]; rw [div_lt_one hden_pos]
    have hε4 : 0 < ε ^ 4 := pow_pos hε0 4
    nlinarith
  have hR0_gt : 1 - 24 * ε * Real.logb 2 (1 / ε) < R0 := by
    dsimp [R0]; rw [lt_div_iff₀ hden_pos]
    -- `(1 - 24 ε log) * (1 + 12.125 ε + 1.5 ε^2) < 1 - (8.02 (log + 7) + 25.06) ε - 12 ε^4`
    -- Equivalently: `24 ε log > (8.02 log + 81.2 + 12.125 + 1.5 ε) ε + 12 ε^4` (since `log > 12` and `ε < 1/4096`)!
    have hε2 : ε ^ 2 < ε / 4096 := by nlinarith
    have hε4 : ε ^ 4 < ε / 4096 := by
      have h1 : ε ^ 2 < 1 := by nlinarith
      have h2 : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
      nlinarith [sq_nonneg ε]
    have hprod_pos : 0 < ε * Real.logb 2 (1 / ε) := mul_pos hε0 (by linarith)
    nlinarith
  exact ⟨hR0_gt, hR0_lt1⟩

/-! #### 4. Frame-by-frame coupling & bit-stuffing injection -/

/-- Couple `runPartyDataPhase` of Alice and Bob over `t` slots (`0 ≤ t ≤ 2*F`) with `frameRunFrom`! -/
private theorem runPartyDataPhase_eq_frameRunFrom (L F : ℕ) (K : ℕ → Bool)
    (evalA evalB : List Bool → Bool) (tau0 : List Bool) (e : ℕ → Bool) :
    ∀ t : ℕ,
      let st := frameRunFrom L F K evalA evalB e (FramePartyState.init tau0, FramePartyState.init tau0) 0 t
      let obsA : Fin t → Option Bool := fun i =>
        if e i.val then none else
          let prev := frameRunFrom L F K evalA evalB e (FramePartyState.init tau0, FramePartyState.init tau0) 0 i.val
          some (if i.val % 2 = 0 then prev.1.txBit L K evalA i.val else prev.2.txBit L K evalB i.val)
      (runPartyDataPhase L F K false evalA tau0 t obsA,
       runPartyDataPhase L F K true evalB tau0 t obsA) = st := by
  intro t
  induction t with
  | zero => simp [runPartyDataPhase, frameRunFrom]
  | succ t ih =>
    -- Express `frameRunFrom ... 0 (t + 1)` as `frameJointStep ... (frameRunFrom ... 0 t) t (e t)`!
    have hstep : ∀ (n : ℕ) (st0 : FramePartyState × FramePartyState),
        frameRunFrom L F K evalA evalB e st0 0 (n + 1) =
        frameJointStep L F K evalA evalB (frameRunFrom L F K evalA evalB e st0 0 n) n (e n) := by
      intro n st0
      have h1 : n + 1 = n + 1 := rfl
      rw [frameRunFrom_add]
      simp [frameRunFrom]
    rw [hstep]
    unfold runPartyDataPhase
    dsimp only
    have hprevA : runPartyDataPhase L F K false evalA tau0 t (fun i =>
        if e i.val then none else
          let prev := frameRunFrom L F K evalA evalB e (FramePartyState.init tau0, FramePartyState.init tau0) 0 i.val
          some (if i.val % 2 = 0 then prev.1.txBit L K evalA i.val else prev.2.txBit L K evalB i.val)) =
        (frameRunFrom L F K evalA evalB e (FramePartyState.init tau0, FramePartyState.init tau0) 0 t).1 :=
      congrArg Prod.fst ih
    have hprevB : runPartyDataPhase L F K true evalB tau0 t (fun i =>
        if e i.val then none else
          let prev := frameRunFrom L F K evalA evalB e (FramePartyState.init tau0, FramePartyState.init tau0) 0 i.val
          some (if i.val % 2 = 0 then prev.1.txBit L K evalA i.val else prev.2.txBit L K evalB i.val)) =
        (frameRunFrom L F K evalA evalB e (FramePartyState.init tau0, FramePartyState.init tau0) 0 t).2 :=
      congrArg Prod.snd ih
    rw [hprevA, hprevB]
    unfold frameJointStep
    by_cases hte : t % 2 = 0
    · have hdec : decide (t % 2 = 1) = false := by simp; omega
      simp [hte, hdec]
    · have hdec : decide (t % 2 = 1) = true := by simp; omega
      simp [hte, hdec]

/-- Run-of-1s invariant for `FrameSyncAt`: on a synchronized state, the `ownA` even bits immediately
before `tau.length` and the `ownB` odd bits immediately before `tau.length` all have `z_j ⊕ K_j = 1`. -/
private def OwnRunInv (L : ℕ) (K : ℕ → Bool) (z : List Bool) (tau0 : List Bool)
    (stA stB : FramePartyState) : Prop :=
  let nEven := (stA.tau.length + 1) / 2
  let nOdd := stA.tau.length / 2
  (∀ j < stA.own, ∃ h : j + 1 ≤ nEven ∧ 2 * (nEven - 1 - j) < z.length,
    tau0.length ≤ 2 * (nEven - 1 - j) ∧
    xor (z[2 * (nEven - 1 - j)]'h.2) (K (2 * (nEven - 1 - j))) = true) ∧
  (∀ j < stB.own, ∃ h : j + 1 ≤ nOdd ∧ 2 * (nOdd - 1 - j) + 1 < z.length,
    tau0.length ≤ 2 * (nOdd - 1 - j) + 1 ∧
    xor (z[2 * (nOdd - 1 - j) + 1]'h.2) (K (2 * (nOdd - 1 - j) + 1)) = true) ∧
  (stA.pairedSkipPending = true → stB.own = 0) ∧
  (stB.pairedSkipPending = true → stA.own = 0)

/-- Trivial upper bound: `frameStuffCount` over `len` steps is at most `len`. -/
private theorem frameStuffCount_le_len (L F : ℕ) (K : ℕ → Bool) (evalA evalB : List Bool → Bool)
    (e : ℕ → Bool) (st : FramePartyState × FramePartyState) (t0 len : ℕ) :
    frameStuffCount L F K evalA evalB e st t0 len ≤ len := by
  induction len generalizing st t0 with
  | zero => simp [frameStuffCount]
  | succ len ih =>
    simp only [frameStuffCount]
    have h := ih (frameJointStep L F K evalA evalB st t0 (e t0)) (t0 + 1)
    split_ifs <;> omega

/-- Speaker-aware lower bound on the transcript length of the next NORMAL-mode bit-stuffing. -/
private def nextStuffLo (t : ℕ) (st : FramePartyState × FramePartyState) : ℕ :=
  if (if t % 2 = 0 then st.1.pairedSkipPending || (st.1.own == 0)
      else st.2.pairedSkipPending || (st.2.own == 0))
  then st.1.tau.length + 1 else st.1.tau.length

set_option maxHeartbeats 800000 in
/-- On a clean frame starting from `tau0` (even length) with `tau0.length + 2*F ≤ T + 2*F`,
`frameStuffCount` is bounded by the number of mask-stuffing positions in `[tau0.length + 2*(L-1), outLen + 1]`
plus `(2*L + 7) * erasureCount` (accounting for at most `2*L + 7` slots per clean recovery window). -/
private theorem frameStuffCount_le_maskStuffCount_window {L F T : ℕ} (hL : 2 ≤ L)
    (z : Fin T → Bool) (K : Fin (T + 2 * F) → Bool)
    (x : TreeInput T 0) (y : TreeInput T 1)
    (hz : (treeProtocol T).transcript x y = z)
    (tau0 : List Bool) (heven : Even tau0.length)
    (hpref : tau0 <+: paddedTreeList T (2 * F) x y)
    (hlen : tau0.length + 2 * F ≤ T + 2 * F)
    (e : ℕ → Bool) (hcl : CleanFrameErasures L F e) :
    let Kfn : ℕ → Bool := fun i => if h : i < T + 2 * F then K ⟨i, h⟩ else false
    let zPad : Fin (T + 2 * F) → Bool := fun i => if h : i.val < T then z ⟨i.val, h⟩ else false
    let stEnd := frameRunFrom L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e
      (FramePartyState.init tau0, FramePartyState.init tau0) 0 (2 * F)
    let outLen := (frameOutput stEnd.1).2.length
    frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e
      (FramePartyState.init tau0, FramePartyState.init tau0) 0 (2 * F) ≤
      (Finset.univ.filter fun i : Fin (T + 2 * F) =>
        tau0.length + 2 * (L - 1) ≤ i.val ∧ i.val ≤ outLen + 1 ∧
        2 * (L - 1) ≤ i.val ∧
        ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true).card +
      (2 * L + 7) * erasureCount e 0 (2 * F) := by
  intro Kfn zPad stEnd outLen
  let zList := paddedTreeList T (2 * F) x y
  have hzList_len : zList.length = T + 2 * F := by simp [zList, paddedTreeList]
  have hzList_get : ∀ (idx : ℕ) (hidx : idx < T + 2 * F),
      zList[idx]'(by omega) = zPad ⟨idx, hidx⟩ := by
    intro idx hidx
    simp only [zList, paddedTreeList, zPad]
    by_cases hlt : idx < T
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, ← hz]
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  let S : Finset (Fin (T + 2 * F)) := Finset.univ.filter fun i : Fin (T + 2 * F) =>
    tau0.length + 2 * (L - 1) ≤ i.val ∧ 2 * (L - 1) ≤ i.val ∧
    ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true
  have heval := evalTreePadded_matches T (2 * F) x y
  -- Single erasure-free step preserves `OwnRunInv` and advances `nextStuffLo`!
  have hstep_own : ∀ (t : ℕ) (st : FramePartyState × FramePartyState),
      FrameSyncAt L zList st.1 st.2 t →
      OwnRunInv L Kfn zList tau0 st.1 st.2 →
      tau0 <+: st.1.tau →
      st.1.tau.length < T + 2 * F →
      let st1 := frameJointStep L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) st t false
      OwnRunInv L Kfn zList tau0 st1.1 st1.2 ∧
      (if (if t % 2 = 0 then st.1.mode = .normal ∧ !st.1.pairedSkipPending ∧ st.1.own = L - 1
           else st.2.mode = .normal ∧ !st.2.pairedSkipPending ∧ st.2.own = L - 1) then
         (∃ hi : st.1.tau.length < T + 2 * F, ⟨st.1.tau.length, hi⟩ ∈ S) ∧
         nextStuffLo t st = st.1.tau.length ∧
         st.1.tau.length + 1 ≤ nextStuffLo (t + 1) st1
       else nextStuffLo t st ≤ nextStuffLo (t + 1) st1) := by
    intro t st hsync hown htau0 hlt
    obtain ⟨hmA, hmB, htau, hprefS, hownA, hownB, hAoB, hBoA, hspA, hspB, hnotBoth, hpar, hparA, hparB⟩ := hsync
    dsimp only [OwnRunInv] at hown
    obtain ⟨hrunA, hrunB, hskA0, hskB0⟩ := hown
    have hlt_z : st.1.tau.length < zList.length := by omega
    have htau0_le : tau0.length ≤ st.1.tau.length := htau0.length_le
    dsimp only
    unfold frameJointStep
    by_cases hte : t % 2 = 0
    · have hspB_f : st.2.pairedSkipPending = false := by
        cases h : st.2.pairedSkipPending; rfl; exfalso; have := hparB h; omega
      have hexpA_f : st.1.expectOppSkip = false := by rw [← hspB, hspB_f]
      simp only [hte, ↓reduceIte, Bool.false_eq_true]
      by_cases hskip : st.1.pairedSkipPending = true
      · have hexpB : st.2.expectOppSkip = true := by rw [← hspA, hskip]
        have htx : st.1.txBit L Kfn (evalTreePadded T false x y) t = false := by
          simp [FramePartyState.txBit, hmA, hskip]
        have hB0 : st.2.own = 0 := hskA0 hskip
        rw [htx]
        simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip, hexpB, ↓reduceIte,
          Bool.not_true, false_and, and_false, hspB_f]
        have hneL : ¬ (st.2.opp = L) := by omega
        have hnge : ¬ (st.2.opp ≥ L + 1) := by omega
        simp only [hneL, hnge, ↓reduceIte]
        unfold OwnRunInv; dsimp only
        refine ⟨⟨fun j hj => by omega, hrunB, by simp, by simp [hspB_f]⟩, ?_⟩
        simp [nextStuffLo, hte, show ¬ ((t + 1) % 2 = 0) by omega, hskip, hspB_f, hB0]
      · have hskip_f : st.1.pairedSkipPending = false := by cases h : st.1.pairedSkipPending <;> simp_all
        have hexpB_f : st.2.expectOppSkip = false := by rw [← hspA, hskip_f]
        have hpar_eq : st.1.tau.length % 2 = 0 := by
          simp only [hskip_f, hspB_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hte] at hpar
          exact hpar
        by_cases hst : st.1.own = L - 1
        · have hoppB : st.2.opp = L - 1 := by omega
          have htx : st.1.txBit L Kfn (evalTreePadded T false x y) t = false := by
            simp [FramePartyState.txBit, hmA, hskip_f, hst]
          rw [htx]
          simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpB_f,
            hoppB, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_self, hspB_f]
          have hneL : ¬ (L - 1 = L) := by omega
          have hnge : ¬ (L - 1 ≥ L + 1) := by omega
          simp only [hneL, hnge, ↓reduceIte]
          unfold OwnRunInv; dsimp only
          refine ⟨⟨fun j hj => by omega, hrunB, by simp [hskip_f], by simp⟩, ?_, ?_, ?_⟩
          · refine ⟨hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, fun j => ?_⟩⟩
            · obtain ⟨⟨h1, _⟩, h2, _⟩ := hrunA (L - 2) (by omega)
              have hk : 2 * ((st.1.tau.length + 1) / 2) = st.1.tau.length := by omega
              have h1' : L - 1 ≤ (st.1.tau.length + 1) / 2 := by omega
              have h2' : tau0.length ≤ 2 * ((st.1.tau.length + 1) / 2 - 1 - (L - 2)) := h2
              have hsub : (st.1.tau.length + 1) / 2 - 1 - (L - 2) = (st.1.tau.length + 1) / 2 - (L - 1) := by omega
              rw [hsub] at h2'
              change tau0.length + 2 * (L - 1) ≤ st.1.tau.length
              omega
            · obtain ⟨⟨h1, _⟩, _, _⟩ := hrunA (L - 2) (by omega)
              change 2 * (L - 1) ≤ st.1.tau.length
              omega
            · obtain ⟨⟨h1, h2⟩, _, hxor⟩ := hrunA j.val (by omega)
              have hidx_eq : 2 * ((st.1.tau.length + 1) / 2 - 1 - j.val) = st.1.tau.length - 2 * (j.val + 1) := by omega
              have hidx_lt : st.1.tau.length - 2 * (j.val + 1) < T + 2 * F := by omega
              have hz_eq := hzList_get (st.1.tau.length - 2 * (j.val + 1)) hidx_lt
              simp only [hidx_eq] at hxor
              simpa [Kfn, hidx_lt, hz_eq] using hxor
          · simp only [nextStuffLo, hte, ↓reduceIte, hskip_f, Bool.false_or, hst,
              show ((L - 1 == 0) = false) by exact beq_false_of_ne (by omega), Bool.false_eq_true]
          · simp only [nextStuffLo, show ¬ ((t + 1) % 2 = 0) by omega, ↓reduceIte, Bool.true_or, le_refl]
        · have hoppB_ne : st.2.opp ≠ L - 1 := by omega
          have hneL : ¬ (st.2.opp = L) := by omega
          have hnge : ¬ (st.2.opp ≥ L + 1) := by omega
          have heval_eq : evalTreePadded T false x y st.1.tau = zList[st.1.tau.length]'hlt_z :=
            (heval st.1.tau hprefS hlt_z).1 hpar_eq
          set b := evalTreePadded T false x y st.1.tau
          set c := xor b (Kfn st.1.tau.length)
          have htx : st.1.txBit L Kfn (evalTreePadded T false x y) t = c := by
            simp [FramePartyState.txBit, hmA, hskip_f, hst, b, c]
          rw [htx]
          have hnOdd_same : (st.1.tau.length + 1) / 2 = st.1.tau.length / 2 := by omega
          cases hc : c
          · simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpB_f,
              hneL, hnge, hoppB_ne, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_false,
              hspB_f, b, c, hc]
            unfold OwnRunInv; dsimp only
            refine ⟨⟨fun j hj => by omega, ?_, by simp [hskip_f], by simp [hspB_f]⟩, ?_⟩
            · simpa [List.length_append, List.length_singleton, hnOdd_same] using hrunB
            · simp only [nextStuffLo, hte, ↓reduceIte, show ¬ ((t + 1) % 2 = 0) by omega,
                List.length_append, List.length_singleton]
              split_ifs <;> omega
          · simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpB_f,
              Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_false, hspB_f, b, c, hc]
            have hle_opp : st.2.opp + 1 ≤ L - 1 := by omega
            simp only [hle_opp, ↓reduceIte]
            unfold OwnRunInv; dsimp only
            refine ⟨⟨?_, ?_, by simp [hskip_f], by simp [hspB_f]⟩, ?_⟩
            · intro j hj
              have hnEven_inc : ((st.1.tau ++ [b]).length + 1) / 2 = (st.1.tau.length + 1) / 2 + 1 := by
                simp only [List.length_append, List.length_singleton]; omega
              cases j with
              | zero =>
                have hpos : 2 * (((st.1.tau ++ [b]).length + 1) / 2 - 1 - 0) = st.1.tau.length := by
                  rw [hnEven_inc]; omega
                refine ⟨⟨by rw [hnEven_inc]; omega, by rw [hpos]; exact hlt_z⟩, by rw [hpos]; exact htau0_le, ?_⟩
                have htr : ∀ idx (hi : idx < zList.length), idx = st.1.tau.length → xor (zList[idx]'hi) (Kfn idx) = true := by
                  rintro _ _ rfl; rw [← heval_eq]; exact hc
                exact htr _ _ hpos
              | succ j' =>
                obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hrunA j' (by omega)
                have hpos : 2 * (((st.1.tau ++ [b]).length + 1) / 2 - 1 - (j' + 1)) =
                    2 * ((st.1.tau.length + 1) / 2 - 1 - j') := by rw [hnEven_inc]; omega
                refine ⟨⟨by rw [hnEven_inc]; omega, by rw [hpos]; exact h2⟩, by rw [hpos]; exact h3, ?_⟩
                have htr : ∀ idx (hi : idx < zList.length), idx = 2 * ((st.1.tau.length + 1) / 2 - 1 - j') →
                    xor (zList[idx]'hi) (Kfn idx) = true := by rintro _ _ rfl; exact h4
                exact htr _ _ hpos
            · simpa [List.length_append, List.length_singleton, hnOdd_same] using hrunB
            · simp only [nextStuffLo, hte, ↓reduceIte, show ¬ ((t + 1) % 2 = 0) by omega,
                List.length_append, List.length_singleton]
              split_ifs <;> omega
    · -- Bob speaks at odd `t` (symmetric!)
      have hto : t % 2 = 1 := by omega
      have hspA_f : st.1.pairedSkipPending = false := by
        cases h : st.1.pairedSkipPending; rfl; exfalso; have := hparA h; omega
      have hexpB_f : st.2.expectOppSkip = false := by rw [← hspA, hspA_f]
      simp only [hte, ↓reduceIte, Bool.false_eq_true]
      by_cases hskip : st.2.pairedSkipPending = true
      · have hexpA : st.1.expectOppSkip = true := by rw [← hspB, hskip]
        have htx : st.2.txBit L Kfn (evalTreePadded T true x y) t = false := by
          simp [FramePartyState.txBit, hmB, hskip]
        have hA0 : st.1.own = 0 := hskB0 hskip
        rw [htx]
        simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip, hexpA, ↓reduceIte,
          Bool.not_true, false_and, and_false, hspA_f]
        have hneL : ¬ (st.1.opp = L) := by omega
        have hnge : ¬ (st.1.opp ≥ L + 1) := by omega
        simp only [hneL, hnge, ↓reduceIte]
        unfold OwnRunInv; dsimp only
        refine ⟨⟨hrunA, fun j hj => by omega, by simp [hspA_f], by simp⟩, ?_⟩
        simp [nextStuffLo, hte, show (t + 1) % 2 = 0 by omega, hskip, hspA_f, hA0]
      · have hskip_f : st.2.pairedSkipPending = false := by cases h : st.2.pairedSkipPending <;> simp_all
        have hexpA_f : st.1.expectOppSkip = false := by rw [← hspB, hskip_f]
        have hpar_eq : st.1.tau.length % 2 = 1 := by
          simp only [hskip_f, hspA_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hto] at hpar
          exact hpar
        by_cases hst : st.2.own = L - 1
        · have hoppA : st.1.opp = L - 1 := by omega
          have htx : st.2.txBit L Kfn (evalTreePadded T true x y) t = false := by
            simp [FramePartyState.txBit, hmB, hskip_f, hst]
          rw [htx]
          simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpA_f,
            hoppA, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_self, hspA_f]
          have hneL : ¬ (L - 1 = L) := by omega
          have hnge : ¬ (L - 1 ≥ L + 1) := by omega
          simp only [hneL, hnge, ↓reduceIte]
          unfold OwnRunInv; dsimp only
          refine ⟨⟨hrunA, fun j hj => by omega, by simp, by simp [hskip_f]⟩, ?_, ?_, ?_⟩
          · refine ⟨hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, fun j => ?_⟩⟩
            · obtain ⟨⟨h1, _⟩, h2, _⟩ := hrunB (L - 2) (by omega)
              have hk : 2 * (st.1.tau.length / 2) + 1 = st.1.tau.length := by omega
              have h1' : L - 1 ≤ st.1.tau.length / 2 := by omega
              have h2' : tau0.length ≤ 2 * (st.1.tau.length / 2 - 1 - (L - 2)) + 1 := h2
              have hsub : st.1.tau.length / 2 - 1 - (L - 2) = st.1.tau.length / 2 - (L - 1) := by omega
              rw [hsub] at h2'
              change tau0.length + 2 * (L - 1) ≤ st.1.tau.length
              omega
            · obtain ⟨⟨h1, _⟩, _, _⟩ := hrunB (L - 2) (by omega)
              change 2 * (L - 1) ≤ st.1.tau.length
              omega
            · obtain ⟨⟨h1, h2⟩, _, hxor⟩ := hrunB j.val (by omega)
              have hidx_eq : 2 * (st.1.tau.length / 2 - 1 - j.val) + 1 = st.1.tau.length - 2 * (j.val + 1) := by omega
              have hidx_lt : st.1.tau.length - 2 * (j.val + 1) < T + 2 * F := by omega
              have hz_eq := hzList_get (st.1.tau.length - 2 * (j.val + 1)) hidx_lt
              simp only [hidx_eq] at hxor
              simpa [Kfn, hidx_lt, hz_eq] using hxor
          · simp only [nextStuffLo, hte, ↓reduceIte, hskip_f, Bool.false_or, hst,
              show ((L - 1 == 0) = false) by exact beq_false_of_ne (by omega), Bool.false_eq_true]
          · simp only [nextStuffLo, show (t + 1) % 2 = 0 by omega, ↓reduceIte, Bool.true_or, le_refl]
        · have hoppA_ne : st.1.opp ≠ L - 1 := by omega
          have hneL : ¬ (st.1.opp = L) := by omega
          have hnge : ¬ (st.1.opp ≥ L + 1) := by omega
          have heval_eq : evalTreePadded T true x y st.1.tau = zList[st.1.tau.length]'hlt_z :=
            (heval st.1.tau hprefS hlt_z).2 hpar_eq
          set b := evalTreePadded T true x y st.1.tau
          set c := xor b (Kfn st.1.tau.length)
          have htx : st.2.txBit L Kfn (evalTreePadded T true x y) t = c := by
            simp [FramePartyState.txBit, hmB, hskip_f, hst, ← htau, b, c]
          rw [htx]
          have hxor_c : xor c (Kfn st.1.tau.length) = b := by
            dsimp only [c]; cases b <;> cases Kfn st.1.tau.length <;> rfl
          have hnEven_same : (st.1.tau.length + 1 + 1) / 2 = (st.1.tau.length + 1) / 2 := by omega
          cases hc : c
          · simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpA_f,
              hneL, hnge, hoppA_ne, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_false,
              hspA_f, ← htau, b, c, hc]
            have hxor_f : xor false (Kfn st.1.tau.length) = b := by rw [← hc]; exact hxor_c
            rw [hxor_f]
            unfold OwnRunInv; dsimp only
            refine ⟨⟨?_, fun j hj => by omega, by simp [hspA_f], by simp [hskip_f]⟩, ?_⟩
            · simpa [List.length_append, List.length_singleton, hnEven_same] using hrunA
            · simp only [nextStuffLo, hte, ↓reduceIte, show (t + 1) % 2 = 0 by omega,
                List.length_append, List.length_singleton]
              split_ifs <;> omega
          · simp only [FramePartyState.stepTx, FramePartyState.stepRx, hmA, hmB, hskip_f, hst, hexpA_f,
              Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_false, hspA_f, ← htau, b, c, hc]
            have hle_opp : st.1.opp + 1 ≤ L - 1 := by omega
            have hxor_t : xor true (Kfn st.1.tau.length) = b := by rw [← hc]; exact hxor_c
            simp only [hle_opp, ↓reduceIte, hxor_t, Bool.true_and, decide_true]
            unfold OwnRunInv; dsimp only
            refine ⟨⟨?_, ?_, by simp [hspA_f], by simp [hskip_f]⟩, ?_⟩
            · simpa [List.length_append, List.length_singleton, hnEven_same] using hrunA
            · intro j hj
              have hnOdd_inc : (st.1.tau ++ [b]).length / 2 = st.1.tau.length / 2 + 1 := by
                simp only [List.length_append, List.length_singleton]; omega
              cases j with
              | zero =>
                have hpos : 2 * ((st.1.tau ++ [b]).length / 2 - 1 - 0) + 1 = st.1.tau.length := by
                  rw [hnOdd_inc]; omega
                refine ⟨⟨by rw [hnOdd_inc]; omega, by rw [hpos]; exact hlt_z⟩, by rw [hpos]; exact htau0_le, ?_⟩
                simp only [hpos]
                rw [← heval_eq]; exact hc
              | succ j' =>
                obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hrunB j' (by omega)
                have hpos : 2 * ((st.1.tau ++ [b]).length / 2 - 1 - (j' + 1)) + 1 =
                    2 * (st.1.tau.length / 2 - 1 - j') + 1 := by rw [hnOdd_inc]; omega
                refine ⟨⟨by rw [hnOdd_inc]; omega, by rw [hpos]; exact h2⟩, by rw [hpos]; exact h3, ?_⟩
                simp only [hpos]; exact h4
            · simp only [nextStuffLo, hte, ↓reduceIte, show (t + 1) % 2 = 0 by omega,
                List.length_append, List.length_singleton]
              split_ifs <;> omega
  -- Strong induction on `rem` over a clean frame `[t0, 2*F)`!
  have hmain : ∀ (rem t0 : ℕ) (st : FramePartyState × FramePartyState),
      t0 + rem = 2 * F →
      FrameSyncAt L zList st.1 st.2 t0 →
      OwnRunInv L Kfn zList tau0 st.1 st.2 →
      tau0 <+: st.1.tau →
      st.1.tau.length + rem ≤ T + 2 * F →
      let stE := frameRunFrom L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st t0 rem
      st.1.tau <+: stE.1.tau ∧
      frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st t0 rem ≤
        (S.filter fun i => nextStuffLo t0 st ≤ i.val ∧ i.val ≤ stE.1.tau.length).card +
        (2 * L + 7) * erasureCount e t0 rem := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro t0 st hsum hsync hown htau0 hlenR
      cases rem with
      | zero =>
        simp only [frameRunFrom, frameStuffCount, erasureCount, mul_zero, add_zero]
        exact ⟨List.prefix_refl _, Nat.zero_le _⟩
      | succ r =>
        by_cases he0 : e t0 = false
        · -- Erasure-free step at `t0`!
          have hsync_step := frameJointStep_sync_no_erasure (F := F) hL Kfn heval st t0 hsync (by rw [hzList_len]; omega)
          have hown_step := hstep_own t0 st hsync hown htau0 (by omega)
          set st1 := frameJointStep L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) st t0 false
          have hst1_len : st1.1.tau.length ≤ st.1.tau.length + 1 := hsync_step.2.2.1
          have hih := ih r (Nat.lt_succ_self r) (t0 + 1) st1 (by omega) hsync_step.1 hown_step.1
            (htau0.trans hsync_step.2.1) (by omega)
          have hprefE : st.1.tau <+: (frameRunFrom L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st1 (t0 + 1) r).1.tau :=
            hsync_step.2.1.trans hih.1
          simp only [frameRunFrom, frameStuffCount, erasureCount, he0, Bool.false_eq_true, ↓reduceIte, zero_add]
          refine ⟨hprefE, ?_⟩
          set endLen := (frameRunFrom L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st1 (t0 + 1) r).1.tau.length
          have hle_end : st.1.tau.length ≤ endLen := hprefE.length_le
          by_cases hst : (if t0 % 2 = 0 then st.1.mode = .normal ∧ !st.1.pairedSkipPending ∧ st.1.own = L - 1
                          else st.2.mode = .normal ∧ !st.2.pairedSkipPending ∧ st.2.own = L - 1)
          · simp only [hst, ↓reduceIte] at hown_step ⊢
            obtain ⟨⟨hi, hmemS⟩, hlo0, hlo1⟩ := hown_step.2
            change st.1.tau.length + 1 ≤ nextStuffLo (t0 + 1) st1 at hlo1
            have hsub : insert ⟨st.1.tau.length, hi⟩ (S.filter fun i => nextStuffLo (t0 + 1) st1 ≤ i.val ∧ i.val ≤ endLen) ⊆
                S.filter fun i => nextStuffLo t0 st ≤ i.val ∧ i.val ≤ endLen := by
              intro a ha
              rw [Finset.mem_insert] at ha
              rcases ha with rfl | ha
              · exact Finset.mem_filter.mpr ⟨hmemS, le_of_eq hlo0, hle_end⟩
              · rw [Finset.mem_filter] at ha ⊢
                exact ⟨ha.1, by omega, ha.2.2⟩
            have hnotmem : ⟨st.1.tau.length, hi⟩ ∉ S.filter (fun i => nextStuffLo (t0 + 1) st1 ≤ i.val ∧ i.val ≤ endLen) := by
              intro h; rw [Finset.mem_filter] at h; dsimp only at h; omega
            have hcard : 1 + (S.filter fun i => nextStuffLo (t0 + 1) st1 ≤ i.val ∧ i.val ≤ endLen).card ≤
                (S.filter fun i => nextStuffLo t0 st ≤ i.val ∧ i.val ≤ endLen).card := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hnotmem] at h1
              omega
            have h2 : frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st1 (t0 + 1) r ≤
                (S.filter fun i => nextStuffLo (t0 + 1) st1 ≤ i.val ∧ i.val ≤ endLen).card +
                (2 * L + 7) * erasureCount e (t0 + 1) r := hih.2
            change 1 + frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st1 (t0 + 1) r ≤
              (S.filter fun i => nextStuffLo t0 st ≤ i.val ∧ i.val ≤ endLen).card +
              (2 * L + 7) * erasureCount e (t0 + 1) r
            omega
          · simp only [hst, ↓reduceIte, zero_add] at hown_step ⊢
            have hlo_le : nextStuffLo t0 st ≤ nextStuffLo (t0 + 1) st1 := hown_step.2
            have hsub : S.filter (fun i => nextStuffLo (t0 + 1) st1 ≤ i.val ∧ i.val ≤ endLen) ⊆
                S.filter (fun i => nextStuffLo t0 st ≤ i.val ∧ i.val ≤ endLen) := by
              intro a ha; rw [Finset.mem_filter] at ha ⊢
              exact ⟨ha.1, le_trans hlo_le ha.2.1, ha.2.2⟩
            have hcard := Finset.card_le_card hsub
            have h2 : frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st1 (t0 + 1) r ≤
                (S.filter fun i => nextStuffLo (t0 + 1) st1 ≤ i.val ∧ i.val ≤ endLen).card +
                (2 * L + 7) * erasureCount e (t0 + 1) r := hih.2
            change frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st1 (t0 + 1) r ≤
              (S.filter fun i => nextStuffLo t0 st ≤ i.val ∧ i.val ≤ endLen).card +
              (2 * L + 7) * erasureCount e (t0 + 1) r
            omega
        · -- Erasure at `t0`: since `CleanFrameErasures L F e`, `[t0, t0 + 2*L + 7)` is a clean recovery window!
          have her0 : e t0 = true := by cases h : e t0; exact absurd h he0; rfl
          have hfit : t0 + 2 * L + 6 < 2 * F := hcl.1 t0 (by omega) her0
          have hclean1 : ∀ j, 1 ≤ j → j ≤ 2 * L + 6 → e (t0 + j) = false := by
            intro j hj1 hj2
            by_contra hne
            have htr : e (t0 + j) = true := by cases h : e (t0 + j); exact absurd h hne; rfl
            have := hcl.2 t0 (t0 + j) (by omega) (by omega) her0 htr
            omega
          have hrec := frameRunFrom_recovery_clean (F := F) hL Kfn heval e st t0 hsync (by rw [hzList_len]; omega) hfit her0 hclean1
          obtain ⟨hsync2, hpref2, hlen2, _, hownA2, hownB2⟩ := hrec
          set st2 := frameRunFrom L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st t0 (2 * L + 7)
          change st2.1.own = 0 at hownA2
          change st2.2.own = 0 at hownB2
          change st2.1.tau.length ≤ st.1.tau.length + 1 at hlen2
          have hown2 : OwnRunInv L Kfn zList tau0 st2.1 st2.2 := by
            refine ⟨fun j hj => by omega, fun j hj => by omega, fun _ => hownB2, fun _ => hownA2⟩
          set rem2 := r + 1 - (2 * L + 7)
          have hrem_eq : r + 1 = (2 * L + 7) + rem2 := by dsimp [rem2]; omega
          have hih := ih rem2 (by dsimp [rem2]; omega) (t0 + (2 * L + 7)) st2 (by dsimp [rem2]; omega)
            hsync2 hown2 (htau0.trans hpref2) (by dsimp [rem2]; omega)
          have hrun_eq : frameRunFrom L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st t0 (r + 1) =
              frameRunFrom L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st2 (t0 + (2 * L + 7)) rem2 := by
            rw [hrem_eq, frameRunFrom_add]
          have hst_eq : frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st t0 (r + 1) =
              frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st t0 (2 * L + 7) +
              frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st2 (t0 + (2 * L + 7)) rem2 := by
            rw [hrem_eq, frameStuffCount_add]
          have her_eq : erasureCount e t0 (r + 1) =
              erasureCount e t0 (2 * L + 7) + erasureCount e (t0 + (2 * L + 7)) rem2 := by
            rw [hrem_eq, erasureCount_add]
          have her_ge1 : 1 ≤ erasureCount e t0 (2 * L + 7) := by
            have hsp : 2 * L + 7 = 1 + (2 * L + 6) := by omega
            rw [hsp, erasureCount_add]; simp [erasureCount, her0]
          have hst_le : frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st t0 (2 * L + 7) ≤ 2 * L + 7 :=
            frameStuffCount_le_len L F Kfn _ _ e st t0 (2 * L + 7)
          have hlo_le : nextStuffLo t0 st ≤ nextStuffLo (t0 + (2 * L + 7)) st2 := by
            have hlen_le : st.1.tau.length ≤ st2.1.tau.length := hpref2.length_le
            have h2 : nextStuffLo (t0 + (2 * L + 7)) st2 = st2.1.tau.length + 1 := by
              unfold nextStuffLo
              by_cases hp : (t0 + (2 * L + 7)) % 2 = 0
              · simp [hp, hownA2]
              · simp [hp, hownB2]
            rw [h2]; unfold nextStuffLo; split_ifs <;> omega
          dsimp only
          rw [hrun_eq, hst_eq, her_eq]
          refine ⟨hpref2.trans hih.1, ?_⟩
          set endLen := (frameRunFrom L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st2 (t0 + (2 * L + 7)) rem2).1.tau.length
          have hsub : S.filter (fun i => nextStuffLo (t0 + (2 * L + 7)) st2 ≤ i.val ∧ i.val ≤ endLen) ⊆
              S.filter (fun i => nextStuffLo t0 st ≤ i.val ∧ i.val ≤ endLen) := by
            intro a ha; rw [Finset.mem_filter] at ha ⊢
            exact ⟨ha.1, le_trans hlo_le ha.2.1, ha.2.2⟩
          have hcard := Finset.card_le_card hsub
          have h2 := hih.2
          change frameStuffCount L F Kfn (evalTreePadded T false x y) (evalTreePadded T true x y) e st2 (t0 + (2 * L + 7)) rem2 ≤
            (S.filter fun i => nextStuffLo (t0 + (2 * L + 7)) st2 ≤ i.val ∧ i.val ≤ endLen).card +
            (2 * L + 7) * erasureCount e (t0 + (2 * L + 7)) rem2 at h2
          have hmul : (2 * L + 7) * 1 ≤ (2 * L + 7) * erasureCount e t0 (2 * L + 7) :=
            Nat.mul_le_mul_left (2 * L + 7) her_ge1
          rw [mul_add]; omega
  -- Apply `hmain` at `t0 = 0`, `rem = 2*F`, `st = (init tau0, init tau0)`!
  have hown0 : OwnRunInv L Kfn zList tau0 (FramePartyState.init tau0) (FramePartyState.init tau0) := by
    refine ⟨fun j hj => by simp [FramePartyState.init] at hj,
      fun j hj => by simp [FramePartyState.init] at hj,
      by simp [FramePartyState.init], by simp [FramePartyState.init]⟩
  have hres := hmain (2 * F) 0 (FramePartyState.init tau0, FramePartyState.init tau0) (by omega)
    (frameSync_init hL heven hpref) hown0 (List.prefix_refl _) (by simpa [FramePartyState.init] using hlen)
  have hout_ge : stEnd.1.tau.length ≤ outLen + 1 := by
    dsimp only [outLen, frameOutput]
    split_ifs <;> simp [List.length_dropLast] <;> omega
  have hsub : S.filter (fun i => nextStuffLo 0 (FramePartyState.init tau0, FramePartyState.init tau0) ≤ i.val ∧ i.val ≤ stEnd.1.tau.length) ⊆
      Finset.univ.filter (fun i : Fin (T + 2 * F) =>
        tau0.length + 2 * (L - 1) ≤ i.val ∧ i.val ≤ outLen + 1 ∧
        2 * (L - 1) ≤ i.val ∧
        ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hmemS := Finset.mem_filter.mp ha.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemS.2.1, le_trans ha.2.2 hout_ge, hmemS.2.2.1, hmemS.2.2.2⟩
  exact hres.2.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)

/-! #### 5. Channel-only 1-dependent Chebyshev & Mask-only Chebyshev -/

/-- Independence of two functions `f, g : (Fin N → Bool) → ℝ` depending on disjoint index sets `A, B`. -/
private theorem iidDist_expect_mul_of_disjoint {N : ℕ} (P : ProbDist Bool)
    (A B : Finset (Fin N)) (hdisj : Disjoint A B)
    (f g : (Fin N → Bool) → ℝ)
    (hf : ∀ x y, (∀ i ∈ A, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i ∈ B, x i = y i) → g x = g y) :
    distExpect (Bridge.iidDist P N) (fun x => f x * g x) =
      distExpect (Bridge.iidDist P N) f * distExpect (Bridge.iidDist P N) g := by
  let eqv : (Fin N → Bool) ≃ (({i : Fin N // i ∈ A} → Bool) × ({i : Fin N // i ∉ A} → Bool)) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if h : i ∈ A then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun x => by funext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · dsimp only; rw [dif_pos i.2]
        · dsimp only; rw [dif_neg i.2] }
  have hpmf (a : {i : Fin N // i ∈ A} → Bool) (b : {i : Fin N // i ∉ A} → Bool) :
      (Bridge.iidDist P N).pmf (eqv.symm (a, b)) =
      (∏ i : {i : Fin N // i ∈ A}, P.pmf (a i)) * (∏ i : {i : Fin N // i ∉ A}, P.pmf (b i)) := by
    unfold Bridge.iidDist; dsimp only
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin N => i ∈ A)]
    congr 1
    · convert Fintype.prod_congr _ _ (fun i : {i : Fin N // i ∈ A} => by
        change P.pmf (if h : i.1 ∈ A then a ⟨i.1, h⟩ else b ⟨i.1, h⟩) = P.pmf (a i); rw [dif_pos i.2])
      rfl
    · convert Fintype.prod_congr _ _ (fun i : {i : Fin N // i ∉ A} => by
        change P.pmf (if h : i.1 ∈ A then a ⟨i.1, h⟩ else b ⟨i.1, h⟩) = P.pmf (b i); rw [dif_neg i.2])
      rfl
  have hf_eq (a : {i : Fin N // i ∈ A} → Bool) (b : {i : Fin N // i ∉ A} → Bool) :
      f (eqv.symm (a, b)) = f (eqv.symm (a, fun _ => false)) := by
    apply hf; intro i hi
    change (if h : i ∈ A then a ⟨i, h⟩ else b _) = (if h : i ∈ A then a ⟨i, h⟩ else false)
    rw [dif_pos hi, dif_pos hi]
  have hg_eq (a : {i : Fin N // i ∈ A} → Bool) (b : {i : Fin N // i ∉ A} → Bool) :
      g (eqv.symm (a, b)) = g (eqv.symm (fun _ => false, b)) := by
    apply hg; intro i hi
    have hnotA : i ∉ A := Finset.disjoint_right.mp hdisj hi
    change (if h : i ∈ A then a _ else b ⟨i, h⟩) = (if h : i ∈ A then false else b ⟨i, h⟩)
    rw [dif_neg hnotA, dif_neg hnotA]
  have hsumA : ∑ a : {i : Fin N // i ∈ A} → Bool, ∏ i : {i : Fin N // i ∈ A}, P.pmf (a i) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => P.sum_one
  have hsumB : ∑ b : {i : Fin N // i ∉ A} → Bool, ∏ i : {i : Fin N // i ∉ A}, P.pmf (b i) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => P.sum_one
  have hEf : distExpect (Bridge.iidDist P N) f =
      ∑ a : {i : Fin N // i ∈ A} → Bool, (∏ i : {i : Fin N // i ∈ A}, P.pmf (a i)) * f (eqv.symm (a, fun _ => false)) := by
    unfold distExpect
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    simp_rw [hpmf, hf_eq]
    have : ∀ b : {i : Fin N // i ∉ A} → Bool,
        ((∏ i, P.pmf (a i)) * ∏ i, P.pmf (b i)) * f (eqv.symm (a, fun _ => false)) =
        ((∏ i, P.pmf (a i)) * f (eqv.symm (a, fun _ => false))) * ∏ i, P.pmf (b i) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsumB, mul_one]
  have hEg : distExpect (Bridge.iidDist P N) g =
      ∑ b : {i : Fin N // i ∉ A} → Bool, (∏ i : {i : Fin N // i ∉ A}, P.pmf (b i)) * g (eqv.symm (fun _ => false, b)) := by
    unfold distExpect
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [hpmf, hg_eq]
    have : ∀ a : {i : Fin N // i ∈ A} → Bool,
        ((∏ i, P.pmf (a i)) * ∏ i, P.pmf (b i)) * g (eqv.symm (fun _ => false, b)) =
        ((∏ i, P.pmf (b i)) * g (eqv.symm (fun _ => false, b))) * ∏ i, P.pmf (a i) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsumA, mul_one]
  rw [hEf, hEg]
  unfold distExpect
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  dsimp only; rw [hpmf a b, hf_eq a b, hg_eq a b]; ring

/-- Probability of matching a specified pattern `b : Fin N → Bool` on a subset `A : Finset (Fin N)`. -/
private theorem iidDist_expect_pattern {N : ℕ} (P : ProbDist Bool)
    (A : Finset (Fin N)) (b : Fin N → Bool) :
    distExpect (Bridge.iidDist P N) (fun x => if ∀ i ∈ A, x i = b i then (1 : ℝ) else 0) =
      ∏ i ∈ A, P.pmf (b i) := by
  let eqv : (Fin N → Bool) ≃ (({i : Fin N // i ∈ A} → Bool) × ({i : Fin N // i ∉ A} → Bool)) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if h : i ∈ A then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun x => by funext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨a, c⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · dsimp only; rw [dif_pos i.2]
        · dsimp only; rw [dif_neg i.2] }
  have hpmf (a : {i : Fin N // i ∈ A} → Bool) (c : {i : Fin N // i ∉ A} → Bool) :
      (Bridge.iidDist P N).pmf (eqv.symm (a, c)) =
      (∏ i : {i : Fin N // i ∈ A}, P.pmf (a i)) * (∏ i : {i : Fin N // i ∉ A}, P.pmf (c i)) := by
    unfold Bridge.iidDist; dsimp only
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin N => i ∈ A)]
    congr 1
    · convert Fintype.prod_congr _ _ (fun i : {i : Fin N // i ∈ A} => by
        change P.pmf (if h : i.1 ∈ A then a ⟨i.1, h⟩ else c ⟨i.1, h⟩) = P.pmf (a i); rw [dif_pos i.2])
      rfl
    · convert Fintype.prod_congr _ _ (fun i : {i : Fin N // i ∉ A} => by
        change P.pmf (if h : i.1 ∈ A then a ⟨i.1, h⟩ else c ⟨i.1, h⟩) = P.pmf (c i); rw [dif_neg i.2])
      rfl
  have hind (a : {i : Fin N // i ∈ A} → Bool) (c : {i : Fin N // i ∉ A} → Bool) :
      (∀ i ∈ A, eqv.symm (a, c) i = b i) ↔ a = (fun i => b i.1) := by
    constructor
    · intro h; funext i
      have h1 := h i.1 i.2
      change (if h' : i.1 ∈ A then a ⟨i.1, h'⟩ else c _) = b i.1 at h1
      rwa [dif_pos i.2] at h1
    · rintro rfl i hi
      change (if h' : i ∈ A then b i else c _) = b i
      rw [dif_pos hi]
  have hsumC : ∑ c : {i : Fin N // i ∉ A} → Bool, ∏ i : {i : Fin N // i ∉ A}, P.pmf (c i) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => P.sum_one
  unfold distExpect
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [hpmf, hind]
  rw [Finset.sum_eq_single (fun i : {i : Fin N // i ∈ A} => b i.1)]
  · simp only [↓reduceIte, mul_one]
    simp_rw [← Finset.mul_sum, hsumC, mul_one]
    exact Finset.prod_coe_sort A (fun i => P.pmf (b i))
  · intro a _ hne; simp [hne]
  · simp

/-- Uniform distribution on `Fin N → Bool` equals `Bridge.iidDist (ProbDist.bernoulli (1/2)) N`. -/
private theorem uniform_eq_iid_half (N : ℕ) :
    (ProbDist.uniform : ProbDist (Fin N → Bool)) =
      Bridge.iidDist (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)) N := by
  have hpmf_eq : ∀ x : Fin N → Bool, (ProbDist.uniform : ProbDist (Fin N → Bool)).pmf x =
      (Bridge.iidDist (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)) N).pmf x := by
    intro x
    simp only [ProbDist.uniform, Bridge.iidDist, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpmf : ∀ i : Fin N, (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).pmf (x i) = (1 / 2 : ℝ) := by
      intro i; cases x i <;> simp [ProbDist.bernoulli] <;> norm_num
    simp_rw [hpmf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; simp [one_div, inv_pow]
  have hpmf_fn : (ProbDist.uniform : ProbDist (Fin N → Bool)).pmf =
      (Bridge.iidDist (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)) N).pmf := funext hpmf_eq
  cases h1 : (ProbDist.uniform : ProbDist (Fin N → Bool))
  cases h2 : Bridge.iidDist (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)) N
  rw [h1, h2] at hpmf_fn; dsimp only at hpmf_fn; subst hpmf_fn; rfl

/-- Mask-only Chebyshev bound for `maskStuffCount L F T z K`:
when `L ≥ 2`, `2^{-(L-1)} ≤ ε / 32`, and `4 * F ≤ T`,
`Pr_K[maskStuffCount L F T z K > (ε / 16) * T] ≤ (4 * L + 1) * (T + 2 * F) / ((ε / 64 * T)^2)`. -/
private theorem maskStuffCount_chebyshev {L F T : ℕ} (hL : 2 ≤ L) (hT : 0 < T)
    {ε : ℝ} (hε0 : 0 < ε) (h2L : (1 / 2 : ℝ) ^ (L - 1) ≤ ε / 32) (hFT : 4 * F ≤ T)
    (z : Fin T → Bool) :
    distExpect (ProbDist.uniform : ProbDist (Fin (T + 2 * F) → Bool)) (fun K =>
      if (ε / 16) * (T : ℝ) < (maskStuffCount L F T z K : ℝ) then (1 : ℝ) else 0) ≤
    (4 * (L : ℝ) + 1) * (T + 2 * F : ℝ) / ((ε / 64 * (T : ℝ)) ^ 2) := by
  rw [uniform_eq_iid_half]
  set P := ProbDist.bernoulli (1 / 2 : ℝ) (by norm_num) (by norm_num)
  let zPad : Fin (T + 2 * F) → Bool := fun i => if h : i.val < T then z ⟨i.val, h⟩ else false
  let I : Fin (T + 2 * F) → (Fin (T + 2 * F) → Bool) → ℝ := fun i K =>
    if h : 2 * (L - 1) ≤ i.val ∧
        ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true
    then 1 else 0
  have hsum_eq : ∀ K, (maskStuffCount L F T z K : ℝ) = ∑ i : Fin (T + 2 * F), I i K := by
    intro K; unfold maskStuffCount
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro i _; dsimp only [I, zPad]; split_ifs <;> rfl
  let A (i : Fin (T + 2 * F)) : Finset (Fin (T + 2 * F)) :=
    if h : 2 * (L - 1) ≤ i.val then
      Finset.univ.image (fun j : Fin (L - 1) => ⟨i.val - 2 * (j.val + 1), by omega⟩)
    else ∅
  have hA_card : ∀ i : Fin (T + 2 * F), 2 * (L - 1) ≤ i.val → (A i).card = L - 1 := by
    intro i hi; simp only [A, hi, ↓reduceDIte]
    rw [Finset.card_image_of_injective _ (fun j1 j2 heq => by
      apply Fin.ext; have hval := congrArg Fin.val heq; dsimp only at hval
      have := j1.isLt; have := j2.isLt; omega), Finset.card_univ, Fintype.card_fin]
  have hI_dep : ∀ (i : Fin (T + 2 * F)) (K1 K2 : Fin (T + 2 * F) → Bool),
      (∀ t ∈ A i, K1 t = K2 t) → I i K1 = I i K2 := by
    intro i K1 K2 hEq
    dsimp only [I]
    by_cases hi : 2 * (L - 1) ≤ i.val
    · have hiff : (∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K1 ⟨i.val - 2 * (j.val + 1), by omega⟩) = true) ↔
          (∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K2 ⟨i.val - 2 * (j.val + 1), by omega⟩) = true) := by
        constructor <;> intro h j
        · have hmem : (⟨i.val - 2 * (j.val + 1), by omega⟩ : Fin (T + 2 * F)) ∈ A i := by
            simp only [A, hi, ↓reduceDIte]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          rw [← hEq _ hmem]; exact h j
        · have hmem : (⟨i.val - 2 * (j.val + 1), by omega⟩ : Fin (T + 2 * F)) ∈ A i := by
            simp only [A, hi, ↓reduceDIte]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          rw [hEq _ hmem]; exact h j
      simp only [hi, true_and, hiff]
    · simp [hi]
  have hmean_i : ∀ i : Fin (T + 2 * F), distExpect (Bridge.iidDist P (T + 2 * F)) (I i) ≤ ε / 32 := by
    intro i
    by_cases hi : 2 * (L - 1) ≤ i.val
    · have hI_pat : I i = fun K => if ∀ t ∈ A i, K t = !(zPad t) then (1 : ℝ) else 0 := by
        funext K; dsimp only [I]; simp only [hi, true_and]
        have hiff : (∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true) ↔
            (∀ t ∈ A i, K t = !(zPad t)) := by
          simp only [A, hi, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
          constructor <;> intro h j
          · have hj := h j; cases h1 : zPad ⟨i.val - 2 * (j.val + 1), by omega⟩ <;> cases h2 : K ⟨i.val - 2 * (j.val + 1), by omega⟩ <;> simp_all
          · have hj := h j; cases h1 : zPad ⟨i.val - 2 * (j.val + 1), by omega⟩ <;> cases h2 : K ⟨i.val - 2 * (j.val + 1), by omega⟩ <;> simp_all
        simp only [hiff, dite_eq_ite]
      rw [hI_pat, iidDist_expect_pattern]
      have hpmf : ∀ t ∈ A i, P.pmf (!(zPad t)) = (1 / 2 : ℝ) := by
        intro t _; cases zPad t <;> simp [P, ProbDist.bernoulli] <;> norm_num
      rw [Finset.prod_congr rfl hpmf, Finset.prod_const, hA_card i hi]
      exact h2L
    · have hI0 : I i = fun _ => 0 := by funext K; simp [I, hi]
      rw [hI0, distExpect_const]; positivity
  set μi : Fin (T + 2 * F) → ℝ := fun i => distExpect (Bridge.iidDist P (T + 2 * F)) (I i)
  set μ := ∑ i : Fin (T + 2 * F), μi i
  have hμ_le : μ ≤ (3 * ε / 64) * (T : ℝ) := by
    have h1 : μ ≤ ∑ _i : Fin (T + 2 * F), (ε / 32) := Finset.sum_le_sum fun i _ => hmean_i i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hFT_R : (T + 2 * F : ℝ) ≤ (3 / 2 : ℝ) * (T : ℝ) := by
      have : (2 * (T + 2 * F) : ℕ) ≤ 3 * T := by omega
      have hR : (2 : ℝ) * ((T + 2 * F : ℕ) : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    have hcast : ((T + 2 * F : ℕ) : ℝ) = (T + 2 * F : ℝ) := by push_cast; rfl
    rw [hcast] at h1
    nlinarith
  have hgap : 0 < ε / 64 * (T : ℝ) := by positivity
  -- Markov on `(∑ (I i K - μi i))^2`:
  have hpw : ∀ K,
      (if (ε / 16) * (T : ℝ) < (maskStuffCount L F T z K : ℝ) then (1 : ℝ) else 0) ≤
      ((∑ i : Fin (T + 2 * F), (I i K - μi i)) ^ 2) * ((ε / 64 * (T : ℝ)) ^ 2)⁻¹ := by
    intro K
    by_cases hgt : (ε / 16) * (T : ℝ) < (maskStuffCount L F T z K : ℝ)
    · simp only [hgt, ↓reduceIte, ← div_eq_mul_inv]
      rw [one_le_div (sq_pos_of_pos hgap)]
      have hdiff : ε / 64 * (T : ℝ) ≤ ∑ i : Fin (T + 2 * F), (I i K - μi i) := by
        rw [Finset.sum_sub_distrib, ← hsum_eq K]; linarith
      nlinarith
    · simp only [hgt, ↓reduceIte]; positivity
  refine (distExpect_mono _ hpw).trans ?_
  have hmul : distExpect (Bridge.iidDist P (T + 2 * F)) (fun K =>
      (∑ i : Fin (T + 2 * F), (I i K - μi i)) ^ 2 * ((ε / 64 * (T : ℝ)) ^ 2)⁻¹) =
      distExpect (Bridge.iidDist P (T + 2 * F)) (fun K =>
        (∑ i : Fin (T + 2 * F), (I i K - μi i)) ^ 2) * ((ε / 64 * (T : ℝ)) ^ 2)⁻¹ := by
    unfold distExpect; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
  rw [hmul, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  -- Variance bound: `E[(∑ (I_i - μ_i))^2] ≤ (4*L + 1) * (T + 2*F)`!
  have hexpand : ∀ K, (∑ i : Fin (T + 2 * F), (I i K - μi i)) ^ 2 =
      ∑ i : Fin (T + 2 * F), ∑ k : Fin (T + 2 * F), (I i K - μi i) * (I k K - μi k) := by
    intro K; rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  simp_rw [hexpand]
  rw [distExpect_finset_sum]
  have hinner : ∀ i : Fin (T + 2 * F),
      distExpect (Bridge.iidDist P (T + 2 * F)) (fun K => ∑ k : Fin (T + 2 * F), (I i K - μi i) * (I k K - μi k)) ≤
      4 * (L : ℝ) + 1 := by
    intro i
    rw [distExpect_finset_sum]
    have hcov : ∀ k : Fin (T + 2 * F),
        distExpect (Bridge.iidDist P (T + 2 * F)) (fun K => (I i K - μi i) * (I k K - μi k)) ≤
        if i.val ≤ k.val + 2 * L ∧ k.val ≤ i.val + 2 * L then (1 : ℝ) else 0 := by
      intro k
      by_cases hnear : i.val ≤ k.val + 2 * L ∧ k.val ≤ i.val + 2 * L
      · simp only [hnear, ↓reduceIte]
        have hI01 : ∀ (j : Fin (T + 2 * F)) K, 0 ≤ I j K ∧ I j K ≤ 1 := by
          intro j K; dsimp only [I]; split_ifs <;> norm_num
        have hμ01 : ∀ j, 0 ≤ μi j ∧ μi j ≤ 1 := by
          intro j
          exact ⟨(distExpect_const _ 0).symm.le.trans (distExpect_mono _ fun K => (hI01 j K).1),
            (distExpect_mono _ fun K => (hI01 j K).2).trans (distExpect_const _ 1).le⟩
        refine (distExpect_mono _ fun K => ?_).trans (distExpect_const _ 1).le
        nlinarith [(hI01 i K).1, (hI01 i K).2, (hI01 k K).1, (hI01 k K).2,
          (hμ01 i).1, (hμ01 i).2, (hμ01 k).1, (hμ01 k).2]
      · simp only [hnear, ↓reduceIte]
        have hdisj : Disjoint (A i) (A k) := by
          rw [Finset.disjoint_left]; intro t hti htk
          by_cases hi : 2 * (L - 1) ≤ i.val <;> by_cases hk : 2 * (L - 1) ≤ k.val
          · simp only [A, hi, hk, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hti htk
            obtain ⟨j1, hj1⟩ := hti; obtain ⟨j2, hj2⟩ := htk
            have h1 := congrArg Fin.val hj1; have h2 := congrArg Fin.val hj2
            dsimp only at h1 h2; omega
          · simp [A, hk] at htk
          · simp [A, hi] at hti
          · simp [A, hi] at hti
        rw [iidDist_expect_mul_of_disjoint P (A i) (A k) hdisj
          (fun K => I i K - μi i) (fun K => I k K - μi k)
          (fun K1 K2 h => by rw [hI_dep i K1 K2 h]) (fun K1 K2 h => by rw [hI_dep k K1 K2 h])]
        have hzero : distExpect (Bridge.iidDist P (T + 2 * F)) (fun K => I i K - μi i) = 0 := by
          rw [distExpect_sub, distExpect_const]; simp [μi]
        rw [hzero, zero_mul]
    refine (Finset.sum_le_sum fun k _ => hcov k).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : (Finset.univ.filter fun k : Fin (T + 2 * F) => i.val ≤ k.val + 2 * L ∧ k.val ≤ i.val + 2 * L).card ≤ 4 * L + 1 := by
      have hinj : (Finset.univ.filter fun k : Fin (T + 2 * F) => i.val ≤ k.val + 2 * L ∧ k.val ≤ i.val + 2 * L).card ≤
          (Finset.Icc (i.val - 2 * L) (i.val + 2 * L)).card := by
        apply Finset.card_le_card_of_injOn Fin.val
        · intro k hk; rw [Finset.mem_coe, Finset.mem_filter] at hk
          rw [Finset.mem_coe, Finset.mem_Icc]; omega
        · intro a _ b _ h; exact Fin.ext h
      have hIcc : (Finset.Icc (i.val - 2 * L) (i.val + 2 * L)).card ≤ 4 * L + 1 := by
        rw [Nat.card_Icc]; omega
      exact hinj.trans hIcc
    exact_mod_cast hcard_le
  calc ∑ i : Fin (T + 2 * F), distExpect (Bridge.iidDist P (T + 2 * F)) (fun K => ∑ k : Fin (T + 2 * F), (I i K - μi i) * (I k K - μi k))
      ≤ ∑ _i : Fin (T + 2 * F), (4 * (L : ℝ) + 1) := Finset.sum_le_sum fun i _ => hinner i
    _ = (4 * (L : ℝ) + 1) * (T + 2 * F : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Expected credit lower bound for each frame `r` (with `(2*F + 24) * (r + 1) ≤ N`):
`E_e[frameCredit L F N e r] ≥ 2*F * (1 - (12.02 * L + 39.06) * ε - 12 * ε^4)`. -/
private theorem frameCredit_expect_lower {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-12 : ℤ))
    {N r : ℕ}
    (hfit : (2 * Nat.ceil (1 / ε) + 24) * (r + 1) ≤ N) :
    let L : ℕ := Nat.ceil (Real.logb 2 (1 / ε)) + 6
    let F : ℕ := Nat.ceil (1 / ε)
    (2 * (F : ℝ)) * (1 - (12.02 * (L : ℝ) + 39.06) * ε - 12 * ε ^ 4) ≤
      maskExpect ε hε0.le (hε1.le.trans (by norm_num))
        (fun e : Fin N → Bool => frameCredit L F N e r) := by
  intro L F
  have hε_small : ε < 1 / 4096 := by
    have hpow : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
    rwa [hpow] at hε1
  have hε1' : ε ≤ 1 := by linarith
  set P := ProbDist.bernoulli ε hε0.le hε1'
  have hF_le : (F : ℝ) ≤ 1 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2Fε : (2 * (F : ℝ)) * ε ≤ 2 + 2 * ε := by
    dsimp only [F] at hF_le ⊢
    calc (2 * (Nat.ceil (1 / ε) : ℝ)) * ε = 2 * ((Nat.ceil (1 / ε) : ℝ) * ε) := by ring
      _ ≤ 2 * ((1 / ε + 1) * ε) := by nlinarith [hF_le, hε0]
      _ = 2 + 2 * ε := by field_simp [hε0.ne']
  have hbase_le : (2 * F + 24) * r + 2 * F ≤ N := by dsimp only [F]; nlinarith
  -- Pointwise lower bound: `frameCredit r ≥ 2*F - (6*L + 21) * E_r - 2*F * (1_{¬clean} + 1_{¬ckA} + 1_{¬ckB} + 1_{r>0 ∧ ¬ckA_{r-1}} + 1_{r>0 ∧ ¬ckB_{r-1}})`!
  -- Wait: bound each bad indicator directly by sums of 1-, 2-, and 4-slot erasure indicators!
  let badTail (e : Fin N → Bool) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * F) => 2 * F ≤ j.val + 2 * L + 6),
      if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true then (1 : ℝ) else 0
  let badPair (e : Fin N → Bool) : ℝ :=
    ∑ j : Fin (2 * F), ∑ d : Fin (2 * L + 6),
      if h : j.val + d.val + 1 < 2 * F then
        if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true ∧
           e ⟨(2 * F + 24) * r + (j.val + d.val + 1), by omega⟩ = true then (1 : ℝ) else 0
      else 0
  let badCkpt (off : ℕ) (hoff : off + 24 ≤ N) (step : ℕ) (hstep : step ≤ 1) (e : Fin N → Bool) : ℝ :=
    ∑ j : Fin 3, if ∀ k : Fin 4, e ⟨off + 2 * (4 * j.val + k.val) + step, by have := j.isLt; have := k.isLt; omega⟩ = true then (1 : ℝ) else 0
  have hckA_off : (2 * F + 24) * r + 2 * F + 24 ≤ N := by nlinarith
  have hck_prev_off : ∀ hr : 0 < r, (2 * F + 24) * (r - 1) + 2 * F + 24 ≤ N := by
    intro hr; nlinarith [Nat.sub_add_cancel hr]
  have hbad_ind : ∀ e : Fin N → Bool,
      (if isStrongGoodFrame L F N e r then (0 : ℝ) else 1) ≤
      badTail e + badPair e +
      badCkpt ((2 * F + 24) * r + 2 * F) hckA_off 0 (by omega) e +
      badCkpt ((2 * F + 24) * r + 2 * F) hckA_off 1 (by omega) e +
      (if hr : 0 < r then
        badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 0 (by omega) e +
        badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 1 (by omega) e
       else 0) := by
    intro e
    have hnn_t : 0 ≤ badTail e := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn_p : 0 ≤ badPair e := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn_c : ∀ off hoff st hst, 0 ≤ badCkpt off hoff st hst e := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn_prev : 0 ≤ (if hr : 0 < r then badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 0 (by omega) e +
        badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 1 (by omega) e else 0) := by
      split_ifs with hr
      · exact add_nonneg (hnn_c _ (hck_prev_off hr) 0 (by omega)) (hnn_c _ (hck_prev_off hr) 1 (by omega))
      · exact le_refl 0
    by_cases hg : isStrongGoodFrame L F N e r
    · simp only [hg, ↓reduceIte]
      linarith [hnn_t, hnn_p, hnn_c _ hckA_off 0 (by omega), hnn_c _ hckA_off 1 (by omega), hnn_prev]
    · simp only [hg, ↓reduceIte]
      -- At least one of the 5 conditions in `isStrongGoodFrame` fails!
      unfold isStrongGoodFrame isCleanFrame CleanFrameErasures at hg
      push Not at hg
      by_cases hprev_ok : r = 0 ∨ (ckpt12Good (frameCkptA F N e (r - 1)) ∧ ckpt12Good (frameCkptB F N e (r - 1)))
      · have hcl_fail := hg hprev_ok
        by_cases htail : ∀ t < 2 * F, frameDataErasures F N e r t = true → t + 2 * L + 6 < 2 * F
        · by_cases hpair : ∀ t1 t2, t1 < t2 → t2 < 2 * F → frameDataErasures F N e r t1 = true → frameDataErasures F N e r t2 = true → t1 + 2 * L + 6 < t2
          · have hck_fail := hcl_fail ⟨htail, fun t1 t2 h12 ht2 he1 he2 => by have := hpair t1 t2 h12 ht2 he1 he2; omega⟩
            by_cases hckA : ckpt12Good (frameCkptA F N e r)
            · have hckB := hck_fail hckA
              unfold ckpt12Good at hckB; push Not at hckB
              obtain ⟨j, hj⟩ := hckB
              have hall : ∀ k : Fin 4, e ⟨(2 * F + 24) * r + 2 * F + 2 * (4 * j.val + k.val) + 1, by have := j.isLt; have := k.isLt; omega⟩ = true := by
                intro k; have h := hj k; simp only [frameCkptB, show (2 * F + 24) * r + 2 * F + 2 * (4 * j.val + k.val) + 1 < N by have := j.isLt; have := k.isLt; omega, ↓reduceDIte] at h
                cases h' : e _ <;> simp_all
              have hge1 : 1 ≤ badCkpt ((2 * F + 24) * r + 2 * F) hckA_off 1 (by omega) e := by
                have h1 := Finset.single_le_sum (f := fun j' : Fin 3 => if ∀ k : Fin 4, e ⟨(2 * F + 24) * r + 2 * F + 2 * (4 * j'.val + k.val) + 1, by have := j'.isLt; have := k.isLt; omega⟩ = true then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
                rw [if_pos hall] at h1; exact h1
              linarith [hnn_t, hnn_p, hnn_c _ hckA_off 0 (by omega), hnn_prev]
            · unfold ckpt12Good at hckA; push Not at hckA
              obtain ⟨j, hj⟩ := hckA
              have hall : ∀ k : Fin 4, e ⟨(2 * F + 24) * r + 2 * F + 2 * (4 * j.val + k.val) + 0, by have := j.isLt; have := k.isLt; omega⟩ = true := by
                intro k; have h := hj k; simp only [frameCkptA, show (2 * F + 24) * r + 2 * F + 2 * (4 * j.val + k.val) < N by have := j.isLt; have := k.isLt; omega, ↓reduceDIte] at h
                cases h' : e _ <;> simp_all
              have hge1 : 1 ≤ badCkpt ((2 * F + 24) * r + 2 * F) hckA_off 0 (by omega) e := by
                have h1 := Finset.single_le_sum (f := fun j' : Fin 3 => if ∀ k : Fin 4, e ⟨(2 * F + 24) * r + 2 * F + 2 * (4 * j'.val + k.val) + 0, by have := j'.isLt; have := k.isLt; omega⟩ = true then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
                rw [if_pos hall] at h1; exact h1
              linarith [hnn_t, hnn_p, hnn_c _ hckA_off 1 (by omega), hnn_prev]
          · push Not at hpair
            obtain ⟨t1, t2, hlt12, hlt2, her1, her2, hdiff⟩ := hpair
            have h1 : e ⟨(2 * F + 24) * r + t1, by omega⟩ = true := by
              simpa [frameDataErasures, show (2 * F + 24) * r + t1 < N by omega] using her1
            have h2 : e ⟨(2 * F + 24) * r + t2, by omega⟩ = true := by
              simpa [frameDataErasures, show (2 * F + 24) * r + t2 < N by omega] using her2
            let j : Fin (2 * F) := ⟨t1, by omega⟩
            let d : Fin (2 * L + 6) := ⟨t2 - t1 - 1, by omega⟩
            have hge1 : 1 ≤ badPair e := by
              have hin : (1 : ℝ) ≤ ∑ d' : Fin (2 * L + 6),
                  if h : j.val + d'.val + 1 < 2 * F then
                    if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true ∧
                       e ⟨(2 * F + 24) * r + (j.val + d'.val + 1), by omega⟩ = true then (1 : ℝ) else 0
                  else 0 := by
                have hle := Finset.single_le_sum (f := fun d' : Fin (2 * L + 6) =>
                  if h : j.val + d'.val + 1 < 2 * F then
                    if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true ∧
                       e ⟨(2 * F + 24) * r + (j.val + d'.val + 1), by omega⟩ = true then (1 : ℝ) else 0
                  else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ d)
                have hjd : j.val + d.val + 1 = t2 := by dsimp [j, d]; omega
                simpa [j, hjd, hlt2, h1, h2] using hle
              exact hin.trans (Finset.single_le_sum (f := fun j' : Fin (2 * F) =>
                ∑ d' : Fin (2 * L + 6),
                  if h : j'.val + d'.val + 1 < 2 * F then
                    if e ⟨(2 * F + 24) * r + j'.val, by have := j'.isLt; omega⟩ = true ∧
                       e ⟨(2 * F + 24) * r + (j'.val + d'.val + 1), by omega⟩ = true then (1 : ℝ) else 0
                  else 0) (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j))
            linarith [hnn_t, hnn_c _ hckA_off 0 (by omega), hnn_c _ hckA_off 1 (by omega), hnn_prev]
        · push Not at htail
          obtain ⟨t, ht, hert, hge⟩ := htail
          have h1 : e ⟨(2 * F + 24) * r + t, by omega⟩ = true := by
            simpa [frameDataErasures, show (2 * F + 24) * r + t < N by omega] using hert
          have hge1 : 1 ≤ badTail e := by
            have hmem : (⟨t, ht⟩ : Fin (2 * F)) ∈ Finset.univ.filter (fun j : Fin (2 * F) => 2 * F ≤ j.val + 2 * L + 6) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hle := Finset.single_le_sum (f := fun j : Fin (2 * F) =>
              if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hmem
            rw [if_pos h1] at hle; exact hle
          linarith [hnn_p, hnn_c _ hckA_off 0 (by omega), hnn_c _ hckA_off 1 (by omega), hnn_prev]
      · push Not at hprev_ok
        obtain ⟨hr_ne, hck_prev⟩ := hprev_ok
        have hr : 0 < r := Nat.pos_of_ne_zero hr_ne
        have hge1 : 1 ≤ badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 0 (by omega) e +
            badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 1 (by omega) e := by
          by_cases hA : ckpt12Good (frameCkptA F N e (r - 1))
          · have hB := hck_prev hA; unfold ckpt12Good at hB; push Not at hB
            obtain ⟨j, hj⟩ := hB
            have hall : ∀ k : Fin 4, e ⟨(2 * F + 24) * (r - 1) + 2 * F + 2 * (4 * j.val + k.val) + 1, by have := j.isLt; have := k.isLt; omega⟩ = true := by
              intro k; have h := hj k; simp only [frameCkptB, show (2 * F + 24) * (r - 1) + 2 * F + 2 * (4 * j.val + k.val) + 1 < N by have := j.isLt; have := k.isLt; omega, ↓reduceDIte] at h
              cases h' : e _ <;> simp_all
            have h1 := Finset.single_le_sum (f := fun j' : Fin 3 => if ∀ k : Fin 4, e ⟨(2 * F + 24) * (r - 1) + 2 * F + 2 * (4 * j'.val + k.val) + 1, by have := j'.isLt; have := k.isLt; omega⟩ = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
            rw [if_pos hall] at h1
            have h1' : 1 ≤ badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 1 (by omega) e := h1
            linarith [hnn_c _ (hck_prev_off hr) 0 (by omega)]
          · unfold ckpt12Good at hA; push Not at hA
            obtain ⟨j, hj⟩ := hA
            have hall : ∀ k : Fin 4, e ⟨(2 * F + 24) * (r - 1) + 2 * F + 2 * (4 * j.val + k.val) + 0, by have := j.isLt; have := k.isLt; omega⟩ = true := by
              intro k; have h := hj k; simp only [frameCkptA, show (2 * F + 24) * (r - 1) + 2 * F + 2 * (4 * j.val + k.val) < N by have := j.isLt; have := k.isLt; omega, ↓reduceDIte] at h
              cases h' : e _ <;> simp_all
            have h1 := Finset.single_le_sum (f := fun j' : Fin 3 => if ∀ k : Fin 4, e ⟨(2 * F + 24) * (r - 1) + 2 * F + 2 * (4 * j'.val + k.val) + 0, by have := j'.isLt; have := k.isLt; omega⟩ = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
            rw [if_pos hall] at h1
            have h1' : 1 ≤ badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 0 (by omega) e := h1
            linarith [hnn_c _ (hck_prev_off hr) 1 (by omega)]
        simp only [hr, ↓reduceDIte]
        linarith [hnn_t, hnn_p, hnn_c _ hckA_off 0 (by omega), hnn_c _ hckA_off 1 (by omega)]
  -- Pointwise lower bound on `frameCredit`:
  have hfc_ge : ∀ e : Fin N → Bool,
      (2 * (F : ℝ)) - (6 * (L : ℝ) + 21) * (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ) -
      (2 * (F : ℝ)) * (if isStrongGoodFrame L F N e r then (0 : ℝ) else 1) ≤ frameCredit L F N e r := by
    intro e; unfold frameCredit
    by_cases hg : isStrongGoodFrame L F N e r
    · simp [hg]
    · simp only [hg, ↓reduceIte, mul_one, sub_self]
      have : (0 : ℝ) ≤ (6 * (L : ℝ) + 21) * (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ) := by positivity
      linarith
  -- Now bound each expectation using `iidDist_expect_pattern`!
  have hE_single : ∀ idx : Fin N,
      distExpect (Bridge.iidDist P N) (fun e => if e idx = true then (1 : ℝ) else 0) = ε := by
    intro idx
    have := iidDist_expect_pattern P {idx} (fun _ => true)
    simpa [P, ProbDist.bernoulli] using this
  have hE_pair : ∀ (i1 i2 : Fin N), i1 ≠ i2 →
      distExpect (Bridge.iidDist P N) (fun e => if e i1 = true ∧ e i2 = true then (1 : ℝ) else 0) = ε ^ 2 := by
    intro i1 i2 hne
    have h1 := iidDist_expect_pattern P {i1, i2} (fun _ => true)
    have hiff : ∀ e : Fin N → Bool, (∀ i ∈ ({i1, i2} : Finset (Fin N)), e i = true) ↔ (e i1 = true ∧ e i2 = true) := by
      intro e; simp
    simp_rw [hiff] at h1
    rw [h1, Finset.prod_pair hne]; simp [P, ProbDist.bernoulli, sq]
  have hE_er : distExpect (Bridge.iidDist P N) (fun e => (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ)) =
      (2 * (F : ℝ)) * ε := by
    have her_sum : ∀ e : Fin N → Bool,
        (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ) =
        ∑ j : Fin (2 * F), if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true then (1 : ℝ) else 0 := by
      intro e
      have hgen : ∀ (m : ℕ) (hm : m ≤ 2 * F),
          (erasureCount (frameDataErasures F N e r) 0 m : ℝ) =
          ∑ j : Fin m, if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true then (1 : ℝ) else 0 := by
        intro m; induction m with
        | zero => intro _; simp [erasureCount]
        | succ m ihm =>
          intro hm
          rw [erasureCount_add, Nat.cast_add, ihm (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
          congr 1
          simp [erasureCount, frameDataErasures, show (2 * F + 24) * r + m < N by omega]
      exact hgen (2 * F) le_rfl
    simp_rw [her_sum]; rw [distExpect_finset_sum]
    simp_rw [hE_single]; simp [mul_comm]
  have hE_tail : distExpect (Bridge.iidDist P N) badTail ≤ (2 * (L : ℝ) + 6) * ε := by
    dsimp only [badTail]; rw [distExpect_finset_sum]
    simp_rw [hE_single, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun j : Fin (2 * F) => 2 * F ≤ j.val + 2 * L + 6).card ≤ 2 * L + 6 := by
      have hinj : (Finset.univ.filter fun j : Fin (2 * F) => 2 * F ≤ j.val + 2 * L + 6).card ≤
          (Finset.Ico (2 * F - (2 * L + 6)) (2 * F)).card := by
        apply Finset.card_le_card_of_injOn Fin.val
        · intro j hj; rw [Finset.mem_coe, Finset.mem_filter] at hj
          rw [Finset.mem_coe, Finset.mem_Ico]; exact ⟨by omega, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
      exact hinj.trans (by rw [Nat.card_Ico]; omega)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hε0.le
  have hE_pair_tot : distExpect (Bridge.iidDist P N) badPair ≤ (2 * (F : ℝ)) * (2 * (L : ℝ) + 6) * ε ^ 2 := by
    dsimp only [badPair]; rw [distExpect_finset_sum]
    have hinner : ∀ j : Fin (2 * F),
        distExpect (Bridge.iidDist P N) (fun e => ∑ d : Fin (2 * L + 6),
          if h : j.val + d.val + 1 < 2 * F then
            if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true ∧
               e ⟨(2 * F + 24) * r + (j.val + d.val + 1), by omega⟩ = true then (1 : ℝ) else 0
          else 0) ≤ (2 * (L : ℝ) + 6) * ε ^ 2 := by
      intro j; rw [distExpect_finset_sum]
      calc ∑ d : Fin (2 * L + 6), distExpect (Bridge.iidDist P N) (fun e =>
              if h : j.val + d.val + 1 < 2 * F then
                if e ⟨(2 * F + 24) * r + j.val, by have := j.isLt; omega⟩ = true ∧
                   e ⟨(2 * F + 24) * r + (j.val + d.val + 1), by omega⟩ = true then (1 : ℝ) else 0
              else 0)
          ≤ ∑ _d : Fin (2 * L + 6), ε ^ 2 := Finset.sum_le_sum fun d _ => by
              by_cases h : j.val + d.val + 1 < 2 * F
              · simp only [h, ↓reduceDIte]
                rw [hE_pair _ _ (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)]
              · simp only [h, ↓reduceDIte, distExpect_const]; positivity
        _ = (2 * (L : ℝ) + 6) * ε ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    refine (Finset.sum_le_sum fun j _ => hinner j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact le_of_eq (by ring)
  have hE_ckpt : ∀ (off : ℕ) (hoff : off + 24 ≤ N) (step : ℕ) (hstep : step ≤ 1),
      distExpect (Bridge.iidDist P N) (badCkpt off hoff step hstep) = 3 * ε ^ 4 := by
    intro off hoff step hstep; dsimp only [badCkpt]; rw [distExpect_finset_sum]
    have hterm : ∀ j : Fin 3, distExpect (Bridge.iidDist P N) (fun e =>
        if ∀ k : Fin 4, e ⟨off + 2 * (4 * j.val + k.val) + step, by have := j.isLt; have := k.isLt; omega⟩ = true then (1 : ℝ) else 0) = ε ^ 4 := by
      intro j
      let S4 : Finset (Fin N) := Finset.univ.image (fun k : Fin 4 => ⟨off + 2 * (4 * j.val + k.val) + step, by have := j.isLt; have := k.isLt; omega⟩)
      have hcard4 : S4.card = 4 := by
        rw [Finset.card_image_of_injective _ (fun k1 k2 heq => by
          apply Fin.ext; have := congrArg Fin.val heq; dsimp at this; omega)]
        simp
      have h1 := iidDist_expect_pattern P S4 (fun _ => true)
      have hiff : ∀ e : Fin N → Bool, (∀ i ∈ S4, e i = true) ↔
          (∀ k : Fin 4, e ⟨off + 2 * (4 * j.val + k.val) + step, by have := j.isLt; have := k.isLt; omega⟩ = true) := by
        intro e; simp [S4]
      simp_rw [hiff] at h1
      rw [h1, Finset.prod_const, hcard4]; dsimp only [P, ProbDist.bernoulli]; simp
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hE_bad : distExpect (Bridge.iidDist P N) (fun e => if isStrongGoodFrame L F N e r then (0 : ℝ) else 1) ≤
      (2 * (L : ℝ) + 6) * ε + (2 * (F : ℝ)) * (2 * (L : ℝ) + 6) * ε ^ 2 + 12 * ε ^ 4 := by
    refine (distExpect_mono _ hbad_ind).trans ?_
    rw [distExpect_add, distExpect_add, distExpect_add, distExpect_add]
    have hprev_le : distExpect (Bridge.iidDist P N) (fun e =>
        if hr : 0 < r then
          badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 0 (by omega) e +
          badCkpt ((2 * F + 24) * (r - 1) + 2 * F) (hck_prev_off hr) 1 (by omega) e
        else 0) ≤ 6 * ε ^ 4 := by
      by_cases hr : 0 < r
      · simp only [hr, ↓reduceDIte, distExpect_add, hE_ckpt _ _ 0 (by omega), hE_ckpt _ _ 1 (by omega)]
        linarith
      · simp only [hr, ↓reduceDIte, distExpect_const]; positivity
    rw [hE_ckpt _ hckA_off 0 (by omega), hE_ckpt _ hckA_off 1 (by omega)]
    linarith [hE_tail, hE_pair_tot, hprev_le]
  -- Combine into `maskExpect`:
  change _ ≤ distExpect (Bridge.iidDist P N) (fun e => frameCredit L F N e r)
  have hstep1 := distExpect_mono (Bridge.iidDist P N) hfc_ge
  rw [distExpect_sub, distExpect_sub, distExpect_const] at hstep1
  have hmul1 : distExpect (Bridge.iidDist P N) (fun e => (6 * (L : ℝ) + 21) * (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ)) =
      (6 * (L : ℝ) + 21) * ((2 * (F : ℝ)) * ε) := by
    rw [← hE_er]; unfold distExpect
    have : ∀ e, (Bridge.iidDist P N).pmf e * ((6 * (L : ℝ) + 21) * (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ)) =
        (6 * (L : ℝ) + 21) * ((Bridge.iidDist P N).pmf e * (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ)) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum]
  have hmul2 : distExpect (Bridge.iidDist P N) (fun e => (2 * (F : ℝ)) * (if isStrongGoodFrame L F N e r then (0 : ℝ) else 1)) =
      (2 * (F : ℝ)) * distExpect (Bridge.iidDist P N) (fun e => if isStrongGoodFrame L F N e r then (0 : ℝ) else 1) := by
    unfold distExpect
    have : ∀ e, (Bridge.iidDist P N).pmf e * ((2 * (F : ℝ)) * (if isStrongGoodFrame L F N e r then (0 : ℝ) else 1)) =
        (2 * (F : ℝ)) * ((Bridge.iidDist P N).pmf e * (if isStrongGoodFrame L F N e r then (0 : ℝ) else 1)) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum]
  rw [hmul1, hmul2] at hstep1
  have h2F_nn : 0 ≤ 2 * (F : ℝ) := by positivity
  have hL_nn : 0 ≤ (L : ℝ) := by positivity
  have hbad_bound : (2 * (L : ℝ) + 6) * ε + (2 * (F : ℝ)) * (2 * (L : ℝ) + 6) * ε ^ 2 + 12 * ε ^ 4 ≤
      (6.02 * (L : ℝ) + 18.06) * ε + 12 * ε ^ 4 := by
    have hprod : (2 * (F : ℝ)) * ε ^ 2 ≤ (2 + 2 * ε) * ε := by
      have := mul_le_mul_of_nonneg_right h2Fε hε0.le
      linarith [show (2 * (F : ℝ)) * ε * ε = (2 * (F : ℝ)) * ε ^ 2 by ring]
    have hmulL := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * (L : ℝ) + 6 by positivity)
    have hassoc : (2 * (F : ℝ)) * (2 * (L : ℝ) + 6) * ε ^ 2 = (2 * (L : ℝ) + 6) * ((2 * (F : ℝ)) * ε ^ 2) := by ring
    have h2ε : 2 * ε ≤ 0.01 := by linarith
    have h1 := mul_le_mul_of_nonneg_left h2ε (show 0 ≤ (2 * (L : ℝ) + 6) * ε by positivity)
    have h2 : (2 * (L : ℝ) + 6) * ((2 + 2 * ε) * ε) = 2 * (2 * (L : ℝ) + 6) * ε + (2 * (L : ℝ) + 6) * ε * (2 * ε) := by ring
    have h3 : (2 * (L : ℝ) + 6) * ε + 2 * (2 * (L : ℝ) + 6) * ε + (2 * (L : ℝ) + 6) * ε * 0.01 = (6.02 * (L : ℝ) + 18.06) * ε := by ring
    linarith [hmulL, hassoc, h1, h2, h3]
  have hfinal := mul_le_mul_of_nonneg_left (hE_bad.trans hbad_bound) h2F_nn
  have hdist : (2 * (F : ℝ)) * (1 - (12.02 * (L : ℝ) + 39.06) * ε - 12 * ε ^ 4) =
      2 * (F : ℝ) - (6 * (L : ℝ) + 21) * ((2 * (F : ℝ)) * ε) -
      (2 * (F : ℝ)) * ((6.02 * (L : ℝ) + 18.06) * ε + 12 * ε ^ 4) := by ring
  change (2 * (F : ℝ)) * (1 - (12.02 * (L : ℝ) + 39.06) * ε - 12 * ε ^ 4) ≤ _
  linarith [hstep1, hfinal, hdist]

/-- 1-dependent Chebyshev lower tail for `∑_{r : Fin M} frameCredit L F N e r`:
whenever `μ > 0`, `γ > 0`, and `∀ r : Fin M, μ ≤ E[frameCredit r]`,
`Pr_e[∑_{r < M} frameCredit r < (1 - γ) * M * μ] ≤ 12 * B^2 / (M * γ^2 * μ^2)`
where `B = (6 * L + 22) * (2 * F)`. -/
private theorem frameCredit_1dep_chebyshev {L F N M : ℕ} {ε μ γ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : 0 < M) (hfit : (2 * F + 24) * M ≤ N)
    (hμ : 0 < μ) (hγ : 0 < γ)
    (hmean : ∀ r : Fin M, μ ≤ maskExpect ε hε0 hε1 (fun e : Fin N → Bool => frameCredit L F N e r.val)) :
    let B : ℝ := (6 * (L : ℝ) + 22) * (2 * (F : ℝ))
    maskExpect ε hε0 hε1 (fun e : Fin N → Bool =>
      if (∑ r : Fin M, frameCredit L F N e r.val) < (1 - γ) * (M : ℝ) * μ then (1 : ℝ) else 0) ≤
    12 * B ^ 2 / ((M : ℝ) * γ ^ 2 * μ ^ 2) := by
  intro B
  set P := ProbDist.bernoulli ε hε0 hε1
  set μr : Fin M → ℝ := fun r => maskExpect ε hε0 hε1 (fun e : Fin N → Bool => frameCredit L F N e r.val)
  have hμtot : (M : ℝ) * μ ≤ ∑ r : Fin M, μr r := by
    calc (M : ℝ) * μ = ∑ _r : Fin M, μ := by simp
      _ ≤ ∑ r : Fin M, μr r := Finset.sum_le_sum fun r _ => hmean r
  have hgap : 0 < γ * (M : ℝ) * μ := by positivity
  have hpw : ∀ e : Fin N → Bool,
      (if (∑ r : Fin M, frameCredit L F N e r.val) < (1 - γ) * (M : ℝ) * μ then (1 : ℝ) else 0) ≤
      ((∑ r : Fin M, (frameCredit L F N e r.val - μr r)) ^ 2) * ((γ * (M : ℝ) * μ) ^ 2)⁻¹ := by
    intro e
    by_cases hlt : (∑ r : Fin M, frameCredit L F N e r.val) < (1 - γ) * (M : ℝ) * μ
    · simp only [hlt, ↓reduceIte, ← div_eq_mul_inv]
      rw [one_le_div (sq_pos_of_pos hgap)]
      have hneg : ∑ r : Fin M, (frameCredit L F N e r.val - μr r) ≤ -(γ * (M : ℝ) * μ) := by
        rw [Finset.sum_sub_distrib]; linarith
      nlinarith
    · simp only [hlt, ↓reduceIte]; positivity
  refine (maskExpect_mono hpw).trans ?_
  change distExpect (Bridge.iidDist P N) _ ≤ _
  have hmul : distExpect (Bridge.iidDist P N) (fun e =>
      (∑ r : Fin M, (frameCredit L F N e r.val - μr r)) ^ 2 * ((γ * (M : ℝ) * μ) ^ 2)⁻¹) =
      distExpect (Bridge.iidDist P N) (fun e =>
        (∑ r : Fin M, (frameCredit L F N e r.val - μr r)) ^ 2) * ((γ * (M : ℝ) * μ) ^ 2)⁻¹ := by
    unfold distExpect; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
  rw [hmul, ← div_eq_mul_inv]
  -- Support of `frameCredit r` is `[(r-1)*(2F+24) + 2F, (r+1)*(2F+24))`!
  let supp (r : Fin M) : Finset (Fin N) :=
    Finset.univ.filter fun t : Fin N =>
      (if r.val = 0 then 0 else (2 * F + 24) * (r.val - 1) + 2 * F) ≤ t.val ∧
      t.val < (2 * F + 24) * (r.val + 1)
  have hdep : ∀ (r : Fin M) (e1 e2 : Fin N → Bool),
      (∀ t ∈ supp r, e1 t = e2 t) → frameCredit L F N e1 r.val = frameCredit L F N e2 r.val := by
    intro r e1 e2 hEq
    have hdata : ∀ t < 2 * F, frameDataErasures F N e1 r.val t = frameDataErasures F N e2 r.val t := by
      intro t ht
      have hlt : (2 * F + 24) * r.val + t < N := by nlinarith [r.isLt]
      simp only [frameDataErasures, hlt, ↓reduceDIte]
      apply hEq; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, by dsimp; nlinarith⟩
      dsimp only; split_ifs with hr0
      · omega
      · have : 1 ≤ r.val := Nat.pos_of_ne_zero hr0; nlinarith [Nat.sub_add_cancel this]
    have hckA : frameCkptA F N e1 r.val = frameCkptA F N e2 r.val := by
      funext s; have hlt : (2 * F + 24) * r.val + 2 * F + 2 * s.val < N := by have := s.isLt; nlinarith [r.isLt]
      simp only [frameCkptA, hlt, ↓reduceDIte]
      apply hEq; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, by dsimp; have := s.isLt; nlinarith⟩
      dsimp only; split_ifs with hr0
      · omega
      · have : 1 ≤ r.val := Nat.pos_of_ne_zero hr0; nlinarith [Nat.sub_add_cancel this]
    have hckB : frameCkptB F N e1 r.val = frameCkptB F N e2 r.val := by
      funext s; have hlt : (2 * F + 24) * r.val + 2 * F + 2 * s.val + 1 < N := by have := s.isLt; nlinarith [r.isLt]
      simp only [frameCkptB, hlt, ↓reduceDIte]
      apply hEq; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, by dsimp; have := s.isLt; nlinarith⟩
      dsimp only; split_ifs with hr0
      · omega
      · have : 1 ≤ r.val := Nat.pos_of_ne_zero hr0; nlinarith [Nat.sub_add_cancel this]
    have hprevA : r.val ≠ 0 → frameCkptA F N e1 (r.val - 1) = frameCkptA F N e2 (r.val - 1) := by
      intro hr0; funext s
      have h1 : 1 ≤ r.val := Nat.pos_of_ne_zero hr0
      have hlt : (2 * F + 24) * (r.val - 1) + 2 * F + 2 * s.val < N := by have := s.isLt; nlinarith [r.isLt, Nat.sub_add_cancel h1]
      simp only [frameCkptA, hlt, ↓reduceDIte]
      apply hEq; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only; simp only [hr0, ↓reduceIte]; omega
      · dsimp only; have := s.isLt; nlinarith [Nat.sub_add_cancel h1]
    have hprevB : r.val ≠ 0 → frameCkptB F N e1 (r.val - 1) = frameCkptB F N e2 (r.val - 1) := by
      intro hr0; funext s
      have h1 : 1 ≤ r.val := Nat.pos_of_ne_zero hr0
      have hlt : (2 * F + 24) * (r.val - 1) + 2 * F + 2 * s.val + 1 < N := by have := s.isLt; nlinarith [r.isLt, Nat.sub_add_cancel h1]
      simp only [frameCkptB, hlt, ↓reduceDIte]
      apply hEq; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only; simp only [hr0, ↓reduceIte]; omega
      · dsimp only; have := s.isLt; nlinarith [Nat.sub_add_cancel h1]
    have her_eq : erasureCount (frameDataErasures F N e1 r.val) 0 (2 * F) =
        erasureCount (frameDataErasures F N e2 r.val) 0 (2 * F) := by
      have hgen : ∀ m ≤ 2 * F, erasureCount (frameDataErasures F N e1 r.val) 0 m =
          erasureCount (frameDataErasures F N e2 r.val) 0 m := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm; rw [erasureCount_add, erasureCount_add, ihm (Nat.le_of_succ_le hm)]
          simp [erasureCount, hdata m (by omega)]
      exact hgen (2 * F) le_rfl
    have hcl_eq : CleanFrameErasures L F (frameDataErasures F N e1 r.val) ↔
        CleanFrameErasures L F (frameDataErasures F N e2 r.val) := by
      unfold CleanFrameErasures
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨fun t ht he => h1 t ht (by rw [hdata t ht]; exact he),
          fun t1 t2 h12 ht2 he1 he2 => h2 t1 t2 h12 ht2 (by rw [hdata t1 (by omega)]; exact he1) (by rw [hdata t2 ht2]; exact he2)⟩
      · rintro ⟨h1, h2⟩; refine ⟨fun t ht he => h1 t ht (by rw [← hdata t ht]; exact he),
          fun t1 t2 h12 ht2 he1 he2 => h2 t1 t2 h12 ht2 (by rw [← hdata t1 (by omega)]; exact he1) (by rw [← hdata t2 ht2]; exact he2)⟩
    have hsg_eq : isStrongGoodFrame L F N e1 r.val ↔ isStrongGoodFrame L F N e2 r.val := by
      unfold isStrongGoodFrame isCleanFrame
      by_cases hr0 : r.val = 0
      · rw [hcl_eq, hckA, hckB]; simp [hr0]
      · rw [hcl_eq, hckA, hckB, hprevA hr0, hprevB hr0]
    unfold frameCredit; simp only [hsg_eq, her_eq]
  have hB_bound : ∀ (r : Fin M) (e : Fin N → Bool), -B ≤ frameCredit L F N e r.val ∧ frameCredit L F N e r.val ≤ B := by
    intro r e
    have her_le : erasureCount (frameDataErasures F N e r.val) 0 (2 * F) ≤ 2 * F := by
      have hgen : ∀ m, erasureCount (frameDataErasures F N e r.val) 0 m ≤ m := by
        intro m; induction m with
        | zero => simp [erasureCount]
        | succ m ihm => rw [erasureCount_add]; simp only [erasureCount]; split_ifs <;> omega
      exact hgen (2 * F)
    have her_R : (erasureCount (frameDataErasures F N e r.val) 0 (2 * F) : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast her_le
    unfold frameCredit; dsimp only [B]
    by_cases hg : isStrongGoodFrame L F N e r.val
    · simp only [hg, ↓reduceIte]
      constructor <;> nlinarith [show (0 : ℝ) ≤ (erasureCount (frameDataErasures F N e r.val) 0 (2 * F) : ℝ) by positivity,
        show (0 : ℝ) ≤ (L : ℝ) by positivity, show (0 : ℝ) ≤ (F : ℝ) by positivity]
    · simp only [hg, ↓reduceIte]
      constructor <;> nlinarith [show (0 : ℝ) ≤ (L : ℝ) by positivity, show (0 : ℝ) ≤ (F : ℝ) by positivity]
  -- Expand variance and use 1-dependence (`|r - r'| ≥ 2` → disjoint supports → covariance 0)!
  have hvar : distExpect (Bridge.iidDist P N) (fun e => (∑ r : Fin M, (frameCredit L F N e r.val - μr r)) ^ 2) ≤
      12 * (M : ℝ) * B ^ 2 := by
    have hexpand : ∀ e, (∑ r : Fin M, (frameCredit L F N e r.val - μr r)) ^ 2 =
        ∑ r : Fin M, ∑ s : Fin M, (frameCredit L F N e r.val - μr r) * (frameCredit L F N e s.val - μr s) := by
      intro e; rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
    simp_rw [hexpand]; rw [distExpect_finset_sum]
    have hinner : ∀ r : Fin M,
        distExpect (Bridge.iidDist P N) (fun e => ∑ s : Fin M, (frameCredit L F N e r.val - μr r) * (frameCredit L F N e s.val - μr s)) ≤
        12 * B ^ 2 := by
      intro r; rw [distExpect_finset_sum]
      have hcov : ∀ s : Fin M,
          distExpect (Bridge.iidDist P N) (fun e => (frameCredit L F N e r.val - μr r) * (frameCredit L F N e s.val - μr s)) ≤
          if r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1 then 4 * B ^ 2 else 0 := by
        intro s
        by_cases hnear : r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1
        · simp only [hnear, ↓reduceIte]
          have hμB : ∀ q : Fin M, -B ≤ μr q ∧ μr q ≤ B := fun q =>
            ⟨(distExpect_const _ (-B)).symm.le.trans (distExpect_mono _ fun e => (hB_bound q e).1),
             (distExpect_mono _ fun e => (hB_bound q e).2).trans (distExpect_const _ B).le⟩
          refine (distExpect_mono _ fun e => ?_).trans (distExpect_const _ (4 * B ^ 2)).le
          have h1 : |frameCredit L F N e r.val - μr r| ≤ 2 * B := abs_le.mpr ⟨by linarith [(hB_bound r e).1, (hμB r).2], by linarith [(hB_bound r e).2, (hμB r).1]⟩
          have h2 : |frameCredit L F N e s.val - μr s| ≤ 2 * B := abs_le.mpr ⟨by linarith [(hB_bound s e).1, (hμB s).2], by linarith [(hB_bound s e).2, (hμB s).1]⟩
          have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by dsimp [B]; positivity)
          rw [← abs_mul] at h3
          exact (le_abs_self _).trans (by linarith)
        · simp only [hnear, ↓reduceIte]
          have hdisj : Disjoint (supp r) (supp s) := by
            rw [Finset.disjoint_left]; intro t htr hts
            rw [Finset.mem_filter] at htr hts
            rcases lt_or_gt_of_ne (show r.val ≠ s.val by omega) with hlt | hgt
            · have h2 : r.val + 2 ≤ s.val := by omega
              have hs0 : s.val ≠ 0 := by omega
              have hts1 := hts.2.1; simp only [hs0, ↓reduceIte] at hts1
              have htr2 := htr.2.2
              have : (2 * F + 24) * (r.val + 1) ≤ (2 * F + 24) * (s.val - 1) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            · have h2 : s.val + 2 ≤ r.val := by omega
              have hr0 : r.val ≠ 0 := by omega
              have htr1 := htr.2.1; simp only [hr0, ↓reduceIte] at htr1
              have hts2 := hts.2.2
              have : (2 * F + 24) * (s.val + 1) ≤ (2 * F + 24) * (r.val - 1) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
          rw [iidDist_expect_mul_of_disjoint P (supp r) (supp s) hdisj
            (fun e => frameCredit L F N e r.val - μr r) (fun e => frameCredit L F N e s.val - μr s)
            (fun e1 e2 h => by rw [hdep r e1 e2 h]) (fun e1 e2 h => by rw [hdep s e1 e2 h])]
          have hzero : distExpect (Bridge.iidDist P N) (fun e => frameCredit L F N e r.val - μr r) = 0 := by
            rw [distExpect_sub, distExpect_const]
            exact sub_self _
          rw [hzero, zero_mul]
      refine (Finset.sum_le_sum fun s _ => hcov s).trans ?_
      have hcard3 : (Finset.univ.filter fun s : Fin M => r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1).card ≤ 3 := by
        have hinj : (Finset.univ.filter fun s : Fin M => r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1).card ≤
            (Finset.Icc (r.val - 1) (r.val + 1)).card := by
          apply Finset.card_le_card_of_injOn Fin.val
          · intro s hs; rw [Finset.mem_coe, Finset.mem_filter] at hs
            rw [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro a _ b _ h; exact Fin.ext h
        exact hinj.trans (by rw [Nat.card_Icc]; omega)
      have hsum_eq : ∑ s : Fin M, (if r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1 then (4 * B ^ 2 : ℝ) else 0) =
          ((Finset.univ.filter fun s : Fin M => r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1).card : ℝ) * (4 * B ^ 2) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have hcR : ((Finset.univ.filter fun s : Fin M => r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1).card : ℝ) ≤ 3 := by exact_mod_cast hcard3
      nlinarith [sq_nonneg B]
    calc ∑ r : Fin M, _ ≤ ∑ _r : Fin M, (12 * B ^ 2) := Finset.sum_le_sum fun r _ => hinner r
      _ = 12 * (M : ℝ) * B ^ 2 := by simp; ring
  calc distExpect (Bridge.iidDist P N) (fun e => (∑ r : Fin M, (frameCredit L F N e r.val - μr r)) ^ 2) / ((γ * (M : ℝ) * μ) ^ 2)
      ≤ (12 * (M : ℝ) * B ^ 2) / ((γ * (M : ℝ) * μ) ^ 2) := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = 12 * B ^ 2 / ((M : ℝ) * γ ^ 2 * μ ^ 2) := by
        have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        field_simp [hMR, hγ.ne', hμ.ne']

/-! #### 6. Multi-frame invariant & Theorem 4 (`small_eps_achievability`) -/

private theorem stepTx_len (L : ℕ) (Kfn : ℕ → Bool) (evalOwn : List Bool → Bool)
    (st : FramePartyState) (t m : ℕ)
    (htau : st.tau.length ≤ m) (hsn : ∀ s, (st.snaps s).tau.length ≤ m) :
    (st.stepTx L Kfn evalOwn t).tau.length ≤ m + 1 ∧
    ∀ s, ((st.stepTx L Kfn evalOwn t).snaps s).tau.length ≤ m + 1 := by
  unfold FramePartyState.stepTx
  cases hmode : st.mode with
  | normal =>
    simp only [hmode]
    by_cases h1 : st.pairedSkipPending
    · simp only [h1, ↓reduceIte]
      refine ⟨Nat.le_succ_of_le htau, fun s => ?_⟩
      by_cases hs : s = t <;> simp [Function.update, hs] <;> [omega; exact Nat.le_succ_of_le (hsn s)]
    · by_cases h2 : st.own = L - 1
      · simp only [h1, h2, ↓reduceIte]
        refine ⟨Nat.le_succ_of_le htau, fun s => ?_⟩
        by_cases hs : s = t <;> simp [Function.update, hs] <;> [omega; exact Nat.le_succ_of_le (hsn s)]
      · simp only [h1, h2, ↓reduceIte]
        refine ⟨by simp [List.length_append]; omega, fun s => ?_⟩
        by_cases hs : s = t <;> simp [Function.update, hs] <;> [omega; exact Nat.le_succ_of_le (hsn s)]
  | recInit _ _ => simp only [hmode]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
  | recReply tEr =>
    simp only [hmode]
    by_cases h : t = tEr + 2 * L + 6
    · simp only [h, ↓reduceIte]
      cases hkind : (st.snaps tEr).kind with
      | data b =>
        simp only [hkind]; refine ⟨?_, fun s => Nat.le_succ_of_le (hsn s)⟩
        have := hsn tEr; simp [List.length_append]; omega
      | stuffedZero => simp only [hkind]; exact ⟨Nat.le_succ_of_le (hsn tEr), fun s => Nat.le_succ_of_le (hsn s)⟩
      | pairedSkip => simp only [hkind]; exact ⟨Nat.le_succ_of_le (hsn tEr), fun s => Nat.le_succ_of_le (hsn s)⟩
    · simp only [h, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
  | abort => simp only [hmode]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩

private theorem stepRx_len (L F : ℕ) (Kfn : ℕ → Bool)
    (st : FramePartyState) (t m : ℕ) (o : Option Bool)
    (htau : st.tau.length ≤ m) (hsn : ∀ s, (st.snaps s).tau.length ≤ m) :
    (st.stepRx L F Kfn t o).tau.length ≤ m + 1 ∧
    ∀ s, ((st.stepRx L F Kfn t o).snaps s).tau.length ≤ m + 1 := by
  unfold FramePartyState.stepRx
  cases hmode : st.mode with
  | normal =>
    simp only [hmode]
    cases o with
    | none =>
      by_cases h : t + 2 * L + 6 ≥ 2 * F <;> simp only [h, ↓reduceIte] <;>
        exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
    | some b =>
      cases b with
      | true =>
        dsimp only
        by_cases h1 : (!st.expectOppSkip && decide (st.opp + 1 ≤ L - 1)) = true
        · simp only [h1, ↓reduceIte]; exact ⟨by simp [List.length_append]; omega, fun s => Nat.le_succ_of_le (hsn s)⟩
        · simp only [h1, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
      | false =>
        by_cases h1 : st.opp = L
        · simp only [h1, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
        · by_cases h2 : st.opp ≥ L + 1
          · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
            exact ⟨Nat.le_succ_of_le (hsn (t - 2 * (L + 1) - 1)), fun s => Nat.le_succ_of_le (hsn s)⟩
          · by_cases h3 : st.expectOppSkip
            · simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
            · by_cases h4 : st.opp = L - 1
              · simp only [h1, h2, h3, ↓reduceIte]; simp only [h4, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
              · simp only [h1, h2, h3, ↓reduceIte]; simp only [h4, ↓reduceIte]; exact ⟨by simp [List.length_append]; omega, fun s => Nat.le_succ_of_le (hsn s)⟩
  | recInit tEr mon =>
    simp only [hmode]
    by_cases h1 : t ≤ tEr + 2 * L + 2
    · simp only [h1, ↓reduceIte]
      cases o with
      | none => exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
      | some b =>
        cases b with
        | true =>
          by_cases h3 : mon + 1 ≥ L <;> simp only [h3, ↓reduceIte] <;>
            exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
        | false => exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t = tEr + 2 * L + 4
      · simp only [h2, ↓reduceIte]
        cases o with
        | none => exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
        | some b => cases b <;> exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
      · simp only [h2, ↓reduceIte]
        by_cases h3 : t = tEr + 2 * L + 6
        · simp only [h3, ↓reduceIte]
          cases o with
          | none => exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
          | some v =>
            by_cases h4 : st.erasedWasSkip
            · simp only [h4, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
            · simp only [h4, ↓reduceIte]
              by_cases h5 : st.erasedWasStuffed
              · simp only [h5, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
              · simp only [h5, ↓reduceIte]; exact ⟨by simp [List.length_append]; omega, fun s => Nat.le_succ_of_le (hsn s)⟩
        · simp only [h3, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
  | recReply tEr =>
    simp only [hmode]
    by_cases h : t = tEr + 2 * L + 5
    · simp only [h, ↓reduceIte]
      cases o with
      | none => exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
      | some b => cases b <;> exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
    · simp only [h, ↓reduceIte]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩
  | abort => simp only [hmode]; exact ⟨Nat.le_succ_of_le htau, fun s => Nat.le_succ_of_le (hsn s)⟩

private theorem runPartyDataPhase_len (L F : ℕ) (Kfn : ℕ → Bool)
    (party : Bool) (evalOwn : List Bool → Bool) (tau0 : List Bool) (t : ℕ) (obs : Fin t → Option Bool) :
    let st := runPartyDataPhase L F Kfn party evalOwn tau0 t obs
    st.tau.length ≤ tau0.length + t ∧ ∀ s, (st.snaps s).tau.length ≤ tau0.length + t := by
  induction t with
  | zero => simp [runPartyDataPhase, FramePartyState.init]
  | succ t iht =>
    unfold runPartyDataPhase; dsimp only
    obtain ⟨htau_p, hsnap_p⟩ := iht (fun i => obs ⟨i.val, by omega⟩)
    by_cases hturn : decide (t % 2 = 1) = party
    · simp only [hturn, ↓reduceIte]; exact stepTx_len L Kfn evalOwn _ t (tau0.length + t) htau_p hsnap_p
    · simp only [hturn, ↓reduceIte]; exact stepRx_len L F Kfn _ t (tau0.length + t) _ htau_p hsnap_p

set_option maxHeartbeats 800000 in
/-- Whenever `∑_{r < Rtot} frameCredit r ≥ T + 2 * maskStuffCount`, both parties in
`frameCheckpointStrategy L F T N K` output the exact ideal transcript `(treeProtocol T).transcript x y`. -/
private theorem frameCheckpointStrategy_outputs_of_credit {L F T N : ℕ} (hL : 2 ≤ L)
    (K : Fin (T + 2 * F) → Bool) (x : TreeInput T 0) (y : TreeInput T 1)
    (e : Fin N → Bool)
    (hcred : (T : ℝ) + 2 * (maskStuffCount L F T ((treeProtocol T).transcript x y) K : ℝ) ≤
      ∑ r : Fin (N / (2 * F + 24)), frameCredit L F N e r.val) :
    (frameCheckpointStrategy L F T N K).outputs x y e =
      ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) := by
  set strat := frameCheckpointStrategy L F T N K
  set frameLen := 2 * F + 24
  have hfl_eq : frameLen = 2 * F + 24 := rfl
  set Rtot := N / frameLen
  set z := (treeProtocol T).transcript x y
  set zList := paddedTreeList T (2 * F * Rtot) x y
  set Kfn : ℕ → Bool := fun i => if h : i < T + 2 * F then K ⟨i, h⟩ else false
  have hKfn_eq : (fun i => if h : i < T + 2 * F then K ⟨i, h⟩ else false) = Kfn := rfl
  set evalA := evalTreePadded T false x y
  set evalB := evalTreePadded T true x y
  set zPad : Fin (T + 2 * F) → Bool := fun i => if h : i.val < T then z ⟨i.val, h⟩ else false
  let S_below (m : ℕ) : ℕ :=
    (Finset.univ.filter fun i : Fin (T + 2 * F) =>
      i.val ≤ m + 1 ∧ 2 * (L - 1) ≤ i.val ∧
      ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true).card
  have hS_below_mono : ∀ {m1 m2}, m1 ≤ m2 → S_below m1 ≤ S_below m2 := by
    intro m1 m2 hle; apply Finset.card_le_card; intro i hi
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega, hi.2.2⟩
  have hS_below_le : ∀ m, S_below m ≤ maskStuffCount L F T z K := by
    intro m; unfold S_below maskStuffCount
    apply Finset.card_le_card; intro i hi
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2⟩
  have heval_eqA : (fun pref : List Bool =>
      if h : pref.length < T then
        if hpar : pref.length % 2 = 0 then
          x ⟨⟨pref.length, h⟩, hpar⟩ (fun j => pref[j.val]'j.isLt)
        else false
      else false) = evalA := by
    funext pref; simp [evalA, evalTreePadded]
  have heval_eqB : (fun pref : List Bool =>
      if h : pref.length < T then
        if hpar : pref.length % 2 = 1 then
          y ⟨⟨pref.length, h⟩, hpar⟩ (fun j => pref[j.val]'j.isLt)
        else false
      else false) = evalB := by
    funext pref; unfold evalB evalTreePadded
    by_cases h : pref.length < T
    · by_cases hpar : pref.length % 2 = 0
      · have hne : ¬ (pref.length % 2 = 1) := by omega
        simp [h, hpar, hne]
      · have hodd : pref.length % 2 = 1 := by omega
        simp [h, hpar, hodd]
    · simp [h]
  -- Helper: `runPartyDataPhase` increases `tau.length` and `snaps` lengths by at most `t`!
  have hdp_len := runPartyDataPhase_len L F Kfn
  -- Multi-frame induction over `r ≤ Rtot`!
  have hframes : ∀ (r : ℕ) (hr : r ≤ Rtot),
      let hrN : frameLen * r ≤ N := (Nat.mul_le_mul_left frameLen hr).trans (Nat.mul_div_le N frameLen)
      let obs := strat.run x y e (frameLen * r) hrN
      let stA := runPartyFrames L F Kfn false evalA r (heard strat.schedule false hrN obs)
      let stB := runPartyFrames L F Kfn true evalB r (heard strat.schedule true hrN obs)
      (∃ seq, Mod3Invariant zList seq stA stB) ∧
      (stA.tau.length ≤ 2 * F * r ∧ stB.tau.length ≤ 2 * F * r) ∧
      (stA.e = stB.e + 1 → stB.tau.length ≤ stA.tau.length) ∧
      (stB.e = stA.e + 1 → stA.tau.length ≤ stB.tau.length) ∧
      ((r = 0 ∨ (ckpt12Good (frameCkptA F N e (r - 1)) ∧ ckpt12Good (frameCkptB F N e (r - 1)))) → InSync stA stB) ∧
      (T ≤ min stA.tau.length stB.tau.length ∨
        ∑ q : Fin r, frameCredit L F N e q.val ≤
          (min stA.tau.length stB.tau.length : ℝ) + 2 * (S_below (min stA.tau.length stB.tau.length) : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      dsimp only [runPartyFrames]
      refine ⟨⟨fun _ => [], (mod3_init_invariant zList).1⟩, ⟨by simp, by simp⟩,
        fun h => by simp at h, fun h => by simp at h, fun _ => (mod3_init_invariant zList).2, Or.inr (by simp)⟩
    | succ r ih =>
      intro hr
      have hr' : r ≤ Rtot := Nat.le_of_succ_le hr
      have hr0N : frameLen * r ≤ N := (Nat.mul_le_mul_left frameLen hr').trans (Nat.mul_div_le N frameLen)
      have hr1N : frameLen * (r + 1) ≤ N := (Nat.mul_le_mul_left frameLen hr).trans (Nat.mul_div_le N frameLen)
      obtain ⟨⟨seq, hmod3⟩, ⟨hlenA0, hlenB0⟩, hordAB, hordBA, hsyncPrev, hprog⟩ := ih hr'
      let obs0 := strat.run x y e (frameLen * r) hr0N
      let obs1 := strat.run x y e (frameLen * (r + 1)) hr1N
      set stA0 := runPartyFrames L F Kfn false evalA r (heard strat.schedule false hr0N obs0)
      set stB0 := runPartyFrames L F Kfn true evalB r (heard strat.schedule true hr0N obs0)
      let base := frameLen * r
      have hbase_eq : base + 2 * F + 24 = frameLen * (r + 1) := by dsimp [base, frameLen]; ring
      have hbase_leN : base + 2 * F + 24 ≤ N := by omega
      have hbase_even : base % 2 = 0 := by
        dsimp [base, frameLen]; rw [show (2 * F + 24) * r = 2 * ((F + 12) * r) by ring]; omega
      -- Prefix of `obs1` matches `obs0`!
      have hprevObs : ∀ party : Bool,
          (fun i : Fin (frameLen * r) => heard strat.schedule party hr1N obs1 ⟨i.val, by omega⟩) =
          heard strat.schedule party hr0N obs0 := by
        intro party; funext i; simp only [heard]
        have hcast : Fin.castLE hr1N ⟨i.val, by omega⟩ = Fin.castLE hr0N i := Fin.ext rfl
        rw [hcast]
        have hrun : obs1 ⟨i.val, by omega⟩ = obs0 i :=
          strat.run_castLE x y e (show frameLen * r ≤ frameLen * (r + 1) by omega) hr1N i
        exact congrArg (fun o => if strat.schedule (Fin.castLE hr0N i) = party then none else o) hrun
      have hrf_eq : ∀ (party : Bool) (evalOwn : List Bool → Bool) (q : ℕ) (hq : q = r)
          (f : Fin ((2 * F + 24) * q) → Option Bool),
          (∀ i : Fin ((2 * F + 24) * r), f ⟨i.val, by rw [hq]; exact i.isLt⟩ = heard strat.schedule party hr0N obs0 i) →
          runPartyFrames L F Kfn party evalOwn q f = runPartyFrames L F Kfn party evalOwn r (heard strat.schedule party hr0N obs0) := by
        rintro party evalOwn _ rfl f hf; congr 1; funext i; exact hf i
      -- Data Phase coupling: when `InSync stA0 stB0`, `runPartyDataPhase` equals `frameRunFrom`!
      set dataObsA : Fin (2 * F) → Option Bool := fun j => heard strat.schedule false hr1N obs1 ⟨base + j.val, by have := j.isLt; omega⟩
      set dataObsB : Fin (2 * F) → Option Bool := fun j => heard strat.schedule true hr1N obs1 ⟨base + j.val, by have := j.isLt; omega⟩
      have hdata_couple : InSync stA0 stB0 →
          (runPartyDataPhase L F Kfn false evalA stA0.tau (2 * F) dataObsA,
           runPartyDataPhase L F Kfn true evalB stB0.tau (2 * F) dataObsB) =
          frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
            (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (2 * F) := by
        intro hsync0
        have htau_eq : stA0.tau = stB0.tau := by
          rw [hmod3.2.2.1, hmod3.2.2.2.1, hsync0.1]
        rw [← htau_eq]
        -- Couple step-by-step for `t ≤ 2*F` using `runPartyDataPhase_eq_frameRunFrom`!
        have hstep_obs : ∀ t (ht : t ≤ 2 * F),
            (runPartyDataPhase L F Kfn false evalA stA0.tau t (fun j => dataObsA ⟨j.val, lt_of_lt_of_le j.isLt ht⟩),
             runPartyDataPhase L F Kfn true evalB stA0.tau t (fun j => dataObsB ⟨j.val, lt_of_lt_of_le j.isLt ht⟩)) =
            frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
              (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 t := by
          intro t; induction t with
          | zero => intro _; simp [runPartyDataPhase, frameRunFrom]
          | succ t iht =>
            intro ht
            have hprev := iht (Nat.le_of_succ_le ht)
            have hrun_succ : frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
                (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (t + 1) =
                frameJointStep L F Kfn evalA evalB
                  (frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
                    (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 t)
                  t (frameDataErasures F N e r t) := by
              rw [frameRunFrom_add]; simp [frameRunFrom]
            rw [hrun_succ]
            unfold runPartyDataPhase; dsimp only
            have hprev1 := congrArg Prod.fst hprev
            have hprev2 := congrArg Prod.snd hprev
            dsimp only at hprev1 hprev2
            rw [hprev1, hprev2]
            set idx : Fin N := ⟨base + t, by omega⟩
            have hdiv : idx.val / (2 * F + 24) = r := by
              dsimp only [idx, base, frameLen]
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
            have hmod : idx.val % (2 * F + 24) = t := by
              dsimp only [idx, base, frameLen]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hobs_last : obs1 ⟨base + t, by omega⟩ =
                if e idx then none else some (strat.send x y idx (strat.run x y e idx.val idx.isLt.le)) := by
              have h1 := strat.run_castLE x y e (show base + t + 1 ≤ frameLen * (r + 1) by omega) hr1N (Fin.last (base + t))
              have h2 := strat.run_last x y e idx
              exact h1.trans h2
            have her_eq : frameDataErasures F N e r t = e idx := by
              have hltN : (2 * F + 24) * r + t < N := by dsimp [base, frameLen] at hbase_leN; omega
              simp [frameDataErasures, idx, base, frameLen, hltN]
            have hpar_idx : idx.val % 2 = t % 2 := by dsimp [idx]; omega
            have hprev_hist : ∀ party : Bool,
                (fun i : Fin (frameLen * r) =>
                  heard strat.schedule party idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩) =
                heard strat.schedule party hr0N obs0 := by
              intro party; funext i; simp only [heard]
              have hcast : Fin.castLE idx.isLt.le ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩ = Fin.castLE hr0N i := Fin.ext rfl
              rw [hcast]
              have hrun : strat.run x y e idx.val idx.isLt.le ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩ = obs0 i :=
                strat.run_castLE x y e (show frameLen * r ≤ idx.val by dsimp [idx, base]; omega) idx.isLt.le i
              exact congrArg (fun o => if strat.schedule (Fin.castLE hr0N i) = party then none else o) hrun
            have hdata_prev : ∀ party : Bool,
                (fun j : Fin t =>
                  heard strat.schedule party idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨base + j.val, by dsimp [idx, base]; omega⟩) =
                (fun j : Fin t => heard strat.schedule party hr1N obs1 ⟨base + j.val, by have := j.isLt; omega⟩) := by
              intro party; funext j; simp only [heard]
              have hcast : Fin.castLE idx.isLt.le ⟨base + j.val, by dsimp [idx, base]; omega⟩ =
                  Fin.castLE hr1N ⟨base + j.val, by have := j.isLt; omega⟩ := Fin.ext rfl
              rw [hcast]
              have h1 : obs1 ⟨base + j.val, by have := j.isLt; omega⟩ =
                  strat.run x y e idx.val idx.isLt.le ⟨base + j.val, by dsimp [idx, base]; omega⟩ :=
                strat.run_castLE x y e (show idx.val ≤ frameLen * (r + 1) by dsimp [idx]; omega) hr1N ⟨base + j.val, by dsimp [idx, base]; omega⟩
              exact congrArg (fun o => if strat.schedule (Fin.castLE hr1N ⟨base + j.val, by have := j.isLt; omega⟩) = party then none else o) h1.symm
            have hdp_eq : ∀ (party : Bool) (evalOwn : List Bool → Bool) (tau0 : List Bool) (q : ℕ) (hq : q = t)
                (f : Fin q → Option Bool) (g : Fin t → Option Bool),
                (∀ j : Fin t, f ⟨j.val, by rw [hq]; exact j.isLt⟩ = g j) →
                runPartyDataPhase L F Kfn party evalOwn tau0 q f = runPartyDataPhase L F Kfn party evalOwn tau0 t g := by
              rintro party evalOwn tau0 _ rfl f g hfg; congr 1; funext j; exact hfg j
            unfold frameJointStep
            by_cases hte : t % 2 = 0
            · have hdec : decide (t % 2 = 1) = false := by simp; omega
              have hsch : strat.schedule idx = false := by simp [strat, frameCheckpointStrategy, hpar_idx, hte]
              have hobsB : dataObsB ⟨t, ht⟩ = if e idx then none else
                  some ((frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
                    (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 t).1.txBit L Kfn evalA t) := by
                have hcast_idx : Fin.castLE hr1N ⟨base + t, by omega⟩ = idx := Fin.ext rfl
                simp only [dataObsB, heard, hcast_idx, hsch, Bool.false_eq_true, ↓reduceIte, hobs_last]
                by_cases he : e idx = true
                · simp [he]
                · have hef : e idx = false := Bool.eq_false_iff.mpr he
                  simp only [hef, Bool.false_eq_true, ↓reduceIte]; congr 1
                  unfold OrderedStrategy.send; rw [hsch]; simp only [Bool.false_eq_true, ↓reduceIte]
                  change (frameCheckpointStrategy L F T N K).alice idx x (heard strat.schedule false idx.isLt.le (strat.run x y e idx.val idx.isLt.le)) = _
                  dsimp only [frameCheckpointStrategy]
                  have hrfA := hrf_eq false evalA (idx.val / (2 * F + 24)) hdiv
                    (fun i => heard strat.schedule false idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_div_le idx.val (2 * F + 24))⟩)
                    (fun i => congrFun (hprev_hist false) i)
                  simp only [hKfn_eq, heval_eqA, hrfA, hmod, show t < 2 * F by omega, ↓reduceDIte]
                  change (if stA0.mode = .ready then _ else false) = _
                  rw [hsync0.2.1]; simp only [↓reduceIte]
                  have hdpA := hdp_eq false evalA stA0.tau (idx.val % (2 * F + 24)) hmod
                    (fun j => heard strat.schedule false idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨(2 * F + 24) * (idx.val / (2 * F + 24)) + j.val, by have := j.isLt; have := Nat.div_add_mod idx.val (2 * F + 24); omega⟩)
                    (fun j => dataObsA ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le ht)⟩)
                    (fun j => by
                      have hfin : (⟨(2 * F + 24) * (idx.val / (2 * F + 24)) + j.val, by have := j.isLt; have := Nat.div_add_mod idx.val (2 * F + 24); omega⟩ : Fin idx.val) =
                          ⟨base + j.val, by dsimp [idx, base]; omega⟩ := Fin.ext (by dsimp [base, frameLen]; rw [hdiv])
                      rw [hfin]; exact congrFun (hdata_prev false) j)
                  rw [hdpA]
                  exact congrArg (fun st => st.txBit L Kfn evalA t) hprev1
              rw [hdec]; simp only [hte, ↓reduceIte, Bool.false_eq_true, her_eq, hobsB]
            · have hdec : decide (t % 2 = 1) = true := by simp; omega
              have hsch : strat.schedule idx = true := by simp [strat, frameCheckpointStrategy, hpar_idx]; omega
              have hobsA : dataObsA ⟨t, ht⟩ = if e idx then none else
                  some ((frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
                    (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 t).2.txBit L Kfn evalB t) := by
                have hcast_idx : Fin.castLE hr1N ⟨base + t, by omega⟩ = idx := Fin.ext rfl
                simp only [dataObsA, heard, hcast_idx, hsch, Bool.true_eq_false, ↓reduceIte, hobs_last]
                by_cases he : e idx = true
                · simp [he]
                · have hef : e idx = false := Bool.eq_false_iff.mpr he
                  simp only [hef, Bool.false_eq_true, ↓reduceIte]; congr 1
                  unfold OrderedStrategy.send; rw [hsch]; simp only [↓reduceIte]
                  change (frameCheckpointStrategy L F T N K).bob idx y (heard strat.schedule true idx.isLt.le (strat.run x y e idx.val idx.isLt.le)) = _
                  dsimp only [frameCheckpointStrategy]
                  have hrfB := hrf_eq true evalB (idx.val / (2 * F + 24)) hdiv
                    (fun i => heard strat.schedule true idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_div_le idx.val (2 * F + 24))⟩)
                    (fun i => congrFun (hprev_hist true) i)
                  simp only [hKfn_eq, heval_eqB, hrfB, hmod, show t < 2 * F by omega, ↓reduceDIte]
                  change (if stB0.mode = .ready then _ else false) = _
                  rw [hsync0.2.2]; simp only [↓reduceIte]
                  have hdpB := hdp_eq true evalB stB0.tau (idx.val % (2 * F + 24)) hmod
                    (fun j => heard strat.schedule true idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨(2 * F + 24) * (idx.val / (2 * F + 24)) + j.val, by have := j.isLt; have := Nat.div_add_mod idx.val (2 * F + 24); omega⟩)
                    (fun j => dataObsB ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le ht)⟩)
                    (fun j => by
                      have hfin : (⟨(2 * F + 24) * (idx.val / (2 * F + 24)) + j.val, by have := j.isLt; have := Nat.div_add_mod idx.val (2 * F + 24); omega⟩ : Fin idx.val) =
                          ⟨base + j.val, by dsimp [idx, base]; omega⟩ := Fin.ext (by dsimp [base, frameLen]; rw [hdiv])
                      rw [hfin]; exact congrFun (hdata_prev true) j)
                  rw [hdpB, ← htau_eq]
                  exact congrArg (fun st => st.txBit L Kfn evalB t) hprev2
              simp only [hte, hdec, ↓reduceIte, Bool.true_eq_false, her_eq, hobsA]
        exact hstep_obs (2 * F) le_rfl
      -- Checkpoint coupling: decoded checkpoints at Alice and Bob match `decodeCkpt12` on `frameCkptB` and `frameCkptA`!
      set outA := if stA0.mode = .ready then frameOutput (runPartyDataPhase L F Kfn false evalA stA0.tau (2 * F) dataObsA) else (false, stA0.tau)
      set outB := if stB0.mode = .ready then frameOutput (runPartyDataPhase L F Kfn true evalB stB0.tau (2 * F) dataObsB) else (false, stB0.tau)
      set ckptObsA : Fin 12 → Option Bool := fun s => heard strat.schedule false hr1N obs1 ⟨base + 2 * F + (2 * s.val + 1), by have := s.isLt; omega⟩
      set ckptObsB : Fin 12 → Option Bool := fun s => heard strat.schedule true hr1N obs1 ⟨base + 2 * F + 2 * s.val, by have := s.isLt; omega⟩
      have hckptA_eq : ckptObsA = fun s => if frameCkptB F N e r s then none else some (encodeCkpt12 (stB0.msg outB.1) s) := by
        funext s
        set idx : Fin N := ⟨base + 2 * F + (2 * s.val + 1), by have := s.isLt; omega⟩
        have hdiv : idx.val / (2 * F + 24) = r := by
          dsimp only [idx, base, frameLen]; rw [add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by have := s.isLt; omega), add_zero]
        have hmod : idx.val % (2 * F + 24) = 2 * F + (2 * s.val + 1) := by
          dsimp only [idx, base, frameLen]; rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := s.isLt; omega)]
        have hsch : strat.schedule idx = true := by
          have hpar : idx.val % 2 = 1 := by dsimp [idx]; omega
          simp [strat, frameCheckpointStrategy, hpar]
        have hobs_last : obs1 ⟨base + 2 * F + (2 * s.val + 1), by have := s.isLt; omega⟩ =
            if e idx then none else some (strat.send x y idx (strat.run x y e idx.val idx.isLt.le)) :=
          (strat.run_castLE x y e (show base + 2 * F + (2 * s.val + 1) + 1 ≤ frameLen * (r + 1) by have := s.isLt; omega) hr1N (Fin.last _)).trans
            (strat.run_last x y e idx)
        have her_eq : frameCkptB F N e r s = e idx := by
          have hltN : (2 * F + 24) * r + 2 * F + 2 * s.val + 1 < N := by
            have := s.isLt; dsimp [base, frameLen] at hbase_leN; omega
          have hval : (2 * F + 24) * r + 2 * F + 2 * s.val + 1 = idx.val := by
            dsimp [idx, base, frameLen]; omega
          have hfin : (⟨(2 * F + 24) * r + 2 * F + 2 * s.val + 1, hltN⟩ : Fin N) = idx := Fin.ext hval
          simp [frameCkptB, hltN, hfin]
        have hcast_idx : Fin.castLE hr1N ⟨base + 2 * F + (2 * s.val + 1), by have := s.isLt; omega⟩ = idx := Fin.ext rfl
        simp only [ckptObsA, heard, hcast_idx, hsch, Bool.true_eq_false, ↓reduceIte, hobs_last, her_eq]
        by_cases he : e idx = true
        · simp [he]
        · have hef : e idx = false := Bool.eq_false_iff.mpr he
          simp only [hef, Bool.false_eq_true, ↓reduceIte]; congr 1
          unfold OrderedStrategy.send; rw [hsch]; simp only [↓reduceIte]
          change (frameCheckpointStrategy L F T N K).bob idx y (heard strat.schedule true idx.isLt.le (strat.run x y e idx.val idx.isLt.le)) = _
          dsimp only [frameCheckpointStrategy]
          have hprev_hist : (fun i : Fin (frameLen * r) =>
              heard strat.schedule true idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩) =
              heard strat.schedule true hr0N obs0 := by
            funext i; simp only [heard]
            have hcast : Fin.castLE idx.isLt.le ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩ = Fin.castLE hr0N i := Fin.ext rfl
            rw [hcast]
            have hrun : strat.run x y e idx.val idx.isLt.le ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩ = obs0 i :=
              strat.run_castLE x y e (show frameLen * r ≤ idx.val by dsimp [idx, base]; omega) idx.isLt.le i
            exact congrArg (fun o => if strat.schedule (Fin.castLE hr0N i) = true then none else o) hrun
          have hdata_eq : (fun j : Fin (2 * F) =>
              heard strat.schedule true idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨base + j.val, by dsimp [idx, base]; omega⟩) = dataObsB := by
            funext j; simp only [dataObsB, heard]
            have hcast : Fin.castLE idx.isLt.le ⟨base + j.val, by dsimp [idx, base]; omega⟩ = Fin.castLE hr1N ⟨base + j.val, by have := j.isLt; omega⟩ := Fin.ext rfl
            rw [hcast]
            have h1 : obs1 ⟨base + j.val, by have := j.isLt; omega⟩ =
                strat.run x y e idx.val idx.isLt.le ⟨base + j.val, by dsimp [idx, base]; omega⟩ :=
              strat.run_castLE x y e (show idx.val ≤ frameLen * (r + 1) by dsimp [idx]; have := s.isLt; omega) hr1N ⟨base + j.val, by dsimp [idx, base]; omega⟩
            exact congrArg (fun o => if strat.schedule (Fin.castLE hr1N ⟨base + j.val, by have := j.isLt; omega⟩) = true then none else o) h1.symm
          have hnot_lt : ¬ (2 * F + (2 * s.val + 1) < 2 * F) := by omega
          have hs_eq : (⟨(2 * F + (2 * s.val + 1) - 2 * F) / 2, by have := s.isLt; omega⟩ : Fin 12) = s := by
            apply Fin.ext; dsimp only; omega
          have hrfB := hrf_eq true evalB (idx.val / (2 * F + 24)) hdiv
            (fun i => heard strat.schedule true idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_div_le idx.val (2 * F + 24))⟩)
            (fun i => congrFun hprev_hist i)
          simp only [hKfn_eq, hdiv, hmod, heval_eqB, hrfB, hnot_lt, ↓reduceDIte, hs_eq]
          rw [hdata_eq]
          change encodeCkpt12 (stB0.msg (if stB0.mode = .ready then (frameOutput (runPartyDataPhase L F Kfn true evalB stB0.tau (2 * F) dataObsB)).1 else false)) s =
            encodeCkpt12 (stB0.msg outB.1) s
          dsimp only [outB]; by_cases hm : stB0.mode = .ready <;> simp [hm]
      have hckptB_eq : ckptObsB = fun s => if frameCkptA F N e r s then none else some (encodeCkpt12 (stA0.msg outA.1) s) := by
        funext s
        set idx : Fin N := ⟨base + 2 * F + 2 * s.val, by have := s.isLt; omega⟩
        have hdiv : idx.val / (2 * F + 24) = r := by
          dsimp only [idx, base, frameLen]; rw [add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by have := s.isLt; omega), add_zero]
        have hmod : idx.val % (2 * F + 24) = 2 * F + 2 * s.val := by
          dsimp only [idx, base, frameLen]; rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := s.isLt; omega)]
        have hsch : strat.schedule idx = false := by
          have hpar : idx.val % 2 = 0 := by dsimp [idx]; omega
          simp [strat, frameCheckpointStrategy, hpar]
        have hobs_last : obs1 ⟨base + 2 * F + 2 * s.val, by have := s.isLt; omega⟩ =
            if e idx then none else some (strat.send x y idx (strat.run x y e idx.val idx.isLt.le)) :=
          (strat.run_castLE x y e (show base + 2 * F + 2 * s.val + 1 ≤ frameLen * (r + 1) by have := s.isLt; omega) hr1N (Fin.last _)).trans
            (strat.run_last x y e idx)
        have her_eq : frameCkptA F N e r s = e idx := by
          have hltN : (2 * F + 24) * r + 2 * F + 2 * s.val < N := by
            have := s.isLt; dsimp [base, frameLen] at hbase_leN; omega
          have hval : (2 * F + 24) * r + 2 * F + 2 * s.val = idx.val := by
            dsimp [idx, base, frameLen]
          have hfin : (⟨(2 * F + 24) * r + 2 * F + 2 * s.val, hltN⟩ : Fin N) = idx := Fin.ext hval
          simp [frameCkptA, hltN, hfin]
        have hcast_idx : Fin.castLE hr1N ⟨base + 2 * F + 2 * s.val, by have := s.isLt; omega⟩ = idx := Fin.ext rfl
        simp only [ckptObsB, heard, hcast_idx, hsch, Bool.false_eq_true, ↓reduceIte, hobs_last, her_eq]
        by_cases he : e idx = true
        · simp [he]
        · have hef : e idx = false := Bool.eq_false_iff.mpr he
          simp only [hef, Bool.false_eq_true, ↓reduceIte]; congr 1
          unfold OrderedStrategy.send; rw [hsch]; simp only [Bool.false_eq_true, ↓reduceIte]
          change (frameCheckpointStrategy L F T N K).alice idx x (heard strat.schedule false idx.isLt.le (strat.run x y e idx.val idx.isLt.le)) = _
          dsimp only [frameCheckpointStrategy]
          have hprev_hist : (fun i : Fin (frameLen * r) =>
              heard strat.schedule false idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩) =
              heard strat.schedule false hr0N obs0 := by
            funext i; simp only [heard]
            have hcast : Fin.castLE idx.isLt.le ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩ = Fin.castLE hr0N i := Fin.ext rfl
            rw [hcast]
            have hrun : strat.run x y e idx.val idx.isLt.le ⟨i.val, lt_of_lt_of_le i.isLt (by dsimp [idx, base]; omega)⟩ = obs0 i :=
              strat.run_castLE x y e (show frameLen * r ≤ idx.val by dsimp [idx, base]; omega) idx.isLt.le i
            exact congrArg (fun o => if strat.schedule (Fin.castLE hr0N i) = false then none else o) hrun
          have hdata_eq : (fun j : Fin (2 * F) =>
              heard strat.schedule false idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨base + j.val, by dsimp [idx, base]; omega⟩) = dataObsA := by
            funext j; simp only [dataObsA, heard]
            have hcast : Fin.castLE idx.isLt.le ⟨base + j.val, by dsimp [idx, base]; omega⟩ = Fin.castLE hr1N ⟨base + j.val, by have := j.isLt; omega⟩ := Fin.ext rfl
            rw [hcast]
            have h1 : obs1 ⟨base + j.val, by have := j.isLt; omega⟩ =
                strat.run x y e idx.val idx.isLt.le ⟨base + j.val, by dsimp [idx, base]; omega⟩ :=
              strat.run_castLE x y e (show idx.val ≤ frameLen * (r + 1) by dsimp [idx]; have := s.isLt; omega) hr1N ⟨base + j.val, by dsimp [idx, base]; omega⟩
            exact congrArg (fun o => if strat.schedule (Fin.castLE hr1N ⟨base + j.val, by have := j.isLt; omega⟩) = false then none else o) h1.symm
          have hnot_lt : ¬ (2 * F + 2 * s.val < 2 * F) := by omega
          have hs_eq : (⟨(2 * F + 2 * s.val - 2 * F) / 2, by have := s.isLt; omega⟩ : Fin 12) = s := by
            apply Fin.ext; dsimp only; omega
          have hrfA := hrf_eq false evalA (idx.val / (2 * F + 24)) hdiv
            (fun i => heard strat.schedule false idx.isLt.le (strat.run x y e idx.val idx.isLt.le) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_div_le idx.val (2 * F + 24))⟩)
            (fun i => congrFun hprev_hist i)
          simp only [hKfn_eq, hdiv, hmod, heval_eqA, hrfA, hnot_lt, ↓reduceDIte, hs_eq]
          rw [hdata_eq]
          change encodeCkpt12 (stA0.msg (if stA0.mode = .ready then (frameOutput (runPartyDataPhase L F Kfn false evalA stA0.tau (2 * F) dataObsA)).1 else false)) s =
            encodeCkpt12 (stA0.msg outA.1) s
          dsimp only [outA]; by_cases hm : stA0.mode = .ready <;> simp [hm]
      -- Apply Lemma 10 (`zero_error_frame_invariant`) when `InSync stA0 stB0`!
      have hzeroErr : InSync stA0 stB0 → outA.1 = true → outB.1 = true →
          outA.2 = outB.2 ∧ Even outA.2.length ∧ outA.2 <+: zList ∧ stA0.tau <+: outA.2 := by
        intro hsync0 hokA hokB
        have htau_eq : stA0.tau = stB0.tau := by rw [hmod3.2.2.1, hmod3.2.2.2.1, hsync0.1]
        have hev : Even stA0.tau.length := by rw [hmod3.2.2.1]; exact (hmod3.1 stA0.e).1
        have hpr : stA0.tau <+: zList := by rw [hmod3.2.2.1]; exact (hmod3.1 stA0.e).2
        have hdp := hdata_couple hsync0
        have hdp1 := congrArg Prod.fst hdp
        have hdp2 := congrArg Prod.snd hdp
        dsimp only at hdp1 hdp2
        have houtA_eq : outA = frameOutput (frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
            (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (2 * F)).1 := by
          simp only [outA, hsync0.2.1, ↓reduceIte, hdp1]
        have houtB_eq : outB = frameOutput (frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
            (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (2 * F)).2 := by
          simp only [outB, hsync0.2.2, ↓reduceIte, hdp2]
        have hlen_fit : stA0.tau.length + 2 * F ≤ zList.length := by
          have hzlen : zList.length = T + 2 * F * Rtot := by simp [zList, paddedTreeList]
          have hmul : 2 * F * r + 2 * F ≤ 2 * F * Rtot := by
            have := Nat.mul_le_mul_left (2 * F) hr; nlinarith
          omega
        have hinv10 := zero_error_frame_invariant hL Kfn (evalTreePadded_matches T (2 * F * Rtot) x y)
          hev hpr hlen_fit (frameDataErasures F N e r)
        have hokA' : (frameOutput (frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
            (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (2 * F)).1).1 = true := by
          rwa [← houtA_eq]
        have hokB' : (frameOutput (frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
            (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (2 * F)).2).1 = true := by
          rwa [← houtB_eq]
        rw [houtA_eq, houtB_eq]
        exact hinv10.1 ⟨hokA', hokB'⟩
      -- Apply Lemma 11 (`mod3_sync_step`)!
      have hstA1_eq : runPartyFrames L F Kfn false evalA (r + 1) (heard strat.schedule false hr1N obs1) =
          stA0.step outA.1 outA.2 (decodeCkpt12 ckptObsA) := by
        unfold runPartyFrames; dsimp only; rw [hprevObs false]; congr 1
      have hstB1_eq : runPartyFrames L F Kfn true evalB (r + 1) (heard strat.schedule true hr1N obs1) =
          stB0.step outB.1 outB.2 (decodeCkpt12 ckptObsB) := by
        unfold runPartyFrames; dsimp only; rw [hprevObs true]; congr 1
      set erasedToA : Bool := !decide (ckpt12Good (frameCkptB F N e r))
      set erasedToB : Bool := !decide (ckpt12Good (frameCkptA F N e r))
      have hdecA : decodeCkpt12 ckptObsA = if erasedToA then none else some (stB0.msg outB.1) := by
        rw [hckptA_eq]
        by_cases hg : ckpt12Good (frameCkptB F N e r)
        · simp only [erasedToA, hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact decodeCkpt12_of_good (stB0.msg outB.1) _ hg
        · simp only [erasedToA, hg, decide_false, Bool.not_false, ↓reduceIte]
          exact decodeCkpt12_of_not_good (stB0.msg outB.1) _ hg
      have hdecB : decodeCkpt12 ckptObsB = if erasedToB then none else some (stA0.msg outA.1) := by
        rw [hckptB_eq]
        by_cases hg : ckpt12Good (frameCkptA F N e r)
        · simp only [erasedToB, hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact decodeCkpt12_of_good (stA0.msg outA.1) _ hg
        · simp only [erasedToB, hg, decide_false, Bool.not_false, ↓reduceIte]
          exact decodeCkpt12_of_not_good (stA0.msg outA.1) _ hg
      have hmod_step := mod3_sync_step zList seq stA0 stB0 hmod3 outA.1 outB.1 outA.2 outB.2
        (fun hm => by simp [outA, hm]) (fun hm => by simp [outB, hm])
        (fun hsync h1 h2 => let h := hzeroErr hsync h1 h2; ⟨h.1, h.2.1, h.2.2.1⟩)
        erasedToA erasedToB
      set stA1 := stA0.step outA.1 outA.2 (decodeCkpt12 ckptObsA)
      set stB1 := stB0.step outB.1 outB.2 (decodeCkpt12 ckptObsB)
      have h2Fr : 2 * F * (r + 1) = 2 * F * r + 2 * F := by ring
      -- Length upper bounds (`outA.2.length ≤ stA0.tau.length + 2*F`, `outB.2.length ≤ stB0.tau.length + 2*F`)
      have houtA_len : outA.2.length ≤ stA0.tau.length + 2 * F := by
        have hlen := (hdp_len false evalA stA0.tau (2 * F) dataObsA).1
        dsimp only [outA]; by_cases hm : stA0.mode = .ready
        · simp only [hm, ↓reduceIte, frameOutput]
          by_cases hpar : (runPartyDataPhase L F Kfn false evalA stA0.tau (2 * F) dataObsA).tau.length % 2 = 1
          · simp only [hpar, ↓reduceIte]; rw [List.length_dropLast]; omega
          · simp only [hpar, ↓reduceIte]; exact hlen
        · simp only [hm, ↓reduceIte]; exact Nat.le_add_right _ _
      have houtB_len : outB.2.length ≤ stB0.tau.length + 2 * F := by
        have hlen := (hdp_len true evalB stB0.tau (2 * F) dataObsB).1
        dsimp only [outB]; by_cases hm : stB0.mode = .ready
        · simp only [hm, ↓reduceIte, frameOutput]
          by_cases hpar : (runPartyDataPhase L F Kfn true evalB stB0.tau (2 * F) dataObsB).tau.length % 2 = 1
          · simp only [hpar, ↓reduceIte]; rw [List.length_dropLast]; omega
          · simp only [hpar, ↓reduceIte]; exact hlen
        · simp only [hm, ↓reduceIte]; exact Nat.le_add_right _ _
      -- Monotonicity of `tau.length`, upper bounds `≤ 2*F*(r+1)`, and ordering when `|eA - eB| = 1`!
      have hmono : stA0.tau.length ≤ stA1.tau.length ∧ stB0.tau.length ≤ stB1.tau.length ∧
          stA1.tau.length ≤ 2 * F * (r + 1) ∧ stB1.tau.length ≤ 2 * F * (r + 1) ∧
          (stA1.e = stB1.e + 1 → stB1.tau.length ≤ stA1.tau.length) ∧
          (stB1.e = stA1.e + 1 → stA1.tau.length ≤ stB1.tau.length) := by
        dsimp only [stA1, stB1]; rw [hdecA, hdecB]
        rcases hmod3.2.1 with heq | hAgt | hBgt
        · -- `stA0.e = stB0.e`
          have htau_eq : stA0.tau = stB0.tau := by rw [hmod3.2.2.1, hmod3.2.2.2.1, heq]
          have htau_len_eq : stA0.tau.length = stB0.tau.length := congrArg List.length htau_eq
          cases hmA : stA0.mode <;> cases hmB : stB0.mode
          · cases hokA : outA.1 <;> cases hokB : outB.1
            · simp [PartyCommitState.step, hmA, hmB, hokA, hokB, heq]; omega
            · cases erasedToB <;> simp [PartyCommitState.step, hmA, hmB, hokA, hokB, heq, PartyCommitState.msg] <;> omega
            · cases erasedToA <;> simp [PartyCommitState.step, hmA, hmB, hokA, hokB, heq, PartyCommitState.msg] <;> omega
            · obtain ⟨hcand, _, _, hprefA⟩ := hzeroErr ⟨heq, hmA, hmB⟩ hokA hokB
              have hleA : stA0.tau.length ≤ outA.2.length := hprefA.length_le
              have hcand_len : outA.2.length = outB.2.length := congrArg List.length hcand
              cases erasedToA <;> cases erasedToB <;>
                simp [PartyCommitState.step, hmA, hmB, hokA, hokB, heq, PartyCommitState.msg, hcand, htau_eq] <;> omega
          · have hokB : outB.1 = false := by simp [outB, hmB]
            have hne : stB0.e % 3 ≠ (stB0.e + 1) % 3 := by omega
            cases hokA : outA.1 <;> cases erasedToA <;> cases erasedToB <;>
              simp [PartyCommitState.step, hmA, hmB, hokA, hokB, heq, PartyCommitState.msg, hne] <;> omega
          · have hokA : outA.1 = false := by simp [outA, hmA]
            have hne : stB0.e % 3 ≠ (stB0.e + 1) % 3 := by omega
            cases hokB : outB.1 <;> cases erasedToA <;> cases erasedToB <;>
              simp [PartyCommitState.step, hmA, hmB, hokA, hokB, heq, PartyCommitState.msg, hne] <;> omega
          · have hokA : outA.1 = false := by simp [outA, hmA]
            have hokB : outB.1 = false := by simp [outB, hmB]
            have hne : stB0.e % 3 ≠ (stB0.e + 1) % 3 := by omega
            cases erasedToA <;> cases erasedToB <;>
              simp [PartyCommitState.step, hmA, hmB, hokA, hokB, heq, PartyCommitState.msg, hne] <;> omega
        · -- `stA0.e = stB0.e + 1`
          obtain ⟨hmB, hhatB⟩ := hmod3.2.2.2.2.1 hAgt
          have hhatB_len : stB0.hatTau.length = stA0.tau.length := congrArg List.length hhatB
          have hokB : outB.1 = false := by simp [outB, hmB]
          have hord := hordAB hAgt
          have hne1 : stB0.e % 3 ≠ (stB0.e + 1) % 3 := by omega
          have hne2 : stB0.e % 3 ≠ (stB0.e + 1 + 1) % 3 := by omega
          cases hmA : stA0.mode <;> cases hokA : outA.1 <;> cases erasedToA <;> cases erasedToB <;>
            simp [PartyCommitState.step, hmA, hmB, hokA, hokB, hAgt, hhatB, PartyCommitState.msg, hne1, hne2] <;> omega
        · -- `stB0.e = stA0.e + 1`
          obtain ⟨hmA, hhatA⟩ := hmod3.2.2.2.2.2 hBgt
          have hhatA_len : stA0.hatTau.length = stB0.tau.length := congrArg List.length hhatA
          have hokA : outA.1 = false := by simp [outA, hmA]
          have hord := hordBA hBgt
          have hne1 : stA0.e % 3 ≠ (stA0.e + 1) % 3 := by omega
          have hne2 : stA0.e % 3 ≠ (stA0.e + 1 + 1) % 3 := by omega
          cases hmB : stB0.mode <;> cases hokB : outB.1 <;> cases erasedToA <;> cases erasedToB <;>
            simp [PartyCommitState.step, hmA, hmB, hokA, hokB, hBgt, hhatA, PartyCommitState.msg, hne1, hne2] <;> omega
      dsimp only
      rw [hstA1_eq, hstB1_eq]
      refine ⟨by dsimp only [stA1, stB1]; rw [hdecA, hdecB]; exact hmod_step.1, ⟨hmono.2.2.1, hmono.2.2.2.1⟩, hmono.2.2.2.2.1, hmono.2.2.2.2.2, ?_, ?_⟩
      · intro hprev_ck
        rcases hprev_ck with h0 | ⟨hckA, hckB⟩
        · omega
        · have herA : erasedToA = false := by simp [erasedToA, Nat.add_sub_cancel]; exact hckB
          have herB : erasedToB = false := by simp [erasedToB, Nat.add_sub_cancel]; exact hckA
          dsimp only [stA1, stB1]; rw [hdecA, hdecB]
          exact hmod_step.2 herA herB
      · -- Progress bound!
        rw [Fin.sum_univ_castSucc]
        change (T ≤ min stA1.tau.length stB1.tau.length) ∨
          (∑ q : Fin r, frameCredit L F N e q.val) + frameCredit L F N e r ≤
            (min stA1.tau.length stB1.tau.length : ℝ) + 2 * (S_below (min stA1.tau.length stB1.tau.length) : ℝ)
        have hmin_le : min stA0.tau.length stB0.tau.length ≤ min stA1.tau.length stB1.tau.length :=
          le_min (le_trans (min_le_left _ _) hmono.1) (le_trans (min_le_right _ _) hmono.2.1)
        rcases hprog with hTdone | hsum_le
        · exact Or.inl (le_trans hTdone hmin_le)
        · by_cases hsg : isStrongGoodFrame L F N e r
          · have hsync0 : InSync stA0 stB0 := hsyncPrev hsg.1
            have htau_eq : stA0.tau = stB0.tau := by rw [hmod3.2.2.1, hmod3.2.2.2.1, hsync0.1]
            have hmin0 : min stA0.tau.length stB0.tau.length = stA0.tau.length := by rw [htau_eq, min_self]
            by_cases hT0 : T ≤ stA0.tau.length
            · exact Or.inl (le_trans (by omega) hmin_le)
            · right
              have hltT : stA0.tau.length < T := Nat.lt_of_not_ge hT0
              have hev : Even stA0.tau.length := by rw [hmod3.2.2.1]; exact (hmod3.1 stA0.e).1
              have hpr_big : stA0.tau <+: zList := by rw [hmod3.2.2.1]; exact (hmod3.1 stA0.e).2
              have hpr_small : stA0.tau <+: paddedTreeList T (2 * F) x y := by
                -- Both `zList` and `paddedTreeList T (2*F) x y` agree on the first `T` bits, and `stA0.tau.length < T`!
                have htake : stA0.tau = (paddedTreeList T (2 * F) x y).take stA0.tau.length := by
                  apply List.ext_getElem (by simp [paddedTreeList]; omega)
                  intro i hi1 hi2
                  obtain ⟨suf, hsuf⟩ := hpr_big
                  have h1 : stA0.tau[i]'hi1 = zList[i]'(by rw [← hsuf]; simp; omega) := by
                    have h' : (stA0.tau ++ suf)[i]'(by simp; omega) = stA0.tau[i]'hi1 := List.getElem_append_left hi1
                    simpa [hsuf] using h'.symm
                  rw [h1, List.getElem_take]
                  simp only [zList, paddedTreeList]
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
                rw [htake]; exact List.take_prefix _ _
              set stEnd := frameRunFrom L F Kfn evalA evalB (frameDataErasures F N e r)
                (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (2 * F)
              have hdp := hdata_couple hsync0
              have hdp1 := congrArg Prod.fst hdp
              have hdp2 := congrArg Prod.snd hdp
              dsimp only at hdp1 hdp2
              have hpad_len : (paddedTreeList T (2 * F) x y).length = T + 2 * F := by
                simp only [paddedTreeList, List.length_append, List.length_ofFn, List.length_replicate]
              have hinv10 := zero_error_frame_invariant (F := F) hL Kfn (evalTreePadded_matches T (2 * F) x y)
                hev hpr_small (by rw [hpad_len]; omega) (frameDataErasures F N e r)
              obtain ⟨hokA, hokB, hadv10⟩ := hinv10.2 hsg.2.1
              change (frameOutput stEnd.1).1 = true at hokA
              change (frameOutput stEnd.2).1 = true at hokB
              have hst_win := frameStuffCount_le_maskStuffCount_window hL z K x y rfl stA0.tau hev
                hpr_small (by omega) (frameDataErasures F N e r) hsg.2.1
              have houtA_eq : outA = frameOutput stEnd.1 := by simp only [outA, hsync0.2.1, ↓reduceIte, hdp1]
              have houtB_eq : outB = frameOutput stEnd.2 := by simp only [outB, hsync0.2.2, ↓reduceIte, hdp2]
              have hcand_eq : (frameOutput stEnd.1).2 = (frameOutput stEnd.2).2 := (hinv10.1 ⟨hokA, hokB⟩).1
              have herA_f : erasedToA = false := by simp [erasedToA, hsg.2.2.2]
              have herB_f : erasedToB = false := by simp [erasedToB, hsg.2.2.1]
              have hstA1_tau : stA1.tau = (frameOutput stEnd.1).2 := by
                dsimp only [stA1]; rw [hdecA, herA_f, houtA_eq, houtB_eq]
                simp [PartyCommitState.step, hsync0.2.1, hokA, hokB, PartyCommitState.msg, hsync0.1]
              have hstB1_tau : stB1.tau = (frameOutput stEnd.1).2 := by
                dsimp only [stB1]; rw [hdecB, herB_f, houtA_eq, houtB_eq]
                simp [PartyCommitState.step, hsync0.2.2, hokA, hokB, PartyCommitState.msg, hsync0.1, hcand_eq]
              have hmin1 : min stA1.tau.length stB1.tau.length = (frameOutput stEnd.1).2.length := by
                rw [hstA1_tau, hstB1_tau, min_self]
              rw [← htau_eq, min_self, min_self] at hsum_le
              -- Disjoint union: `S_below m0 + |S ∩ [m0 + 2*(L-1), m1 + 1]| ≤ S_below m1`!
              set m0 := stA0.tau.length
              set m1 := (frameOutput stEnd.1).2.length
              set Win : Finset (Fin (T + 2 * F)) := Finset.univ.filter fun i : Fin (T + 2 * F) =>
                m0 + 2 * (L - 1) ≤ i.val ∧ i.val ≤ m1 + 1 ∧ 2 * (L - 1) ≤ i.val ∧
                ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true
              have hS_add : S_below m0 + Win.card ≤ S_below m1 := by
                have hm01 : m0 ≤ m1 := by rw [← hmin0, ← hmin1]; exact hmin_le
                have hdisj : Disjoint (Finset.univ.filter fun i : Fin (T + 2 * F) =>
                    i.val ≤ m0 + 1 ∧ 2 * (L - 1) ≤ i.val ∧
                    ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true) Win := by
                  rw [Finset.disjoint_left]; intro i hi1 hi2
                  rw [Finset.mem_filter] at hi1 hi2; omega
                have hsub : (Finset.univ.filter fun i : Fin (T + 2 * F) =>
                    i.val ≤ m0 + 1 ∧ 2 * (L - 1) ≤ i.val ∧
                    ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true) ∪ Win ⊆
                    Finset.univ.filter fun i : Fin (T + 2 * F) =>
                      i.val ≤ m1 + 1 ∧ 2 * (L - 1) ≤ i.val ∧
                      ∀ j : Fin (L - 1), xor (zPad ⟨i.val - 2 * (j.val + 1), by omega⟩) (K ⟨i.val - 2 * (j.val + 1), by omega⟩) = true := by
                  intro i hi; rw [Finset.mem_union] at hi; rw [Finset.mem_filter]
                  rcases hi with h | h <;> rw [Finset.mem_filter] at h
                  · exact ⟨Finset.mem_univ _, by omega, h.2.2⟩
                  · exact ⟨Finset.mem_univ _, h.2.2.1, h.2.2.2⟩
                have hcard := Finset.card_le_card hsub
                rw [Finset.card_union_of_disjoint hdisj] at hcard
                exact hcard
              have hcomb : m1 + (6 * L + 21) * erasureCount (frameDataErasures F N e r) 0 (2 * F) + 2 * Win.card ≥ m0 + 2 * F := by
                change m1 + (2 * L + 7) * erasureCount (frameDataErasures F N e r) 0 (2 * F) +
                  2 * frameStuffCount L F Kfn evalA evalB (frameDataErasures F N e r)
                    (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (2 * F) ≥ m0 + 2 * F at hadv10
                change frameStuffCount L F Kfn evalA evalB (frameDataErasures F N e r)
                    (FramePartyState.init stA0.tau, FramePartyState.init stA0.tau) 0 (2 * F) ≤
                  Win.card + (2 * L + 7) * erasureCount (frameDataErasures F N e r) 0 (2 * F) at hst_win
                nlinarith
              have hcomb_R : (m0 : ℝ) + frameCredit L F N e r ≤ (m1 : ℝ) + 2 * (Win.card : ℝ) := by
                unfold frameCredit; simp only [hsg, ↓reduceIte]
                have hR : (m0 : ℝ) + 2 * (F : ℝ) ≤ (m1 : ℝ) + (6 * (L : ℝ) + 21) * (erasureCount (frameDataErasures F N e r) 0 (2 * F) : ℝ) + 2 * (Win.card : ℝ) := by
                  exact_mod_cast hcomb
                linarith
              have hS_add_R : (S_below m0 : ℝ) + (Win.card : ℝ) ≤ (S_below m1 : ℝ) := by exact_mod_cast hS_add
              rw [hstA1_tau, hstB1_tau]; simp only [min_self]
              change (∑ q : Fin r, frameCredit L F N e q.val) ≤ (m0 : ℝ) + 2 * (S_below m0 : ℝ) at hsum_le
              change (∑ q : Fin r, frameCredit L F N e q.val) + frameCredit L F N e r ≤ (m1 : ℝ) + 2 * (S_below m1 : ℝ)
              linarith
          · right
            have hfc0 : frameCredit L F N e r = 0 := by unfold frameCredit; simp [hsg]
            have hmin_R : (min stA0.tau.length stB0.tau.length : ℝ) ≤ (min stA1.tau.length stB1.tau.length : ℝ) := by exact_mod_cast hmin_le
            have hS_R : (S_below (min stA0.tau.length stB0.tau.length) : ℝ) ≤ (S_below (min stA1.tau.length stB1.tau.length) : ℝ) := by
              exact_mod_cast hS_below_mono hmin_le
            linarith
  -- Conclude at `r = Rtot`:
  obtain ⟨⟨seq, hmod3⟩, _, _, _, _, hprog⟩ := hframes Rtot le_rfl
  set obsEnd := strat.run x y e (frameLen * Rtot) (Nat.mul_div_le N frameLen)
  set stAEnd := runPartyFrames L F Kfn false evalA Rtot (heard strat.schedule false (Nat.mul_div_le N frameLen) obsEnd)
  set stBEnd := runPartyFrames L F Kfn true evalB Rtot (heard strat.schedule true (Nat.mul_div_le N frameLen) obsEnd)
  have hT_le : T ≤ min stAEnd.tau.length stBEnd.tau.length := by
    rcases hprog with hT | hsum
    · exact hT
    · have hS_R : (S_below (min stAEnd.tau.length stBEnd.tau.length) : ℝ) ≤ (maskStuffCount L F T z K : ℝ) := by
        exact_mod_cast hS_below_le _
      have hT_R : (T : ℝ) ≤ (min stAEnd.tau.length stBEnd.tau.length : ℝ) := by linarith
      exact_mod_cast hT_R
  have hprefA : stAEnd.tau <+: zList := by rw [hmod3.2.2.1]; exact (hmod3.1 stAEnd.e).2
  have hprefB : stBEnd.tau <+: zList := by rw [hmod3.2.2.2.1]; exact (hmod3.1 stBEnd.e).2
  have hobs_match : ∀ party : Bool,
      (fun i : Fin (frameLen * Rtot) => heard strat.schedule party le_rfl (strat.run x y e N le_rfl) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_div_le N frameLen)⟩) =
      heard strat.schedule party (Nat.mul_div_le N frameLen) obsEnd := by
    intro party; funext i; simp only [heard, obsEnd]
    have hcast : Fin.castLE le_rfl ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_div_le N frameLen)⟩ =
        Fin.castLE (Nat.mul_div_le N frameLen) i := Fin.ext rfl
    rw [hcast]
    exact congrArg (fun o => if strat.schedule (Fin.castLE (Nat.mul_div_le N frameLen) i) = party then none else o)
      (strat.run_castLE x y e (Nat.mul_div_le N frameLen) le_rfl i)
  have hget_pref : ∀ (l : List Bool), l <+: zList → T ≤ l.length → ∀ i : Fin T, l.getD i.val false = z i := by
    intro l hpr hl i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    obtain ⟨suf, hsuf⟩ := hpr
    have h1 : l[i.val]'(by omega) = zList[i.val]'(by rw [← hsuf]; simp; omega) := by
      have h' : (l ++ suf)[i.val]'(by simp; omega) = l[i.val]'(by omega) := List.getElem_append_left (by omega)
      simpa [hsuf] using h'.symm
    rw [h1]; simp only [zList, paddedTreeList]
    rw [List.getElem_append_left (by simp), List.getElem_ofFn]
  unfold OrderedStrategy.outputs
  ext i
  · dsimp only [strat, frameCheckpointStrategy]
    simp only [heval_eqA]
    change (runPartyFrames L F Kfn false evalA Rtot (fun j : Fin (frameLen * Rtot) =>
        heard strat.schedule false le_rfl (strat.run x y e N le_rfl) ⟨j.val, lt_of_lt_of_le j.isLt (Nat.mul_div_le N frameLen)⟩)).tau.getD i.val false = z i
    rw [hobs_match false]
    exact hget_pref stAEnd.tau hprefA (le_trans hT_le (min_le_left _ _)) i
  · dsimp only [strat, frameCheckpointStrategy]
    simp only [heval_eqB]
    change (runPartyFrames L F Kfn true evalB Rtot (fun j : Fin (frameLen * Rtot) =>
        heard strat.schedule true le_rfl (strat.run x y e N le_rfl) ⟨j.val, lt_of_lt_of_le j.isLt (Nat.mul_div_le N frameLen)⟩)).tau.getD i.val false = z i
    rw [hobs_match true]
    exact hget_pref stBEnd.tau hprefB (le_trans hT_le (min_le_right _ _)) i

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (`thm:small-eps-ach`): Self-contained small-`ε` achievability.**
For every `ε ∈ (0, 2^{-12})`,
`1 - 24 * ε * log_2(1 / ε) ≤ privateCapacity ε`. -/
theorem small_eps_achievability {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-12 : ℤ)) :
    1 - 24 * ε * Real.logb 2 (1 / ε) ≤
      privateCapacity ε hε0.le (hε1.le.trans (by norm_num)) := by
  have hε_small : ε < 1 / 4096 := by
    have hpow : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
    rwa [hpow] at hε1
  have hε1' : ε < 1 := by linarith
  set L : ℕ := Nat.ceil (Real.logb 2 (1 / ε)) + 6
  set F : ℕ := Nat.ceil (1 / ε)
  set R0 : ℝ := (1 - (12.02 * (L : ℝ) + 39.06) * ε - 12 * ε ^ 4) / ((1 + 12 * ε) * (1 + ε / 8))
  obtain ⟨hR0_gt, hR0_lt1⟩ := small_eps_rate_margin hε0 hε1
  change 1 - 24 * ε * Real.logb 2 (1 / ε) < R0 at hR0_gt
  change R0 < 1 at hR0_lt1
  have hL_ge2 : 2 ≤ L := by dsimp [L]; omega
  have hF_pos : 0 < F := Nat.ceil_pos.mpr (by positivity)
  have h2L : (1 / 2 : ℝ) ^ (L - 1) ≤ ε / 32 := by
    have hlog_le : Real.logb 2 (1 / ε) ≤ (Nat.ceil (Real.logb 2 (1 / ε)) : ℝ) := Nat.le_ceil _
    have hexp : Real.logb 2 (32 / ε) ≤ (L - 1 : ℕ) := by
      have h32 : Real.logb 2 (32 / ε) = 5 + Real.logb 2 (1 / ε) := by
        rw [show (32 : ℝ) / ε = 2 ^ (5 : ℕ) * (1 / ε) by ring,
          Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      have hL1 : ((L - 1 : ℕ) : ℝ) = (Nat.ceil (Real.logb 2 (1 / ε)) : ℝ) + 5 := by
        dsimp [L]; push_cast; ring
      linarith
    have hpow_ge : 32 / ε ≤ (2 : ℝ) ^ (L - 1) := by
      have h1 : (2 : ℝ) ^ Real.logb 2 (32 / ε) = 32 / ε := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      rw [← h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
    simpa [div_eq_mul_inv] using hpow_ge
  have hR0_pos : 0 < R0 := by
    have hlog_le : Real.logb 2 (1 / ε) < 1 / (24 * ε) := by
      -- Since `x > 0 → log_2(x) < x / 24`? Even simpler: `R0 = numerator / denominator`,
      -- and we already know `ε < 1/4096` and `log_2(1/ε) ≤ (1/ε)^(1/2) / ...` — actually `log_2(x) ≤ x / ln 2` is too loose,
      -- use `Real.log_le_sub_one_of_pos` on `1 / (ε * 128)`: `log(1/ε) = log(128) + log(1/(128ε)) ≤ 5 + 1/(128ε)`,
      -- so `Real.logb 2 (1/ε) = log(1/ε) / log 2 ≤ (5 + 1/(128ε)) / 0.69 < 1 / (24 ε)`!
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : Real.log (1 / (128 * ε)) ≤ 1 / (128 * ε) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (128 : ℝ) ≤ 5 := by
        have h128 : (128 : ℝ) = 2 ^ (7 : ℕ) := by norm_num
        rw [h128, Real.log_pow]; push_cast
        linarith [Real.log_two_lt_d9]
      have h3 : Real.log (1 / ε) = Real.log 128 + Real.log (1 / (128 * ε)) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp [hε0.ne']
      rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
      have h4 : (1 / (24 * ε)) * Real.log 2 > 0.69 / (24 * ε) := by
        have := mul_lt_mul_of_pos_left hlog2 (show 0 < 1 / (24 * ε) by positivity)
        linarith [show 1 / (24 * ε) * 0.69 = 0.69 / (24 * ε) by ring]
      have h5 : (5 : ℝ) + 1 / (128 * ε) - 1 < 0.69 / (24 * ε) := by
        rw [lt_div_iff₀ (by positivity)]
        have h6 : (1 / (128 * ε)) * (24 * ε) = 24 / 128 := by field_simp [hε0.ne']
        nlinarith
      linarith
    have hprod : 24 * ε * Real.logb 2 (1 / ε) < 1 := by
      have := mul_lt_mul_of_pos_left hlog_le (show 0 < 24 * ε by positivity)
      rwa [mul_one_div_cancel (by positivity)] at this
    linarith
  -- Show `∀ R' ∈ Ioo 0 R0, PrivateAchievable ε hε0.le hε1'.le R'` via `hoeffding_mask_derandomization`!
  have hach_all : ∀ R' ∈ Set.Ioo (0 : ℝ) R0, PrivateAchievable ε hε0.le hε1'.le R' := by
    intro R' ⟨hR'0, hR'lt⟩
    set R := (R' + R0) / 2
    have hR0' : 0 < R := by dsimp [R]; linarith
    have hR1' : R < 1 := by dsimp [R]; linarith
    have hRlt0 : R < R0 := by dsimp [R]; linarith
    have hR'ltR : R' < R := by dsimp [R]; linarith
    set μf : ℝ := (2 * (F : ℝ)) * (1 - (12.02 * (L : ℝ) + 39.06) * ε - 12 * ε ^ 4)
    have hμf_pos : 0 < μf := by
      dsimp [μf]; apply mul_pos (by positivity)
      have hden : 0 < (1 + 12 * ε) * (1 + ε / 8) := by positivity
      have := mul_pos hR0_pos hden
      dsimp [R0] at this; rwa [div_mul_cancel₀ _ hden.ne'] at this
    set γ : ℝ := (1 - R / R0) / 2
    have hγ_pos : 0 < γ := by dsimp [γ]; rw [div_pos_iff_of_pos_right (by norm_num), sub_pos, div_lt_one hR0_pos]; exact hRlt0
    set B : ℝ := (6 * (L : ℝ) + 22) * (2 * (F : ℝ))
    let Nof (T : ℕ) : ℕ := Nat.floor ((T : ℝ) / R)
    let RtotOf (T : ℕ) : ℕ := Nof T / (2 * F + 24)
    let pChan (T : ℕ) : ℝ :=
      maskExpect ε hε0.le hε1'.le (fun e : Fin (Nof T) → Bool =>
        if (∑ r : Fin (RtotOf T), frameCredit L F (Nof T) e r.val) < (1 + ε / 8) * (T : ℝ) then (1 : ℝ) else 0)
    let f (T : ℕ) (z : Fin T → Bool) (K : Fin (T + 2 * F) → Bool) : ℝ :=
      min 1 (pChan T + if (ε / 16) * (T : ℝ) < (maskStuffCount L F T z K : ℝ) then (1 : ℝ) else 0)
    let δ (T : ℕ) : ℝ :=
      if 0 < T ∧ 4 * F ≤ T ∧ 0 < RtotOf T ∧ (1 + ε / 8) * (T : ℝ) ≤ (1 - γ) * (RtotOf T : ℝ) * μf then
        12 * B ^ 2 / ((RtotOf T : ℝ) * γ ^ 2 * μf ^ 2) +
        (4 * (L : ℝ) + 1) * (T + 2 * F : ℝ) / ((ε / 64 * (T : ℝ)) ^ 2)
      else 1
    -- Apply `hoeffding_mask_derandomization` at rate `R`!
    have hderand := hoeffding_mask_derandomization (ε := ε) (R := R) hε0.le hε1' hR0' hR1'
      (fun T => T + 2 * F)
      (fun T => fun t : Fin (Nof T) => decide (t.val % 2 = 1))
      (fun T K => frameCheckpointStrategy L F T (Nof T) K)
      (fun _ _ => rfl)
      f
      (fun T z K => le_min zero_le_one (add_nonneg
        ((maskExpect_const (ε := ε) (hε := hε0.le) (hε' := hε1'.le) (0 : ℝ)).symm.le.trans <|
          maskExpect_mono fun _ => by split_ifs <;> norm_num)
        (by split_ifs <;> norm_num)))
      (fun _ _ _ => min_le_left _ _)
      (fun T K x y => by
        refine le_min ((maskExpect_mono fun _ => by split_ifs <;> norm_num).trans (maskExpect_const (1 : ℝ)).le) ?_
        by_cases hbadM : (ε / 16) * (T : ℝ) < (maskStuffCount L F T ((treeProtocol T).transcript x y) K : ℝ)
        · simp only [hbadM, ↓reduceIte]
          have h1 : maskExpect ε hε0.le hε1'.le (fun e : Fin (Nof T) → Bool =>
              if (frameCheckpointStrategy L F T (Nof T) K).outputs x y e = ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y)
              then (0 : ℝ) else 1) ≤ 1 :=
            (maskExpect_mono fun _ => by split_ifs <;> norm_num).trans (maskExpect_const (1 : ℝ)).le
          have h2 : 0 ≤ pChan T :=
            (maskExpect_const (ε := ε) (hε := hε0.le) (hε' := hε1'.le) (0 : ℝ)).symm.le.trans <|
              maskExpect_mono fun _ => by split_ifs <;> norm_num
          linarith
        · simp only [hbadM, ↓reduceIte, add_zero]
          apply maskExpect_mono; intro e
          by_cases hbadC : (∑ r : Fin (RtotOf T), frameCredit L F (Nof T) e r.val) < (1 + ε / 8) * (T : ℝ)
          · simp only [hbadC, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [hbadC, ↓reduceIte]
            have hcred : (T : ℝ) + 2 * (maskStuffCount L F T ((treeProtocol T).transcript x y) K : ℝ) ≤
                ∑ r : Fin (RtotOf T), frameCredit L F (Nof T) e r.val := by linarith
            rw [frameCheckpointStrategy_outputs_of_credit hL_ge2 K x y e hcred]; simp)
      δ
      (by
        -- Show `δ T → 0` as `T → ∞`!
        have hRtot_grow : Tendsto (fun T : ℕ => (RtotOf T : ℝ)) atTop atTop := by
          have h1 : Tendsto (fun T : ℕ => ((T : ℝ) / R - 1 - (2 * F + 24 : ℝ)) / (2 * F + 24 : ℝ)) atTop atTop := by
            have hdiv : Tendsto (fun T : ℕ => (T : ℝ) * (1 / (R * (2 * F + 24 : ℝ)))) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
            have hsub := hdiv.atTop_add (tendsto_const_nhds (x := -(1 + (2 * F + 24 : ℝ)) / (2 * F + 24 : ℝ)))
            refine hsub.congr fun T => ?_; field_simp [hR0'.ne', show (2 * (F : ℝ) + 24) ≠ 0 by positivity]; ring
          refine tendsto_atTop_mono (fun T => ?_) h1
          have hfl : (T : ℝ) / R - 1 < (Nof T : ℝ) := Nat.sub_one_lt_floor _
          have hdiv_nat : Nof T < (RtotOf T + 1) * (2 * F + 24) := by
            have := Nat.div_add_mod (Nof T) (2 * F + 24)
            have := Nat.mod_lt (Nof T) (show 0 < 2 * F + 24 by omega)
            dsimp [RtotOf]; nlinarith
          have hdiv_R : (Nof T : ℝ) < ((RtotOf T : ℝ) + 1) * (2 * (F : ℝ) + 24) := by exact_mod_cast hdiv_nat
          rw [div_le_iff₀ (show (0 : ℝ) < 2 * (F : ℝ) + 24 by positivity)]
          linarith
        have hcond_ev : ∀ᶠ T : ℕ in atTop,
            0 < T ∧ 4 * F ≤ T ∧ 0 < RtotOf T ∧ (1 + ε / 8) * (T : ℝ) ≤ (1 - γ) * (RtotOf T : ℝ) * μf := by
          -- Since `(1 - γ) * μf / (R * (2*F + 24)) ≥ (1 - γ) * R0 / R * (1 + ε/8) > (1 + ε/8)`!
          have hslope : (1 + ε / 8) < (1 - γ) * μf / (R * (2 * (F : ℝ) + 24)) := by
            have h12F : (2 * (F : ℝ) + 24) ≤ (2 * (F : ℝ)) * (1 + 12 * ε) := by
              have hF_ge : 1 / ε ≤ (F : ℝ) := Nat.le_ceil _
              have hFε : 1 ≤ (F : ℝ) * ε := by
                have := mul_le_mul_of_nonneg_right hF_ge hε0.le
                rwa [one_div_mul_cancel hε0.ne'] at this
              nlinarith
            have hμ_ge : R0 * (1 + ε / 8) * (2 * (F : ℝ) + 24) ≤ μf := by
              have hnum : R0 * ((1 + 12 * ε) * (1 + ε / 8)) = 1 - (12.02 * (L : ℝ) + 39.06) * ε - 12 * ε ^ 4 := by
                dsimp [R0]; field_simp [show (1 + 12 * ε) * (1 + ε / 8) ≠ 0 by positivity]
              have h2 : R0 * (1 + ε / 8) * (2 * (F : ℝ) + 24) ≤ R0 * (1 + ε / 8) * ((2 * (F : ℝ)) * (1 + 12 * ε)) :=
                mul_le_mul_of_nonneg_left h12F (by positivity)
              have h3 : R0 * (1 + ε / 8) * ((2 * (F : ℝ)) * (1 + 12 * ε)) = μf := by
                dsimp [μf]; rw [← hnum]; ring
              linarith
            rw [lt_div_iff₀ (by positivity)]
            have hratio : 1 < (1 - γ) * (R0 / R) := by
              dsimp [γ]
              have h1 : (1 - (1 - R / R0) / 2) * (R0 / R) = (R0 / R + 1) / 2 := by field_simp [hR0'.ne', hR0_pos.ne']; ring
              rw [h1]; have : 1 < R0 / R := (one_lt_div hR0').mpr hRlt0; linarith
            have hmul1 : (1 + ε / 8) * (R * (2 * (F : ℝ) + 24)) < (1 - γ) * (R0 / R) * ((1 + ε / 8) * (R * (2 * (F : ℝ) + 24))) := by
              nlinarith [show 0 < (1 + ε / 8) * (R * (2 * (F : ℝ) + 24)) by positivity]
            have hmul2 : (1 - γ) * (R0 / R) * ((1 + ε / 8) * (R * (2 * (F : ℝ) + 24))) =
                (1 - γ) * (R0 * (1 + ε / 8) * (2 * (F : ℝ) + 24)) := by field_simp [hR0'.ne']
            have h1g : 0 < 1 - γ := by dsimp [γ]; linarith [show 0 < R / R0 by positivity]
            nlinarith [mul_le_mul_of_nonneg_left hμ_ge h1g.le]
          have h1g : 0 < 1 - γ := by dsimp [γ]; linarith [show 0 < R / R0 by positivity]
          have hgap_slope : 0 < (1 - γ) * μf / (R * (2 * (F : ℝ) + 24)) - (1 + ε / 8) := sub_pos.mpr hslope
          let thresh : ℝ := (2 * (F : ℝ) + 25) * ((1 - γ) * μf / (2 * (F : ℝ) + 24)) /
              ((1 - γ) * μf / (R * (2 * (F : ℝ) + 24)) - (1 + ε / 8))
          let Tmin : ℕ := max (max 1 (4 * F)) (Nat.ceil thresh + 1)
          filter_upwards [Filter.eventually_ge_atTop Tmin, hRtot_grow.eventually_gt_atTop 0] with T hT hRpos
          refine ⟨by omega, by omega, by exact_mod_cast hRpos, ?_⟩
          have hfl : (T : ℝ) / R - 1 < (Nof T : ℝ) := Nat.sub_one_lt_floor _
          have hdiv_nat : Nof T < (RtotOf T + 1) * (2 * F + 24) := by
            have := Nat.div_add_mod (Nof T) (2 * F + 24)
            have := Nat.mod_lt (Nof T) (show 0 < 2 * F + 24 by omega)
            dsimp [RtotOf]; nlinarith
          have hdiv_R : (Nof T : ℝ) < ((RtotOf T : ℝ) + 1) * (2 * (F : ℝ) + 24) := by exact_mod_cast hdiv_nat
          have hRtot_lb : ((T : ℝ) / R - (2 * (F : ℝ) + 25)) / (2 * (F : ℝ) + 24) ≤ (RtotOf T : ℝ) := by
            rw [div_le_iff₀ (show (0 : ℝ) < 2 * (F : ℝ) + 24 by positivity)]; linarith
          have hT_big : thresh ≤ (T : ℝ) := by
            have h1 : (Nat.ceil thresh : ℝ) ≤ (T : ℝ) := by
              exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hT)
            exact (Nat.le_ceil thresh).trans h1
          have hT_mul := (div_le_iff₀ hgap_slope).mp hT_big
          have hmul_lb := mul_le_mul_of_nonneg_left hRtot_lb (show 0 ≤ (1 - γ) * μf by positivity)
          have hrew : (1 - γ) * μf * (((T : ℝ) / R - (2 * (F : ℝ) + 25)) / (2 * (F : ℝ) + 24)) =
              (T : ℝ) * ((1 - γ) * μf / (R * (2 * (F : ℝ) + 24))) - (2 * (F : ℝ) + 25) * ((1 - γ) * μf / (2 * (F : ℝ) + 24)) := by
            field_simp [hR0'.ne', show (2 * (F : ℝ) + 24) ≠ 0 by positivity]
          linarith
        have htend1 : Tendsto (fun T : ℕ => 12 * B ^ 2 / ((RtotOf T : ℝ) * γ ^ 2 * μf ^ 2)) atTop (𝓝 0) := by
          have h := (tendsto_inv_atTop_zero.comp hRtot_grow).const_mul (12 * B ^ 2 / (γ ^ 2 * μf ^ 2))
          rw [mul_zero] at h
          refine h.congr fun T => ?_; dsimp only [Function.comp_apply]; ring
        have htend2 : Tendsto (fun T : ℕ => (4 * (L : ℝ) + 1) * (T + 2 * F : ℝ) / ((ε / 64 * (T : ℝ)) ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun T : ℕ => ((4 * (L : ℝ) + 1) / (ε / 64) ^ 2) * (T : ℝ)⁻¹ +
              ((4 * (L : ℝ) + 1) * (2 * (F : ℝ)) / (ε / 64) ^ 2) * ((T : ℝ)⁻¹ ^ 2)) atTop (𝓝 0) := by
            have ha := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((4 * (L : ℝ) + 1) / (ε / 64) ^ 2)
            have hb := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2).const_mul ((4 * (L : ℝ) + 1) * (2 * (F : ℝ)) / (ε / 64) ^ 2)
            simpa using ha.add hb
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop 0] with T hT
          have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
          field_simp [hTR, show ε / 64 ≠ 0 by positivity]
        have htend_sum : Tendsto (fun T : ℕ =>
            12 * B ^ 2 / ((RtotOf T : ℝ) * γ ^ 2 * μf ^ 2) +
            (4 * (L : ℝ) + 1) * (T + 2 * F : ℝ) / ((ε / 64 * (T : ℝ)) ^ 2)) atTop (𝓝 0) := by
          simpa using htend1.add htend2
        refine htend_sum.congr' ?_
        filter_upwards [hcond_ev] with T hT
        simp [δ, hT])
      (fun T z => by
        dsimp only [δ]
        by_cases hcond : 0 < T ∧ 4 * F ≤ T ∧ 0 < RtotOf T ∧ (1 + ε / 8) * (T : ℝ) ≤ (1 - γ) * (RtotOf T : ℝ) * μf
        · rw [if_pos hcond]
          obtain ⟨hTpos, h4FT, hRpos, hthresh⟩ := hcond
          have hle_sum : distExpect (ProbDist.uniform : ProbDist (Fin (T + 2 * F) → Bool)) (f T z) ≤
              pChan T + distExpect (ProbDist.uniform : ProbDist (Fin (T + 2 * F) → Bool)) (fun K =>
                if (ε / 16) * (T : ℝ) < (maskStuffCount L F T z K : ℝ) then (1 : ℝ) else 0) := by
            have hpw : ∀ K, f T z K ≤ pChan T + if (ε / 16) * (T : ℝ) < (maskStuffCount L F T z K : ℝ) then (1 : ℝ) else 0 :=
              fun _ => min_le_right _ _
            refine (distExpect_mono _ hpw).trans ?_
            rw [distExpect_add, distExpect_const]
          have hpChan_le : pChan T ≤ 12 * B ^ 2 / ((RtotOf T : ℝ) * γ ^ 2 * μf ^ 2) := by
            have hpw : ∀ e : Fin (Nof T) → Bool,
                (if (∑ r : Fin (RtotOf T), frameCredit L F (Nof T) e r.val) < (1 + ε / 8) * (T : ℝ) then (1 : ℝ) else 0) ≤
                (if (∑ r : Fin (RtotOf T), frameCredit L F (Nof T) e r.val) < (1 - γ) * (RtotOf T : ℝ) * μf then (1 : ℝ) else 0) := by
              intro e; split_ifs <;> try norm_num
              linarith
            refine (maskExpect_mono hpw).trans ?_
            exact frameCredit_1dep_chebyshev hε0.le hε1'.le hRpos (Nat.mul_div_le (Nof T) (2 * F + 24)) hμf_pos hγ_pos
              (fun r => frameCredit_expect_lower hε0 hε1 ((Nat.mul_le_mul_left (2 * F + 24) r.isLt).trans (Nat.mul_div_le (Nof T) (2 * F + 24))))
          have hmask_le := maskStuffCount_chebyshev hL_ge2 hTpos hε0 h2L h4FT z
          push_cast at hmask_le
          linarith
        · rw [if_neg hcond]
          exact (distExpect_mono _ fun _ => min_le_left _ _).trans (distExpect_const _ 1).le)
    exact hderand R' ⟨hR'0, hR'ltR⟩
  -- Deduce `1 - 24 * ε * log_2(1 / ε) ≤ R0 ≤ privateCapacity ε`!
  have hbdd : BddAbove (insert 0 {R | PrivateAchievable ε hε0.le hε1'.le R}) :=
    ⟨1, by rintro r (rfl | hr); exact zero_le_one; exact hr.1.2⟩
  have hR0_le : R0 ≤ privateCapacity ε hε0.le hε1'.le := by
    apply le_of_forall_pos_lt_add
    intro η hη
    let R' := max (R0 - η / 2) (R0 / 2)
    have hR'mem : R' ∈ Set.Ioo (0 : ℝ) R0 := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    have hle : R' ≤ privateCapacity ε hε0.le hε1'.le := le_csSup hbdd (Set.mem_insert_of_mem _ (hach_all R' hR'mem))
    have hmax : R0 - η / 2 ≤ R' := le_max_left _ _
    linarith
  exact hR0_gt.le.trans hR0_le

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity

