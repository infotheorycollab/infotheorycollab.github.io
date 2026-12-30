import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Mode of a party in the Checkpoint / Modulo-3 commit protocol of Theorem 4. -/
inductive CommitMode where
  | ready
  | uncertain
  deriving DecidableEq, Repr

/-- Per-party state at the start of a frame: committed frame counter `e`, committed even-length
transcript prefix `tau`, mode (`ready` / `uncertain`), and saved tentative prefix `hatTau`. -/
structure PartyCommitState where
  e : ℕ
  tau : List Bool
  mode : CommitMode
  hatTau : List Bool
  deriving DecidableEq

/-- 3-bit checkpoint message `(e mod 3, ok)` transmitted by a party during the Checkpoint phase. -/
structure CheckpointMsg where
  eMod3 : Fin 3
  ok : Bool
  deriving DecidableEq

def PartyCommitState.msg (s : PartyCommitState) (ok : Bool) : CheckpointMsg :=
  ⟨⟨s.e % 3, Nat.mod_lt _ (by omega)⟩, ok⟩

/-- Local checkpoint update rule for one party `P`, given its Data Phase output `(okP, candP)` and
the received checkpoint message `recv : Option CheckpointMsg` from the opponent (`none` = erased). -/
def PartyCommitState.step (s : PartyCommitState) (okP : Bool) (candP : List Bool)
    (recv : Option CheckpointMsg) : PartyCommitState :=
  match s.mode with
  | .ready =>
    if !okP then
      { s with mode := .ready }
    else
      match recv with
      | none =>
        { s with mode := .uncertain, hatTau := candP }
      | some m =>
        if m.ok && m.eMod3.val = s.e % 3 then
          { e := s.e + 1, tau := candP, mode := .ready, hatTau := s.hatTau }
        else
          { s with mode := .ready }
  | .uncertain =>
    match recv with
    | none => s
    | some m =>
      if m.eMod3.val = (s.e + 1) % 3 then
        { e := s.e + 1, tau := s.hatTau, mode := .ready, hatTau := s.hatTau }
      else
        { s with mode := .ready }

/-- Both parties are in `SYNC` (`e_A = e_B` and both `ready`). -/
def InSync (sA sB : PartyCommitState) : Prop :=
  sA.e = sB.e ∧ sA.mode = .ready ∧ sB.mode = .ready

/-- The modulo-3 commit synchronization invariant of Lemma 11 relative to a target transcript `z`:
there exists a common sequence `seq : ℕ → List Bool` of even-length valid prefixes of `z` such that
`(i)` `|e_A - e_B| ≤ 1` and `tau_P = seq e_P`;
`(ii)` if `e_A = e_B + 1` then `mode_B = uncertain` and `hatTau_B = tau_A`;
`(iii)` symmetrically if `e_B = e_A + 1`. -/
def Mod3Invariant (z : List Bool) (seq : ℕ → List Bool)
    (sA sB : PartyCommitState) : Prop :=
  (∀ k, Even (seq k).length ∧ (seq k) <+: z) ∧
  (sA.e = sB.e ∨ sA.e = sB.e + 1 ∨ sB.e = sA.e + 1) ∧
  sA.tau = seq sA.e ∧
  sB.tau = seq sB.e ∧
  (sA.e = sB.e + 1 → sB.mode = .uncertain ∧ sB.hatTau = sA.tau) ∧
  (sB.e = sA.e + 1 → sA.mode = .uncertain ∧ sA.hatTau = sB.tau)

/-- Initial state at frame 0 satisfies `Mod3Invariant` and `InSync`. -/
theorem mod3_init_invariant (z : List Bool) :
    let init : PartyCommitState := ⟨0, [], .ready, []⟩
    Mod3Invariant z (fun _ => []) init init ∧ InSync init init := by
  refine ⟨⟨fun _ => ⟨⟨0, rfl⟩, List.nil_prefix⟩, Or.inl rfl, rfl, rfl,
    fun h => by omega, fun h => by omega⟩, rfl, rfl, rfl⟩

/-- **Lemma 11 (`lem:mod3-sync`, Modulo-3 commit synchronization invariant).**
One frame of the Checkpoint protocol (assuming the Zero-Error Frame invariant when both parties
start in `SYNC` and finish with `okA = okB = true`, and that an `uncertain` party sets `ok = false`)
preserves `Mod3Invariant`, and whenever both checkpoints are delivered unerased, both parties
finish the frame in `SYNC`. -/
theorem mod3_sync_step (z : List Bool) (seq : ℕ → List Bool)
    (sA sB : PartyCommitState) (hinv : Mod3Invariant z seq sA sB)
    (okA okB : Bool) (candA candB : List Bool)
    (huncA : sA.mode = .uncertain → okA = false)
    (huncB : sB.mode = .uncertain → okB = false)
    (hzeroErr : InSync sA sB → okA = true → okB = true →
      candA = candB ∧ Even candA.length ∧ candA <+: z)
    (erasedToA erasedToB : Bool) :
    let recvA : Option CheckpointMsg := if erasedToA then none else some (sB.msg okB)
    let recvB : Option CheckpointMsg := if erasedToB then none else some (sA.msg okA)
    let sA' := sA.step okA candA recvA
    let sB' := sB.step okB candB recvB
    (∃ seq' : ℕ → List Bool, Mod3Invariant z seq' sA' sB') ∧
    (erasedToA = false → erasedToB = false → InSync sA' sB') := by
  obtain ⟨hseq, hdiff, htauA, htauB, hAB, hBA⟩ := hinv
  intro recvA recvB sA' sB'
  -- Helper arithmetic for modulo 3
  have hmod_ne_succ (e : ℕ) : e % 3 ≠ (e + 1) % 3 := by omega
  have hmod_ne_pred (e : ℕ) : e % 3 ≠ (e + 2) % 3 := by omega
  rcases hdiff with heq | hAgt | hBgt
  · -- Case A: `sA.e = sB.e`
    cases hmA : sA.mode <;> cases hmB : sB.mode
    · -- Both `ready` (i.e., `InSync sA sB`)
      cases hokA : okA <;> cases hokB : okB
      · -- `okA = false, okB = false`
        refine ⟨⟨seq, ?_⟩, ?_⟩
        · simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, Mod3Invariant, hseq, heq, htauA, htauB]
        · intro _ _
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, InSync, heq]
      · -- `okA = false, okB = true`
        refine ⟨⟨seq, ?_⟩, ?_⟩
        · cases erasedToB <;>
            simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
              PartyCommitState.msg, Mod3Invariant, hseq, heq, htauA, htauB]
        · intro _ hB0
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvB, hB0, PartyCommitState.msg, InSync, heq]
      · -- `okA = true, okB = false`
        refine ⟨⟨seq, ?_⟩, ?_⟩
        · cases erasedToA <;>
            simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
              PartyCommitState.msg, Mod3Invariant, hseq, heq, htauA, htauB]
        · intro hA0 _
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, hA0, PartyCommitState.msg, InSync, heq]
      · -- `okA = true, okB = true`: use `hzeroErr`!
        obtain ⟨hcand, heven, hpref⟩ := hzeroErr ⟨heq, hmA, hmB⟩ hokA hokB
        let seq' : ℕ → List Bool := fun k => if k = sA.e + 1 then candA else seq k
        have hseq' : ∀ k, Even (seq' k).length ∧ (seq' k) <+: z := by
          intro k; dsimp only [seq']; split_ifs
          · exact ⟨heven, hpref⟩
          · exact hseq k
        have hseq'_e : seq' sA.e = seq sA.e := by
          dsimp only [seq']; rw [ite_eq_right (by omega)]
        have hseq'_succ : seq' (sA.e + 1) = candA := by
          dsimp only [seq']; simp
        refine ⟨⟨seq', ?_⟩, ?_⟩
        · cases erasedToA <;> cases erasedToB
          · simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
              PartyCommitState.msg, heq, hcand, Mod3Invariant, hseq', hseq'_succ]
            rw [← heq, hseq'_succ, hcand]
          · simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
              PartyCommitState.msg, heq, Mod3Invariant, hseq']
            refine ⟨?_, ?_, hcand.symm, by omega⟩
            · rw [← heq, hseq'_succ]
            · rw [htauB, ← heq, hseq'_e]
          · simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
              PartyCommitState.msg, heq, Mod3Invariant, hseq']
            refine ⟨?_, ?_, by omega, hcand⟩
            · rw [htauA, ← heq]; exact hseq'_e.symm
            · rw [← heq, hseq'_succ, hcand]
          · simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
              Mod3Invariant, hseq']
            refine ⟨Or.inl heq, ?_, ?_, fun h => by omega, fun h => by omega⟩
            · rw [htauA, hseq'_e]
            · rw [htauB, ← heq, hseq'_e]
        · intro hA0 hB0
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
            hA0, hB0, PartyCommitState.msg, heq, InSync]
    · -- `sA.mode = ready, sB.mode = uncertain`
      have hokB : okB = false := huncB hmB
      refine ⟨⟨seq, ?_⟩, ?_⟩
      · cases hokA : okA <;> cases erasedToA <;> cases erasedToB <;>
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
            PartyCommitState.msg, heq, hmod_ne_succ, Mod3Invariant, hseq, htauA, htauB]
      · intro hA0 hB0
        cases hokA : okA <;>
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
            hA0, hB0, PartyCommitState.msg, heq, hmod_ne_succ, InSync]
    · -- `sA.mode = uncertain, sB.mode = ready`
      have hokA : okA = false := huncA hmA
      refine ⟨⟨seq, ?_⟩, ?_⟩
      · cases hokB : okB <;> cases erasedToA <;> cases erasedToB <;>
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
            PartyCommitState.msg, heq, hmod_ne_succ, Mod3Invariant, hseq, htauA, htauB]
      · intro hA0 hB0
        cases hokB : okB <;>
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
            hA0, hB0, PartyCommitState.msg, heq, hmod_ne_succ, InSync]
    · -- Both `uncertain`
      have hokA : okA = false := huncA hmA
      have hokB : okB = false := huncB hmB
      refine ⟨⟨seq, ?_⟩, ?_⟩
      · cases erasedToA <;> cases erasedToB <;>
          simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
            PartyCommitState.msg, heq, hmod_ne_succ, Mod3Invariant, hseq, htauA, htauB]
      · intro hA0 hB0
        simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
          hA0, hB0, PartyCommitState.msg, heq, hmod_ne_succ, InSync]
  · -- Case B: `sA.e = sB.e + 1`
    obtain ⟨hmB, hhatB⟩ := hAB hAgt
    have hokB : okB = false := huncB hmB
    have hne1 : sB.e % 3 ≠ (sB.e + 1) % 3 := hmod_ne_succ sB.e
    have hne2 : sB.e % 3 ≠ (sB.e + 1 + 1) % 3 := by omega
    refine ⟨⟨seq, ?_⟩, ?_⟩
    · cases hmA : sA.mode <;> cases hokA : okA <;> cases erasedToA <;> cases erasedToB <;>
        (simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
          PartyCommitState.msg, hAgt, hne1, hne2, Mod3Invariant, hseq, htauA, htauB, hhatB]; try omega)
    · intro hA0 hB0
      cases hmA : sA.mode <;> cases hokA : okA <;>
        simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
          hA0, hB0, PartyCommitState.msg, hAgt, hne1, hne2, InSync]
  · -- Case C: `sB.e = sA.e + 1` (symmetric to Case B)
    obtain ⟨hmA, hhatA⟩ := hBA hBgt
    have hokA : okA = false := huncA hmA
    have hne1 : sA.e % 3 ≠ (sA.e + 1) % 3 := hmod_ne_succ sA.e
    have hne2 : sA.e % 3 ≠ (sA.e + 1 + 1) % 3 := by omega
    refine ⟨⟨seq, ?_⟩, ?_⟩
    · cases hmB : sB.mode <;> cases hokB : okB <;> cases erasedToA <;> cases erasedToB <;>
        (simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
          PartyCommitState.msg, hBgt, hne1, hne2, Mod3Invariant, hseq, htauA, htauB, hhatA]; try omega)
    · intro hA0 hB0
      cases hmB : sB.mode <;> cases hokB : okB <;>
        simp [sA', sB', PartyCommitState.step, hmA, hmB, hokA, hokB, recvA, recvB,
          hA0, hB0, PartyCommitState.msg, hBgt, hne1, hne2, InSync]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
