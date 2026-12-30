import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBayesScoreRegisters
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSelection

/-! # Save one exact Bayes score without changing the source tables -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesScoreStore

open StateTransition TimedTransducer SolverResultTransfer

abbrev Register (g a m : ℕ) := BayesScoreRegisters.Register g a m ⊕ (Fin a ⊕ Bool)

abbrev scoreSlot {g a m : ℕ} (action : Fin a) : Register g a m := .inr (.inl action)
abbrev scoreSource {g a m : ℕ} : Register g a m := .inl BayesScoreRegisters.score

instance (solver : KhachiyanBinarySolver) (g a m : ℕ) : DecidableEq (Stack solver (Register g a m)) :=
  RegisterEmbedding.stackDecidableEq solver

private def embed {g a m : ℕ} : BayesScoreRegisters.Register g a m ↪ Register g a m :=
  ⟨Sum.inl, by intro _ _ h; exact Sum.inl.inj h⟩

private def project {g a m : ℕ} (s : RegisterState (Register g a m)) : RegisterState (BayesScoreRegisters.Register g a m) :=
  ⟨fun r => s.bank (.inl r), s.held⟩

private def copy {g a m : ℕ} (solver : KhachiyanBinarySolver) (action : Fin a) : Layout (Alphabet solver (Register g a m)) :=
  registerCopyLayout solver scoreSource (scoreSlot action) Sum.inl_ne_inr

def routine {g a m : ℕ} (solver : KhachiyanBinarySolver) (p : Fin g × Fin a) : Routine (Alphabet solver (Register g a m)) :=
  (RoutineTapeEmbedding.routine (registerWiring solver embed)
    (RationalRegisters.routine solver (BayesScoreRegisters.code (m := m) p))).followedBy (copyRoutine (copy solver p.2))

private noncomputable def computed {g a m : ℕ} (p : Fin g × Fin a) (s : RegisterState (Register g a m)) :
    RegisterState (Register g a m) :=
  installed embed s.bank (sequenceResult (BayesScoreRegisters.code p) (project s))

noncomputable def output {g a m : ℕ} (p : Fin g × Fin a) (s : RegisterState (Register g a m)) :
    RegisterState (Register g a m) := replaceRegister (computed p s) scoreSource (scoreSlot p.2)

theorem score_exact {g a m : ℕ} (p : Fin g × Fin a) (s : RegisterState (Register g a m)) :
    (output p s).bank (scoreSlot p.2) = ∑ i : Fin m,
      s.bank (.inl (BayesScoreRegisters.mass (p.1, i))) * s.bank (.inl (BayesScoreRegisters.distortion (i, p.2))) := by
  simp only [output, replaceRegister, Function.update_self]
  change (computed p s).bank (embed BayesScoreRegisters.score) = _
  rw [computed, installed_at]
  exact (BayesScoreRegisters.result_exact p (project s)).1

theorem inputs_preserved {g a m : ℕ} (p : Fin g × Fin a) (s : RegisterState (Register g a m))
    (r : (Fin g × Fin m) ⊕ (Fin m × Fin a)) :
    (output p s).bank (.inl (.inl r)) = s.bank (.inl (.inl r)) := by
  simp only [output, replaceRegister, Function.update_of_ne Sum.inl_ne_inr]
  change (computed p s).bank (embed (.inl r)) = _
  rw [computed, installed_at]
  exact (BayesScoreRegisters.result_exact p (project s)).2 r

theorem extra_preserved {g a m : ℕ} (p : Fin g × Fin a) (s : RegisterState (Register g a m))
    (r : Fin a ⊕ Bool) (other : r ≠ .inl p.2) : (output p s).bank (.inr r) = s.bank (.inr r) := by
  have neq : (Sum.inr r : Register g a m) ≠ scoreSlot p.2 := fun h => other (Sum.inr.inj h)
  simp only [output, replaceRegister, Function.update_of_ne neq, computed]
  exact installed_other embed _ _ (by rintro ⟨i, h⟩; cases h)

def width {g a : ℕ} (m : ℕ) (p : Fin g × Fin a) (B : ℕ) : ℕ :=
  listHeight (BayesScoreRegisters.code (m := m) p).length B

def time {g a : ℕ} (solver : KhachiyanBinarySolver) (m : ℕ) (p : Fin g × Fin a) (B : ℕ) : ℕ :=
  ((BayesScoreRegisters.code (m := m) p).length * stepBudget solver (width m p B) + 1) + (12 * width m p B + 24)

structure Execution {g a m : ℕ} (solver : KhachiyanBinarySolver) (p : Fin g × Fin a) (s : RegisterState (Register g a m))
    (B : ℕ) where
  run : (routine solver p).Runs (memory solver s) (memory solver (output p s)) (time solver m p B)
  fits : BankFits (width m p B) (output p s)

noncomputable def inTime {g a m B : ℕ} (solver : KhachiyanBinarySolver) (p : Fin g × Fin a)
    (s : RegisterState (Register g a m)) (fit : BankFits B s) : Execution solver p s B := by
  let code := BayesScoreRegisters.code (m := m) p
  let initial := project s
  let ready := sequenceResult code initial
  let u := computed p s
  have initialFits : BankFits B initial := ⟨fun r => fit.values (.inl r), fit.held⟩
  have hReady : BankFits (width m p B) ready := (fixedList_bounds code initial initialFits).2
  have stage := registerRunFromInTime solver embed (RationalRegisters.routine solver code) s
    (BayesScoreRegisters.inTime solver p initial initialFits) (fun _ => rfl) rfl
  have uFits : BankFits (width m p B) u := by
    refine ⟨?_, hReady.held⟩
    intro r
    rcases r with r | r
    · change BernsteinRatHeight ((installed embed s.bank ready).bank (embed r)) _
      rw [installed_at]
      exact hReady.values r
    · change BernsteinRatHeight ((installed embed s.bank ready).bank (.inr r)) _
      rw [installed_other embed _ _ (by rintro ⟨j, h⟩; cases h)]
      exact (fit.values (.inr r)).mono (le_listHeight _ _)
  have save := registerCopyInTime solver (source := scoreSource) (destination := scoreSlot p.2) Sum.inl_ne_inr u
  have w (r : Register g a m) : (encodeRational (u.bank r)).length ≤ 4 * width m p B + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using (uFits.values r).bitLength_le
  have run := Routine.followedByInTime _ _ stage save
  refine ⟨enlargeTime run ?_, ⟨?_, uFits.held⟩⟩
  · have dest := w (scoreSlot p.2)
    have stored := w scoreSource
    change code.length * stepBudget solver (width m p B) + 1 +
      ((encodeRational (u.bank (scoreSlot p.2))).length + 2 * (encodeRational (u.bank scoreSource)).length + 3) ≤ _
    unfold time
    apply Nat.add_le_add_left
    omega
  · intro r
    by_cases dest : r = scoreSlot p.2
    · subst r
      simpa [output, replaceRegister, u] using uFits.values scoreSource
    · simpa [output, replaceRegister, u, Function.update_of_ne dest] using uFits.values r

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesScoreStore
