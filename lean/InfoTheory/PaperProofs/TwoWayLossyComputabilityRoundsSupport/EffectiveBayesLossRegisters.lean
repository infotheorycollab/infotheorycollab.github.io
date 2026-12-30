import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBayesMinimumRegisters
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalEnclosures

/-! # Sum the minimum reconstruction scores over every observation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesLoss

open StateTransition TimedTransducer

abbrev Register (g a m : ℕ) := BayesMinimum.Register g a m ⊕ Unit
abbrev total {g a m : ℕ} : Register g a m := .inr ()
abbrev view {g a m : ℕ} : BayesMinimum.Register g a m ↪ Register g a m := Function.Embedding.inl

instance (g a m : ℕ) : DecidableEq (Register g a m) :=
  @instDecidableEqSum (BayesMinimum.Register g a m) Unit
    (inferInstanceAs (DecidableEq (BayesScoreStore.Register g a m))) (fun x y => isTrue (Subsingleton.elim x y))

instance (g a m : ℕ) : Fintype (Register g a m) :=
  inferInstanceAs (Fintype (BayesMinimum.Register g a m ⊕ Unit))

instance (solver : KhachiyanBinarySolver) (g a m : ℕ) : DecidableEq (Stack solver (Register g a m)) :=
  RegisterEmbedding.stackDecidableEq solver

private def withDecider {K : Type} {Γ : K → Type} {first second : DecidableEq K}
    {r : Routine Γ} {start finish : ∀ k, List (Γ k)} {time : ℕ}
    (run : @Routine.Runs K Γ first r start finish time) : @Routine.Runs K Γ second r start finish time := by
  have equal : first = second := by funext x y; exact Subsingleton.elim _ _
  exact equal ▸ run

private def read {g a m : ℕ} (s : RegisterState (Register g a m)) : RegisterState (BayesMinimum.Register g a m) :=
  ⟨fun r => s.bank (.inl r), s.held⟩

private def addBest {g a m : ℕ} : List (Instruction (Register g a m)) :=
  [⟨.add, total, .inl BayesMinimum.best, total⟩]

private noncomputable def withBest {g a m : ℕ} (group : Fin g) (first : Fin a)
    (s : RegisterState (Register g a m)) : RegisterState (Register g a m) :=
  installed view s.bank (BayesMinimum.output group first (read s))

private noncomputable def output {g a m : ℕ} (group : Fin g) (first : Fin a)
    (s : RegisterState (Register g a m)) : RegisterState (Register g a m) :=
  sequenceResult addBest (withBest group first s)

private def visitRoutine {g a m : ℕ} (solver : KhachiyanBinarySolver) (group : Fin g) (first : Fin a) :
    Routine (Alphabet solver (Register g a m)) :=
  (RoutineTapeEmbedding.routine (registerWiring solver view) (BayesMinimum.routine (m := m) solver group first)).followedBy
    (RationalRegisters.routine solver addBest)

private def visitHeight {g : ℕ} (a m : ℕ) (group : Fin g) (B : ℕ) :=
  B + BayesMinimum.width a m group B

private def visitWidth {g : ℕ} (a m : ℕ) (group : Fin g) (B : ℕ) :=
  listHeight 1 (visitHeight a m group B)

private def visitTime {g : ℕ} (solver : KhachiyanBinarySolver) (a m : ℕ) (group : Fin g) (B : ℕ) :=
  BayesMinimum.time solver a m group B + (stepBudget solver (visitWidth a m group B) + 1)

private theorem total_preserved {g a m : ℕ} (group : Fin g) (first : Fin a) (s : RegisterState (Register g a m)) :
    (withBest group first s).bank total = s.bank total :=
  installed_other view _ _ (by rintro ⟨_, ⟨⟩⟩)

private def groupValue {g a m : ℕ} (group : Fin g) (first : Fin a) (s : RegisterState (Register g a m)) : ℚ :=
  Finset.univ.inf' ⟨first, Finset.mem_univ _⟩ (fun action => ∑ j : Fin m,
    s.bank (.inl (.inl (BayesScoreRegisters.mass (group, j)))) *
      s.bank (.inl (.inl (BayesScoreRegisters.distortion (j, action)))))

private theorem visit_exact {g a m : ℕ} (group : Fin g) (first : Fin a) (s : RegisterState (Register g a m)) :
    (output group first s).bank total = s.bank total + groupValue group first s := by
  rw [output, sequenceResult_bank]
  change (⟨.add, total, .inl BayesMinimum.best, total⟩ : Instruction (Register g a m)).execute
    (withBest group first s).bank total = _
  rw [Instruction.execute_destination]
  change (withBest group first s).bank total + (withBest group first s).bank (view BayesMinimum.best) = _
  rw [total_preserved, withBest, installed_at]
  exact congrArg (fun q => s.bank total + q) (BayesMinimum.value group first (read s))

private theorem visit_preserves {g a m : ℕ} (group : Fin g) (first : Fin a) (s : RegisterState (Register g a m))
    (r : (Fin g × Fin m) ⊕ (Fin m × Fin a)) :
    (output group first s).bank (.inl (.inl (.inl r))) = s.bank (.inl (.inl (.inl r))) := by
  rw [output, sequenceResult_bank]
  change (⟨.add, total, .inl BayesMinimum.best, total⟩ : Instruction (Register g a m)).execute
    (withBest group first s).bank (.inl (.inl (.inl r))) = _
  rw [Instruction.execute_other _ _ Sum.inl_ne_inr]
  change (installed view s.bank _).bank (view (.inl (.inl r))) = _
  rw [installed_at]
  exact BayesMinimum.preserve_input group first (read s) r

private noncomputable def visitInTime {g a m B : ℕ} (solver : KhachiyanBinarySolver) (group : Fin g) (first : Fin a)
    (s : RegisterState (Register g a m)) (fit : BankFits B s) :
    (visitRoutine solver group first).Runs (memory solver s) (memory solver (output group first s))
      (visitTime solver a m group B) × PLift (BankFits (visitWidth a m group B) (output group first s)) := by
  have hRead : BankFits B (read s) := ⟨fun r => fit.values (.inl r), fit.held⟩
  have minimum := BayesMinimum.inTime solver group first (read s) hRead
  have liftMinimum := registerRunFromInTime solver view (BayesMinimum.routine solver group first) s
    minimum.run (fun _ => rfl) rfl
  have nextFits : BankFits (visitHeight a m group B) (withBest group first s) := by
    have localFits := minimum.fits.mono (Nat.le_add_left (BayesMinimum.width a m group B) B)
    refine ⟨?_, localFits.held⟩
    rintro (r | ⟨⟩)
    · change BernsteinRatHeight ((installed view s.bank _).bank (view r)) _
      rw [installed_at]
      exact localFits.values r
    · rw [total_preserved]
      exact (fit.values total).mono (Nat.le_add_right _ _)
  have add := fixedListInTime solver addBest (withBest group first s) nextFits
  have bound := (fixedList_bounds addBest (withBest group first s) nextFits).2
  have stepLength : (addBest (g := g) (a := a) (m := m)).length = 1 := rfl
  have hRun := Routine.followedByInTime _ _ liftMinimum add
  have liftedRun := withDecider (second := inferInstanceAs (DecidableEq (Stack solver (Register g a m)))) hRun
  exact ⟨by simpa only [visitRoutine, output, withBest, visitTime, visitWidth, stepLength, Nat.one_mul] using liftedRun,
    ⟨by simpa only [visitWidth, output, stepLength] using bound⟩⟩

def routine {g a m : ℕ} (solver : KhachiyanBinarySolver) (groups : List (Fin g)) (first : Fin a) :
    Routine (Alphabet solver (Register g a m)) :=
  Routine.sequence (fun group => visitRoutine solver group first) groups

noncomputable def result {g a m : ℕ} (groups : List (Fin g)) (first : Fin a) (s : RegisterState (Register g a m)) :
    RegisterState (Register g a m) := groups.foldl (fun state group => output group first state) s

/-- The complete pure Bayes loop leaves every input mass and distortion word unchanged. -/
theorem result_preserves_source {g a m : ℕ} (groups : List (Fin g)) (first : Fin a)
    (s : RegisterState (Register g a m)) (r : (Fin g × Fin m) ⊕ (Fin m × Fin a)) :
    (result groups first s).bank (.inl (.inl (.inl r))) = s.bank (.inl (.inl (.inl r))) := by
  induction groups generalizing s with
  | nil => rfl
  | cons group rest ih => exact (ih (output group first s)).trans (visit_preserves group first s r)

def cost {g : ℕ} (solver : KhachiyanBinarySolver) (a m : ℕ) : List (Fin g) → ℕ → ℕ × ℕ
  | [], B => (1, B)
  | group :: rest, B =>
    let tail := cost solver a m rest (visitWidth a m group B)
    (visitTime solver a m group B + tail.1, tail.2)

structure Execution {g a m : ℕ} (solver : KhachiyanBinarySolver) (groups : List (Fin g)) (first : Fin a)
    (s : RegisterState (Register g a m)) (B : ℕ) where
  run : (routine solver groups first).Runs (memory solver s) (memory solver (result groups first s))
    (cost solver a m groups B).1
  fits : BankFits (cost solver a m groups B).2 (result groups first s)
  value : (result groups first s).bank total = s.bank total + (groups.map (fun group => groupValue group first s)).sum
  source : ∀ r : (Fin g × Fin m) ⊕ (Fin m × Fin a),
    (result groups first s).bank (.inl (.inl (.inl r))) = s.bank (.inl (.inl (.inl r)))

noncomputable def inTime {g a m B : ℕ} (solver : KhachiyanBinarySolver)
    (groups : List (Fin g)) (first : Fin a) (s : RegisterState (Register g a m)) (fit : BankFits B s) :
    Execution solver groups first s B := by
  induction groups generalizing s B with
  | nil => exact ⟨Routine.idleInTime _, fit, (add_zero _).symm, fun _ => rfl⟩
  | cons group rest ih =>
    let next := output group first s
    have visit := visitInTime solver group first s fit
    have tail := ih next visit.2.down
    refine ⟨Routine.followedByInTime _ _ visit.1 tail.run, tail.fits, ?_, ?_⟩
    · change (result rest first next).bank total = _
      rw [tail.value, visit_exact group first s, List.map_cons, List.sum_cons, add_assoc]
      have same (p : Fin g) : groupValue p first next = groupValue p first s := by
        simp only [groupValue, next, BayesScoreRegisters.mass, BayesScoreRegisters.distortion, visit_preserves]
      simp only [same]
    · intro r
      exact (tail.source r).trans (visit_preserves group first s r)

theorem exact_loss_left {k l : ℕ} [Nonempty (Fin k)] (solver : KhachiyanBinarySolver)
    (first : Fin k) (s : RegisterState (Register l k k)) (w : Fin k → Fin l → ℚ) (d : Fin k → Fin k → ℚ) {B : ℕ}
    (hMass : ∀ i j, s.bank (.inl (.inl (BayesScoreRegisters.mass (j, i)))) = w i j)
    (hDist : ∀ i j, s.bank (.inl (.inl (BayesScoreRegisters.distortion (i, j)))) = d i j)
    (zero : s.bank total = 0) (run : Execution solver (List.finRange l) first s B) :
    (result (List.finRange l) first s).bank total = rationalBayesLoss1 w d := by
  simp [run.value, zero, groupValue, hMass, hDist, ← List.ofFn_eq_map, List.sum_ofFn, rationalBayesLoss1]

theorem exact_loss_right {k l : ℕ} [Nonempty (Fin l)] (solver : KhachiyanBinarySolver)
    (first : Fin l) (s : RegisterState (Register k l l)) (w : Fin k → Fin l → ℚ) (d : Fin l → Fin l → ℚ) {B : ℕ}
    (hMass : ∀ i j, s.bank (.inl (.inl (BayesScoreRegisters.mass (i, j)))) = w i j)
    (hDist : ∀ i j, s.bank (.inl (.inl (BayesScoreRegisters.distortion (i, j)))) = d i j)
    (zero : s.bank total = 0) (run : Execution solver (List.finRange k) first s B) :
    (result (List.finRange k) first s).bank total = rationalBayesLoss2 w d := by
  simp [run.value, zero, groupValue, hMass, hDist, ← List.ofFn_eq_map, List.sum_ofFn, rationalBayesLoss2]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesLoss
