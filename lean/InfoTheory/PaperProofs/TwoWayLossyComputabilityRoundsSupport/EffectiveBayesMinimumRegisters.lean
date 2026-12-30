import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBayesScoreCollection
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRegisterMinimumSweep

/-! # Compute one exact Bayes minimum from the source and distortion registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesMinimum

open StateTransition TimedTransducer SolverResultTransfer

abbrev Register (g a m : ℕ) := BayesScoreStore.Register g a m

abbrev best {g a m : ℕ} : Register g a m := .inr (.inr false)
abbrev scratch {g a m : ℕ} : Register g a m := .inr (.inr true)

private theorem separate {g a m : ℕ} : (scratch : Register g a m) ≠ best :=
  fun h => Bool.noConfusion (Sum.inr.inj (Sum.inr.inj h))

private def candidate {g a m : ℕ} (action : Fin a) :
    RegisterMinimum.Candidate (best : Register g a m) scratch :=
  ⟨BayesScoreStore.scoreSlot action,
    fun h => Sum.inr_ne_inl (Sum.inr.inj h), fun h => Sum.inl_ne_inr (Sum.inr.inj h)⟩

private def choices (g a m : ℕ) : List (RegisterMinimum.Candidate (best : Register g a m) scratch) :=
  (List.finRange a).map candidate

private theorem slot_ne_best {g a m : ℕ} (action : Fin a) :
    (BayesScoreStore.scoreSlot action : Register g a m) ≠ best := (candidate action).2.2

private def seed {g a m : ℕ} (collected : RegisterState (Register g a m)) (first : Fin a) :
    RegisterState (Register g a m) :=
  replaceRegister collected (BayesScoreStore.scoreSlot first) best

noncomputable def output {g a m : ℕ} (group : Fin g) (first : Fin a) (s : RegisterState (Register g a m)) :
    RegisterState (Register g a m) :=
  RegisterMinimum.sweep separate (choices g a m)
    (seed (BayesScoreStore.collect group (List.finRange a) s) first)

def routine {g a m : ℕ} (solver : KhachiyanBinarySolver) (group : Fin g) (first : Fin a) :
    Routine (Alphabet solver (Register g a m)) :=
  let collect := Routine.sequence (fun action => BayesScoreStore.routine (m := m) solver (group, action))
    (List.finRange a)
  let copy := copyRoutine (registerCopyLayout solver (BayesScoreStore.scoreSlot first) best (slot_ne_best first))
  let sweep := Routine.sequence (fun c : RegisterMinimum.Candidate (best : Register g a m) scratch =>
    RegisterMinimum.routine solver (RegisterMinimum.visit separate c)) (choices g a m)
  collect.followedBy (copy.followedBy sweep)

def width {g : ℕ} (a m : ℕ) (group : Fin g) (B : ℕ) : ℕ :=
  RegisterMinimum.sweepWidth a (BayesScoreStore.collectWidth m group (List.finRange a) B)

def time {g : ℕ} (solver : KhachiyanBinarySolver) (a m : ℕ) (group : Fin g) (B : ℕ) : ℕ :=
  let H := BayesScoreStore.collectWidth m group (List.finRange a) B
  BayesScoreStore.collectTime solver m group (List.finRange a) B +
    ((12 * H + 24) + RegisterMinimum.sweepTime solver a H)

structure Execution {g a m : ℕ} (solver : KhachiyanBinarySolver) (group : Fin g) (first : Fin a)
    (s : RegisterState (Register g a m)) (B : ℕ) where
  run : (routine solver group first).Runs (memory solver s) (memory solver (output group first s))
    (time solver a m group B)
  fits : BankFits (width a m group B) (output group first s)

noncomputable def inTime {g a m B : ℕ} (solver : KhachiyanBinarySolver) (group : Fin g) (first : Fin a)
    (s : RegisterState (Register g a m)) (height : BankFits B s) : Execution solver group first s B := by
  let collected := BayesScoreStore.collect group (List.finRange a) s
  let H := BayesScoreStore.collectWidth m group (List.finRange a) B
  let score := BayesScoreStore.scoreSlot (g := g) (m := m) first
  have firstRun := BayesScoreStore.collectInTime solver group (List.finRange a) s height
  have bank : BankFits H collected := firstRun.fits
  have copy := registerCopyInTime solver (source := score) (destination := best) (slot_ne_best first) collected
  have wordWidth (r : Register g a m) : (encodeRational (collected.bank r)).length ≤ 4 * H + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using (bank.values r).bitLength_le
  have copyBound : (encodeRational (collected.bank best)).length +
      2 * (encodeRational (collected.bank score)).length + 3 ≤ 12 * H + 24 := by
    have old := wordWidth best
    have new := wordWidth score
    omega
  have seedFits : BankFits H (seed collected first) := by
    refine ⟨?_, bank.held⟩
    intro r
    by_cases h : r = best
    · subst r
      simpa [seed, replaceRegister, score] using bank.values score
    · simpa [seed, replaceRegister, Function.update_of_ne h] using bank.values r
  have last := RegisterMinimum.sweepInTime solver separate (choices g a m) (seed collected first) seedFits
  have count : (choices g a m).length = a := by simp [choices]
  have run := Routine.followedByInTime _ _ firstRun.run
    (Routine.followedByInTime _ _ (enlargeTime copy copyBound) last.run)
  exact ⟨by simpa only [routine, time, count, output, H, score, collected] using run, by
    simpa only [width, count, output, H, collected] using last.fits⟩

private theorem le_fold_min (q z : ℚ) (xs : List ℚ) :
    q ≤ xs.foldl min z ↔ q ≤ z ∧ ∀ u ∈ xs, q ≤ u := by
  induction xs generalizing z with
  | nil => simp
  | cons u xs ih =>
    rw [List.foldl_cons, ih, le_min_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

private theorem min_finRange {a : ℕ} (first : Fin a) (f : Fin a → ℚ) :
    ((List.finRange a).map f).foldl min (f first) =
      Finset.univ.inf' ⟨first, Finset.mem_univ _⟩ f := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    exact ((le_fold_min _ _ _).mp le_rfl).2 (f i) (List.mem_map.mpr ⟨i, by simp, rfl⟩)
  · apply (le_fold_min _ _ _).mpr
    refine ⟨Finset.inf'_le _ (Finset.mem_univ first), ?_⟩
    intro q h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact Finset.inf'_le _ (Finset.mem_univ i)

theorem value {g a m : ℕ} (group : Fin g) (first : Fin a) (s : RegisterState (Register g a m)) :
    (output group first s).bank best = Finset.univ.inf' ⟨first, Finset.mem_univ _⟩
      (fun action => ∑ i : Fin m, s.bank (.inl (BayesScoreRegisters.mass (group, i))) *
        s.bank (.inl (BayesScoreRegisters.distortion (i, action)))) := by
  let c := BayesScoreStore.collect group (List.finRange a) s
  have exactScore (action : Fin a) := BayesScoreStore.collect_exact group (List.finRange a) s action
  have stored (action : Fin a) :
      (seed c first).bank (candidate action).val =
        ∑ i : Fin m, s.bank (.inl (BayesScoreRegisters.mass (group, i))) *
          s.bank (.inl (BayesScoreRegisters.distortion (i, action))) := by
    simpa [seed, replaceRegister, Function.update_of_ne (slot_ne_best action), candidate, c] using exactScore action
  have seedExact :
      (seed c first).bank best =
        ∑ i : Fin m, s.bank (.inl (BayesScoreRegisters.mass (group, i))) *
          s.bank (.inl (BayesScoreRegisters.distortion (i, first))) := by
    simpa [seed, replaceRegister, c] using exactScore first
  rw [output, RegisterMinimum.sweep_exact]
  change ((choices g a m).map fun action => (seed c first).bank action.val).foldl min
    ((seed c first).bank best) = _
  rw [seedExact]
  simp only [choices, List.map_map, Function.comp_def, stored]
  exact min_finRange first (fun action => ∑ i : Fin m, s.bank (.inl (BayesScoreRegisters.mass (group, i))) *
    s.bank (.inl (BayesScoreRegisters.distortion (i, action))))

theorem preserve_input {g a m : ℕ} (group : Fin g) (first : Fin a) (s : RegisterState (Register g a m))
    (r : (Fin g × Fin m) ⊕ (Fin m × Fin a)) : (output group first s).bank (.inl (.inl r)) = s.bank (.inl (.inl r)) := by
  rw [output, RegisterMinimum.sweep_preserves separate _ _ _ Sum.inl_ne_inr Sum.inl_ne_inr]
  simpa [seed, replaceRegister, Function.update_of_ne Sum.inl_ne_inr] using
    BayesScoreStore.collect_input_preserved group (List.finRange a) s r

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesMinimum
