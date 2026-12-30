import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBayesScoreStore

/-! # Collect exact scores of all reconstruction choices -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesScoreStore

open scoped BigOperators

noncomputable def collect {g a m : ℕ} (group : Fin g) (actions : List (Fin a)) (s : RegisterState (Register g a m)) :
    RegisterState (Register g a m) := actions.foldl (fun b action => output (group, action) b) s

def collectWidth {g a : ℕ} (m : ℕ) (group : Fin g) : List (Fin a) → ℕ → ℕ
  | [], B => B
  | action :: rest, B => collectWidth m group rest (width m (group, action) B)

def collectTime {g a : ℕ} (solver : KhachiyanBinarySolver) (m : ℕ) (group : Fin g) : List (Fin a) → ℕ → ℕ
  | [], _ => 1
  | action :: rest, B => time solver m (group, action) B + collectTime solver m group rest (width m (group, action) B)

structure Collection {g a m : ℕ} (solver : KhachiyanBinarySolver) (group : Fin g) (actions : List (Fin a))
    (s : RegisterState (Register g a m)) (B : ℕ) where
  run : (Routine.sequence (fun action => routine solver (group, action)) actions).Runs
    (memory solver s) (memory solver (collect group actions s)) (collectTime solver m group actions B)
  fits : BankFits (collectWidth m group actions B) (collect group actions s)

noncomputable def collectInTime {g a m B : ℕ} (solver : KhachiyanBinarySolver) (group : Fin g)
    (actions : List (Fin a)) (s : RegisterState (Register g a m)) (height : BankFits B s) : Collection solver group actions s B := by
  induction actions generalizing s B with
  | nil => exact ⟨Routine.idleInTime _, height⟩
  | cons action rest ih =>
    have first := inTime solver (group, action) s height
    have tail := ih _ first.fits
    exact ⟨Routine.followedByInTime _ _ first.run tail.run, tail.fits⟩

theorem collect_exact {g a m : ℕ} (group : Fin g) (actions : List (Fin a)) (s : RegisterState (Register g a m))
    (action : Fin a) :
    (collect group actions s).bank (scoreSlot action) = if action ∈ actions then
      ∑ i : Fin m, s.bank (.inl (BayesScoreRegisters.mass (group, i))) *
        s.bank (.inl (BayesScoreRegisters.distortion (i, action))) else s.bank (scoreSlot action) := by
  induction actions generalizing s with
  | nil => simp [collect]
  | cons current rest ih =>
    let u := output (group, current) s
    change (collect group rest u).bank (scoreSlot action) = _
    rw [ih]
    by_cases already : action ∈ rest
    · simp [already, u, BayesScoreRegisters.mass, BayesScoreRegisters.distortion, inputs_preserved]
    · by_cases same : action = current
      · subst action
        simpa [already] using score_exact (group, current) s
      · have other : (Sum.inl action : Fin a ⊕ Bool) ≠ .inl current := fun e => same (Sum.inl.inj e)
        simpa [already, same] using extra_preserved (group, current) s (.inl action) other

theorem collect_input_preserved {g a m : ℕ} (group : Fin g) (actions : List (Fin a)) (s : RegisterState (Register g a m))
    (r : (Fin g × Fin m) ⊕ (Fin m × Fin a)) : (collect group actions s).bank (.inl (.inl r)) = s.bank (.inl (.inl r)) := by
  induction actions generalizing s with
  | nil => rfl
  | cons action rest ih =>
    change (collect group rest (output (group, action) s)).bank (.inl (.inl r)) = _
    exact (ih (output (group, action) s)).trans (inputs_preserved (group, action) s r)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BayesScoreStore
