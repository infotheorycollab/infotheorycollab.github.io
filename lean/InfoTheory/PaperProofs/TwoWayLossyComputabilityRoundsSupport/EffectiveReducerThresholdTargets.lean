import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSelection

/-! # Install the canonical effective thresholds on precisely the active zero faces -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholdTargets

open RationalRegisters TimedTransducer

variable {R : Type} [DecidableEq R]

/-- The branch reads the original threshold and copies the computed relaxation
only for the exact zero encoding. -/
def replacementRoutine (solver : KhachiyanBinarySolver) {relaxation target : R}
    (h : relaxation ≠ target) : Routine (Alphabet solver R) :=
  OrderingGuard.routine (copyRoutine (registerCopyLayout solver relaxation target h))
    (slot target) (Equiv.refl Bool) OrderingGuard.isZero

def replaceZero (s : RegisterState R) (relaxation target : R) : RegisterState R :=
  if s.bank target = 0 then replaceRegister s relaxation target else s

def replacementInTime (solver : KhachiyanBinarySolver) {relaxation target : R}
    (h : relaxation ≠ target) (s : RegisterState R) :
    (replacementRoutine solver h).Runs (memory solver s) (memory solver (replaceZero s relaxation target))
      ((encodeRational (s.bank target)).length + 2 * (encodeRational (s.bank relaxation)).length + 6) := by
  have word : memory solver s (slot (solver := solver) target) =
      (encodeRational (s.bank target)).map (Equiv.refl Bool).symm := by simp
  have run := OrderingGuard.inTime (copyRoutine (registerCopyLayout solver relaxation target h))
    (slot (solver := solver) target) (Equiv.refl Bool) OrderingGuard.isZero word (fun _ => registerCopyInTime solver h s)
  simp only [OrderingGuard.isZero_iff] at run
  rw [replaceZero, apply_ite (memory solver)]
  exact enlargeTime run (by omega)

@[simp] theorem replaceZero_target (s : RegisterState R) (relaxation target : R) :
    (replaceZero s relaxation target).bank target = if s.bank target = 0 then s.bank relaxation else s.bank target := by
  by_cases h : s.bank target = 0 <;> simp [replaceZero, replaceRegister, h]

@[simp] theorem replaceZero_other (s : RegisterState R) (relaxation target other : R) (h : other ≠ target) :
    (replaceZero s relaxation target).bank other = s.bank other := by
  by_cases hz : s.bank target = 0 <;> simp [replaceZero, replaceRegister, Function.update, hz, h]

/-- The first replacement preserves the original second target and the selected relaxation. -/
def effectiveTargetsState (s : RegisterState R) (relaxation first second : R) : RegisterState R :=
  replaceZero (replaceZero s relaxation first) relaxation second

theorem effectiveTargets_eq (s : RegisterState R) {relaxation first second : R}
    (h₁ : relaxation ≠ first) (h₁₂ : first ≠ second) :
    let out := effectiveTargetsState s relaxation first second
    (out.bank first, out.bank second) = rationalRelaxDistortion (s.bank first, s.bank second) (s.bank relaxation) := by
  dsimp only [effectiveTargetsState]
  rw [replaceZero_other _ _ _ _ h₁₂, replaceZero_target, replaceZero_target,
    replaceZero_other _ _ _ _ h₁₂.symm, replaceZero_other _ _ _ _ h₁]
  rfl

/-- The fixed candidate code may also run when no threshold is zero. The
replacement stage then leaves both targets intact, so no special machine
branch is needed around the arithmetic. -/
theorem replaceSelected_exact (I : RationalTwoWayInput) :
    rationalRelaxDistortion I.D (ReducerThresholds.selected (I.k * I.l : ℕ)
      I.pmin I.dmin I.relaxationCap I.tolerance (rationalHardZeroCount I.D)) = I.interiorBudget := by
  by_cases h₁ : I.D.1 = 0 <;> by_cases h₂ : I.D.2 = 0 <;>
    simp [rationalRelaxDistortion, RationalTwoWayInput.interiorBudget, RationalTwoWayInput.relaxationStep,
      rationalHardZeroCount, h₁, h₂, ReducerThresholds.selected_eq]

private def copyBudget (s : RegisterState R) (relaxation first second : R) : ℕ :=
  (encodeRational (s.bank first)).length + (encodeRational (s.bank second)).length +
    4 * (encodeRational (s.bank relaxation)).length + 12

/-- Both output words match the exact effective distortion thresholds. The
transition bound charges the original threshold words and the shared candidate. -/
def effectiveTargetsInTime (solver : KhachiyanBinarySolver) (s : RegisterState R)
    {relaxation first second : R} (h₁ : relaxation ≠ first) (h₂ : relaxation ≠ second) (h₁₂ : first ≠ second) :
    ((replacementRoutine solver h₁).followedBy (replacementRoutine solver h₂)).Runs (memory solver s)
      (memory solver (effectiveTargetsState s relaxation first second)) (copyBudget s relaxation first second) := by
  have a := replacementInTime solver h₁ s
  have b := replacementInTime solver h₂ (replaceZero s relaxation first)
  rw [replaceZero_other _ _ _ _ h₁₂.symm, replaceZero_other _ _ _ _ h₁] at b
  exact enlargeTime (Routine.followedByInTime _ _ a b) (by unfold copyBudget; omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholdTargets
