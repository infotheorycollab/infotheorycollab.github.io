import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterGuard

/-! # Timed canonical register selection for the effective thresholds -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open TimedTransducer SolverResultTransfer

namespace RationalRegisters

variable {R : Type} [DecidableEq R]

/-- Copy one canonical word over another, preserving all remaining registers. -/
def registerCopyLayout (solver : KhachiyanBinarySolver) (source destination : R)
    (separate : source ≠ destination) : Layout (Alphabet solver R) where
  source := slot source
  destination := slot destination
  scratch := scratch
  source_ne_destination := by simpa [slot] using separate
  source_ne_scratch := by simp [slot, scratch]
  destination_ne_scratch := by simp [slot, scratch]
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

def replaceRegister (s : RegisterState R) (source destination : R) : RegisterState R :=
  {s with bank := Function.update s.bank destination (s.bank source)}

private theorem registerCopy_tapes (solver : KhachiyanBinarySolver) {source destination : R}
    (separate : source ≠ destination) (s : RegisterState R) (q : ℚ) :
    tapes (registerCopyLayout solver source destination separate) (memory solver s)
      (encodeRational (s.bank source)) (encodeRational q) [] =
    memory solver {s with bank := Function.update s.bank destination q} := by
  change Function.update (Function.update (Function.update (storage solver s []) (slot source)
    ((encodeRational (s.bank source)).map (id : Bool → Bool))) (slot destination)
    ((encodeRational q).map (id : Bool → Bool))) scratch ([].map (id : Bool → Bool)) = _
  simp only [List.map_id]
  rw [← storage_slot solver s [] source, Function.update_eq_self, update_slot]
  exact Function.update_eq_self scratch (storage solver {s with bank := Function.update s.bank destination q} [])

def registerCopyInTime (solver : KhachiyanBinarySolver) {source destination : R}
    (separate : source ≠ destination) (s : RegisterState R) :
    (copyRoutine (registerCopyLayout solver source destination separate)).Runs (memory solver s)
      (memory solver (replaceRegister s source destination))
      ((encodeRational (s.bank destination)).length + 2 * (encodeRational (s.bank source)).length + 3) := by
  have h := copyInTime (registerCopyLayout solver source destination separate) (memory solver s)
    (encodeRational (s.bank source)) (encodeRational (s.bank destination))
  rw [registerCopy_tapes, registerCopy_tapes] at h
  simpa only [Function.update_eq_self, replaceRegister] using h

/-- A signed branch can select a stored input without recomputing the value. -/
def selectRegister (solver : KhachiyanBinarySolver) (test source destination : R)
    (separate : source ≠ destination) : Routine (Alphabet solver R) :=
  NonnegativeGuard.routine (copyRoutine (registerCopyLayout solver source destination separate))
    (slot test) (Equiv.refl Bool)

def selectRegisterInTime (solver : KhachiyanBinarySolver) (test : R) {source destination : R}
    (separate : source ≠ destination) (s : RegisterState R) :
    let selected := if 0 ≤ s.bank test then replaceRegister s source destination else s
    (selectRegister solver test source destination separate).Runs (memory solver s) (memory solver selected)
      ((encodeRational (s.bank destination)).length + 2 * (encodeRational (s.bank source)).length + 6) := by
  let body := copyRoutine (registerCopyLayout solver source destination separate)
  have word : memory solver s (slot (solver := solver) test) =
      (encodeRational (s.bank test)).map (Equiv.refl Bool).symm := by simp
  have run := NonnegativeGuard.inTime body (slot (solver := solver) test) (Equiv.refl Bool)
    word (fun _ => registerCopyInTime solver separate s)
  dsimp only
  rw [apply_ite (memory solver)]
  exact enlargeTime run (by omega)

end RationalRegisters

namespace ReducerThresholds

open RationalRegisters

/-- On the calculated bank, switch the candidate word to the cap exactly when
its signed difference says the cap is the smaller choice. -/
def selectMinimum (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  selectRegister solver .denominatorWork .cap .candidate (by decide)

def selectedState (s : RegisterState Register) : RegisterState Register :=
  if 0 ≤ s.bank .denominatorWork then replaceRegister s .cap .candidate else s

private def candidateState (K pmin dmin cap γ : ℚ) (J : ℕ) : RegisterState Register :=
  sequenceResult instructions (RegisterState.loaded (loaded K pmin dmin cap γ J))

@[simp] theorem selectedState_value (K pmin dmin cap γ : ℚ) (J : ℕ) :
    (selectedState (candidateState K pmin dmin cap γ J)).bank .candidate =
      zeroFaceRelaxation K pmin dmin cap γ J := by
  rw [← selected_eq]
  by_cases h : 0 ≤ result K pmin dmin cap γ J .denominatorWork
  · simp [selectedState, selected, candidateState, candidateBank, replaceRegister, h, not_lt_of_ge h]
  · simp [selectedState, selected, candidateState, candidateBank, h, lt_of_not_ge h]

/-- One fixed arithmetic sequence and one nondestructive signed copy select
exactly the canonical relaxation word. -/
def selectedInTime (solver : KhachiyanBinarySolver) (K pmin dmin cap γ : ℚ) (J H : ℕ)
    (hK : BernsteinRatHeight K H) (hp : BernsteinRatHeight pmin H)
    (hd : BernsteinRatHeight dmin H) (hCap : BernsteinRatHeight cap H)
    (hγ : BernsteinRatHeight γ H) (hJ : BernsteinRatHeight (J : ℚ) H) :
    let start := RegisterState.loaded (loaded K pmin dmin cap γ J)
    let candidate := candidateState K pmin dmin cap γ J
    ((routine solver instructions).followedBy (selectMinimum solver)).Runs (memory solver start)
      (memory solver (selectedState candidate))
      ((13 * stepBudget solver (8192 * (H + 4)) + 1) +
        ((encodeRational (candidate.bank .candidate)).length +
          2 * (encodeRational (candidate.bank .cap)).length + 6)) := by
  have hSelect := selectRegisterInTime solver Register.denominatorWork
    (source := Register.cap) (destination := Register.candidate)
    (by decide) (candidateState K pmin dmin cap γ J)
  exact Routine.followedByInTime _ _ (candidateInTime solver K pmin dmin cap γ J H hK hp hd hCap hγ hJ) hSelect

end ReducerThresholds
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
