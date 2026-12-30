import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSelection

/-! # Read the cap for the zero-face thresholds from the original source scalars -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerFaceCap

open RationalRegisters TimedTransducer

variable {R : Type} [DecidableEq R]

private def usePositive (solver : KhachiyanBinarySolver) {source cap : R} (h : source ≠ cap) :
    Routine (Alphabet solver R) :=
  PositiveGuard.routine (copyRoutine (registerCopyLayout solver source cap h)) (slot source) (Equiv.refl Bool)

private def usedPositive (source cap : R) (s : RegisterState R) : RegisterState R :=
  if 0 < s.bank source then replaceRegister s source cap else s

private def usePositiveInTime (solver : KhachiyanBinarySolver) {source cap : R} (h : source ≠ cap)
    (s : RegisterState R) :
    (usePositive solver h).Runs (memory solver s) (memory solver (usedPositive source cap s))
      ((encodeRational (s.bank cap)).length + 2 * (encodeRational (s.bank source)).length + 6) := by
  have hWord : memory solver s (slot (solver := solver) source) =
      (encodeRational (s.bank source)).map (Equiv.refl Bool).symm := by simp
  have run := PositiveGuard.inTime (copyRoutine (registerCopyLayout solver source cap h))
    (slot (solver := solver) source) (Equiv.refl Bool) hWord (fun _ => registerCopyInTime solver h s)
  rw [usedPositive, apply_ite (memory solver)]
  exact enlargeTime run (by omega)

/-- Initialize with the distortion minimum, then use each positive original
threshold in priority order. The first threshold has priority when both are positive. -/
def capState (dmin first second cap : R) (s : RegisterState R) : RegisterState R :=
  usedPositive first cap (usedPositive second cap (replaceRegister s dmin cap))

theorem capState_exact (dmin first second cap : R) (s : RegisterState R) (I : RationalTwoWayInput)
    (hFirst : first ≠ cap) (hSecond : second ≠ cap) (hD₁ : s.bank first = I.D.1) (hD₂ : s.bank second = I.D.2)
    (hMin : s.bank dmin = I.dmin) (hValid₁ : 0 ≤ I.D.1) (hValid₂ : 0 ≤ I.D.2) :
    (capState dmin first second cap s).bank cap = I.relaxationCap := by
  have hPos₁ : 0 < I.D.1 ↔ I.D.1 ≠ 0 := ⟨ne_of_gt, fun h => lt_of_le_of_ne hValid₁ h.symm⟩
  have hPos₂ : 0 < I.D.2 ↔ I.D.2 ≠ 0 := ⟨ne_of_gt, fun h => lt_of_le_of_ne hValid₂ h.symm⟩
  by_cases h₁ : I.D.1 = 0 <;> by_cases h₂ : I.D.2 = 0 <;>
    simp [capState, usedPositive, replaceRegister, Function.update, hFirst, hSecond,
      hD₁, hD₂, hMin, h₁, h₂, RationalTwoWayInput.relaxationCap, hPos₁, hPos₂]

/-- All three transfers preserve the original source slots and update only the cap register. -/
def capInTime (solver : KhachiyanBinarySolver) {dmin first second cap : R} (s : RegisterState R)
    (hMin : dmin ≠ cap) (hFirst : first ≠ cap) (hSecond : second ≠ cap) :
    let start := replaceRegister s dmin cap
    let next := usedPositive second cap start
    ((copyRoutine (registerCopyLayout solver dmin cap hMin)).followedBy
      ((usePositive solver hSecond).followedBy (usePositive solver hFirst))).Runs (memory solver s)
      (memory solver (capState dmin first second cap s))
      (((encodeRational (s.bank cap)).length + 2 * (encodeRational (s.bank dmin)).length + 3) +
        (((encodeRational (start.bank cap)).length + 2 * (encodeRational (start.bank second)).length + 6) +
          ((encodeRational (next.bank cap)).length + 2 * (encodeRational (next.bank first)).length + 6))) := by
  exact Routine.followedByInTime _ _ (registerCopyInTime solver hMin s)
    (Routine.followedByInTime _ _ (usePositiveInTime solver hSecond _) (usePositiveInTime solver hFirst _))

theorem capState_other (dmin first second cap : R) (s : RegisterState R) {f : R} (hf : f ≠ cap) :
    (capState dmin first second cap s).bank f = s.bank f := by
  have copied (source : R) (v : RegisterState R) : (replaceRegister v source cap).bank f = v.bank f :=
    Function.update_of_ne hf _ _
  have optional (source : R) (v : RegisterState R) : (usedPositive source cap v).bank f = v.bank f := by
    unfold usedPositive
    split
    · exact copied source v
    · rfl
  exact (optional first _).trans ((optional second _).trans (copied dmin s))

private theorem copy_fits (source cap : R) (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    BankFits B (replaceRegister s source cap) := by
  refine ⟨?_, h.held⟩
  intro f
  by_cases hf : f = cap
  · subst f
    simpa [replaceRegister] using h.values source
  · simpa only [replaceRegister, Function.update_of_ne hf] using h.values f

private theorem optional_fits (source cap : R) (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    BankFits B (usedPositive source cap s) := by
  unfold usedPositive
  split
  · exact copy_fits source cap s h
  · exact h

theorem capState_fits (dmin first second cap : R) (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    BankFits B (capState dmin first second cap s) :=
  optional_fits first cap _ (optional_fits second cap _ (copy_fits dmin cap s h))

def capRoutine (solver : KhachiyanBinarySolver) {dmin first second cap : R}
    (hMin : dmin ≠ cap) (hFirst : first ≠ cap) (hSecond : second ≠ cap) : Routine (Alphabet solver R) :=
  (copyRoutine (registerCopyLayout solver dmin cap hMin)).followedBy
    ((usePositive solver hSecond).followedBy (usePositive solver hFirst))

/-- The chosen cap is always one of three canonical source words. -/
def capInTimeWithBounds (solver : KhachiyanBinarySolver) {dmin first second cap : R} (s : RegisterState R)
    (hMin : dmin ≠ cap) (hFirst : first ≠ cap) (hSecond : second ≠ cap) {B : ℕ} (h : BankFits B s) :
    let time := 3 * (4 * B + 7) + 6
    (capRoutine solver hMin hFirst hSecond).Runs (memory solver s)
      (memory solver (capState dmin first second cap s)) (3 * time) := by
  let start := replaceRegister s dmin cap
  let next := usedPositive second cap start
  have hStart := copy_fits dmin cap s h
  have hNext := optional_fits second cap start hStart
  have len {q : ℚ} (hq : BernsteinRatHeight q B) : (encodeRational q).length ≤ 4 * B + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using hq.bitLength_le
  have h1 := len (h.values cap)
  have h2 := len (h.values dmin)
  have h3 := len (hStart.values cap)
  have h4 := len (hStart.values second)
  have h5 := len (hNext.values cap)
  have h6 := len (hNext.values first)
  change (encodeRational ((usedPositive second cap (replaceRegister s dmin cap)).bank cap)).length ≤ 4 * B + 7 at h5
  change (encodeRational ((usedPositive second cap (replaceRegister s dmin cap)).bank first)).length ≤ 4 * B + 7 at h6
  exact enlargeTime (capInTime solver s hMin hFirst hSecond) (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerFaceCap
