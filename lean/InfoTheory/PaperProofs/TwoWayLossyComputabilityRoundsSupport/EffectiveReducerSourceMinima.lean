import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMinimumFinish
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Time both positive-minimum scans on the original canonical source tables -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerPositiveMinimum

open RationalRegisters TimedTransducer ReducerThresholdTargets

variable {R : Type} [DecidableEq R] [Fintype R]

/-- Source-table entry lists specify only read-only register locations. Both
scans share a difference scratch field and use separate accumulators. -/
structure MinimaLayout (R : Type) where
  pMin : R
  dMin : R
  difference : R
  one : R
  first : R
  second : R
  probabilities : List (Source pMin difference)
  dOne : List (Source dMin difference)
  dTwo : List (Source dMin difference)
  pDiff : pMin ≠ difference
  dDiff : dMin ≠ difference
  oneProb : one ≠ pMin
  oneDist : one ≠ dMin
  oneDiff : one ≠ difference

private def afterSource (r : MinimaLayout R) (s : RegisterState R) : RegisterState R :=
  completed r.one r.pMin (scanState r.probabilities s)

private def afterActive (r : MinimaLayout R) (s : RegisterState R) : RegisterState R :=
  activeScanState r.second r.dTwo (activeScanState r.first r.dOne (afterSource r s))

def minimaResult (r : MinimaLayout R) (s : RegisterState R) : RegisterState R :=
  completed r.one r.dMin (afterActive r s)

def minimaRoutine (solver : KhachiyanBinarySolver) (r : MinimaLayout R) : Routine (Alphabet solver R) :=
  (scanRoutine solver r.probabilities).followedBy
    ((replacementRoutine solver r.oneProb).followedBy
      (((activeScanRoutine solver r.first r.dOne).followedBy (activeScanRoutine solver r.second r.dTwo)).followedBy
        (replacementRoutine solver r.oneDist)))

private def FitsMinima (B : ℕ) (difference : R) (s : RegisterState R) : Prop :=
  (∀ i, i ≠ difference → BernsteinRatHeight (s.bank i) B) ∧
    BernsteinRatHeight (s.bank difference) (2 * B + 1) ∧
    ∀ side, (s.held side).length ≤ 4 * B + 7

omit [Fintype R] in
private theorem completed_fits {B : ℕ} {one best difference : R}
    (hOne : one ≠ difference) (hBest : best ≠ difference) (s : RegisterState R)
    (h : FitsMinima B difference s) : FitsMinima B difference (completed one best s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    by_cases hEq : f = best
    · subst f
      rw [completed, replaceZero_target]
      split <;> first | exact h.1 one hOne | exact h.1 best hBest
    · rw [completed, replaceZero_other _ _ _ _ hEq]
      exact h.1 f hf
  · rw [completed, replaceZero_other _ _ _ _ hBest.symm]
    exact h.2.1
  · intro side
    unfold completed replaceZero
    split <;> exact h.2.2 side

private def minimumVisitBudget (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  let W := 2 * B + 1
  stepBudget solver W + 2 * (3 * (4 * W + 7) + 6) + 3

def minimaTime (solver : KhachiyanBinarySolver) (r : MinimaLayout R) (B : ℕ) : ℕ :=
  let visit := minimumVisitBudget solver B
  let finish := 3 * (4 * B + 7) + 6
  (r.probabilities.length * visit + 1) +
    (finish + (((r.dOne.length * visit + 1) + 3) + ((r.dTwo.length * visit + 1) + 3) + finish))

private theorem wordLength_le {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    (encodeRational q).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using h.bitLength_le

/-- The scans' common width does not grow with the number of input entries. -/
def minimaInTime (solver : KhachiyanBinarySolver) (r : MinimaLayout R) (s : RegisterState R)
    {B : ℕ} (fit : BankFits B s) :
    (minimaRoutine solver r).Runs (memory solver s) (memory solver (minimaResult r s)) (minimaTime solver r B) ×
    PLift (BankFits (2 * B + 1) (minimaResult r s)) := by
  let p := scanState r.probabilities s
  let d := afterActive r s
  let pFit : FitsMinima B r.difference p :=
    scanState_bounds r.pDiff r.probabilities s (fun f _ => fit.values f)
      ((fit.values r.difference).mono (by omega)) fit.held
  let nextFit := completed_fits r.oneDiff r.pDiff p pFit
  let dFit : FitsMinima B r.difference d :=
    activeDistortions_bounds r.first r.second r.dDiff r.dOne r.dTwo (afterSource r s)
      nextFit.1 nextFit.2.1 nextFit.2.2
  let endFit := completed_fits r.oneDiff r.dDiff d dFit
  have runP := scanInTime solver r.pDiff r.probabilities s (fun f _ => fit.values f)
    ((fit.values r.difference).mono (by omega)) fit.held
  have runD := activeDistortionsInTime solver r.first r.second r.dDiff r.dOne r.dTwo (afterSource r s)
    nextFit.1 nextFit.2.1 nextFit.2.2
  have hCompleteP := completeInTime solver r.oneProb p
  have hCompleteD := completeInTime solver r.oneDist d
  have firstBound : (encodeRational (p.bank r.pMin)).length + 2 * (encodeRational (p.bank r.one)).length + 6 ≤
      3 * (4 * B + 7) + 6 := by
    have hp := wordLength_le (pFit.1 r.pMin r.pDiff)
    have ho := wordLength_le (pFit.1 r.one r.oneDiff)
    omega
  have lastBound : (encodeRational (d.bank r.dMin)).length + 2 * (encodeRational (d.bank r.one)).length + 6 ≤
      3 * (4 * B + 7) + 6 := by
    have hd := wordLength_le (dFit.1 r.dMin r.dDiff)
    have ho := wordLength_le (dFit.1 r.one r.oneDiff)
    omega
  refine ⟨Routine.followedByInTime _ _ runP
    (Routine.followedByInTime _ _ (enlargeTime hCompleteP firstBound)
      (Routine.followedByInTime _ _ runD (enlargeTime hCompleteD lastBound))), ⟨⟨?_, ?_⟩⟩⟩
  · intro f
    by_cases hf : f = r.difference
    · subst f
      exact endFit.2.1
    · exact (endFit.1 f hf).mono (by omega)
  · intro side
    exact (endFit.2.2 side).trans (by omega)

/-- The scan inputs are the original probability and distortion entries in
the encoder's table order, with canonical zero sentinels and one. -/
structure LoadedMinima (r : MinimaLayout R) (s : RegisterState R) (I : RationalTwoWayInput) : Prop where
  oneWord : s.bank r.one = 1
  pZero : s.bank r.pMin = 0
  dZero : s.bank r.dMin = 0
  firstWord : s.bank r.first = I.D.1
  secondWord : s.bank r.second = I.D.2
  probTable : r.probabilities.map (fun f => s.bank f.val) = rationalTableEntries (fun x y => I.p (x, y))
  oneTable : r.dOne.map (fun f => s.bank f.val) = rationalTableEntries I.d₁
  twoTable : r.dTwo.map (fun f => s.bank f.val) = rationalTableEntries I.d₂
  separateMinima : r.pMin ≠ r.dMin
  firstStable : r.first ≠ r.pMin ∧ r.first ≠ r.difference
  secondStable : r.second ≠ r.pMin ∧ r.second ≠ r.dMin ∧ r.second ≠ r.difference
  oneTableStable : ∀ f ∈ r.dOne, f.val ≠ r.pMin
  twoTableStable : ∀ f ∈ r.dTwo, f.val ≠ r.pMin

omit [Fintype R] in
private theorem afterSource_other (r : MinimaLayout R) (s : RegisterState R) {f : R}
    (hP : f ≠ r.pMin) (hD : f ≠ r.difference) : (afterSource r s).bank f = s.bank f :=
  (replaceZero_other _ _ _ _ hP).trans (scanState_other hP hD r.probabilities s)

omit [Fintype R] in
theorem minima_exact (r : MinimaLayout R) (s : RegisterState R) (I : RationalTwoWayInput)
    (loaded : LoadedMinima r s I) :
    (minimaResult r s).bank r.pMin = I.pmin ∧ (minimaResult r s).bank r.dMin = I.dmin := by
  let p := afterSource r s
  have hp : p.bank r.pMin = I.pmin := by
    unfold RationalTwoWayInput.pmin
    rw [← loaded.probTable]
    exact completedSource_exact r.oneProb r.oneDiff r.pDiff r.probabilities s loaded.oneWord loaded.pZero
  have hFirst := (afterSource_other r s loaded.firstStable.1 loaded.firstStable.2).trans loaded.firstWord
  have hSecond := (afterSource_other r s loaded.secondStable.1 loaded.secondStable.2.2).trans loaded.secondWord
  have hOne := (afterSource_other r s r.oneProb r.oneDiff).trans loaded.oneWord
  have hZero := (afterSource_other r s loaded.separateMinima.symm r.dDiff).trans loaded.dZero
  have hLeft : r.dOne.map (fun f => p.bank f.val) = rationalTableEntries I.d₁ :=
    (List.map_congr_left (fun f hf => afterSource_other r s (loaded.oneTableStable f hf) f.property.2)).trans loaded.oneTable
  have hRight : r.dTwo.map (fun f => p.bank f.val) = rationalTableEntries I.d₂ :=
    (List.map_congr_left (fun f hf => afterSource_other r s (loaded.twoTableStable f hf) f.property.2)).trans loaded.twoTable
  constructor
  · unfold minimaResult completed
    rw [replaceZero_other _ _ _ _ loaded.separateMinima]
    unfold afterActive
    rw [activeDistortions_state r.first r.second r.dOne r.dTwo p loaded.secondStable.2.1 loaded.secondStable.2.2,
      scanState_other loaded.separateMinima r.pDiff]
    exact hp
  · have h := completedDistortions_exact r.first r.second r.dOne r.dTwo p r.oneDist r.oneDiff r.dDiff
      loaded.secondStable.2.1 loaded.secondStable.2.2 hOne hZero
    change (completed r.one r.dMin (activeScanState r.second r.dTwo (activeScanState r.first r.dOne p))).bank r.dMin = _
    rw [h, hFirst, hSecond]
    by_cases h1 : I.D.1 = 0 <;> by_cases h2 : I.D.2 = 0 <;>
      simp [RationalTwoWayInput.dmin, RationalTwoWayInput.activeDistortions, List.map_append, h1, h2, hLeft, hRight]

omit [Fintype R] in
theorem minimaResult_other (r : MinimaLayout R) (s : RegisterState R) {f : R}
    (hP : f ≠ r.pMin) (hD : f ≠ r.dMin) (hScratch : f ≠ r.difference) :
    (minimaResult r s).bank f = s.bank f := by
  have step (target : R) (entries : List (Source r.dMin r.difference)) (v : RegisterState R) :
      (activeScanState target entries v).bank f = v.bank f := by
    unfold activeScanState
    split
    · exact scanState_other hD hScratch entries v
    · rfl
  exact (replaceZero_other _ _ _ _ hD).trans
    ((step r.second r.dTwo _).trans ((step r.first r.dOne _).trans (afterSource_other r s hP hScratch)))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerPositiveMinimum
