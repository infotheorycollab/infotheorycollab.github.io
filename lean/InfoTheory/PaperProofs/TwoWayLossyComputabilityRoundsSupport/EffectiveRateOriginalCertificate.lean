import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyPrintedClock
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateExecution

/-! # Original-input finite-machine estimates in both printed bit-time regimes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open InfoTheory Turing
open RateReplyFromSource (ValidData)
open RationalRegisters.BernsteinFieldProgram (SourceAlphabet SourceTrack originalMachine_finiteAlphabet)
open scoped BigOperators

noncomputable def estimatorMachine (solver : KhachiyanBinarySolver) (k l : ℕ) (hk : 0 < k) (hl : 0 < l) : FinTM2 :=
  RateReplyFromSource.machine solver k l (visitRoutine solver k l ⟨0, hk⟩ ⟨0, hl⟩)

/-- Every tape of the complete estimator has a finite alphabet whenever the
cited binary LP solver has finite tape alphabets. -/
theorem estimatorMachine_finiteAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ)
    (hk : 0 < k) (hl : 0 < l) (finiteSolver : ∀ t, Finite (solver.machine.tm.Γ t))
    (t : (estimatorMachine solver k l hk hl).K) : Finite ((estimatorMachine solver k l hk hl).Γ t) := by
  have sourceFinite (j : SourceTrack solver k l) : Finite (SourceAlphabet solver k l j) :=
    originalMachine_finiteAlphabet solver k l ⟨0, hk⟩ ⟨0, hl⟩ finiteSolver j
  exact RateReplyFromSource.machineFiniteAlphabet (W := SourceTrack solver k l) (Ω := SourceAlphabet solver k l)
    solver finiteSolver sourceFinite (visitRoutine solver k l ⟨0, hk⟩ ⟨0, hl⟩) t

/-- The requested error is measured against the exact infinite-round sum rate. -/
def withinTolerance (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) (data : ValidData I) (q : ℚ) : Prop :=
  letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
  let P := probDistOfRationals I.p data.nonnegative data.mass
  |(q : ℝ) - rSumStar P (fun x y => (I.d₁ x y : ℝ)) (fun x y => (I.d₂ x y : ℝ))
    ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ)

/-- The cited operational characterization identifies the error target
used by the timed machine with the unrestricted operational sum rate. -/
theorem withinTolerance_operational (published : KaspiFixedRoundInput) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (data : ValidData I) (q : ℚ)
    (accuracy : withinTolerance I hk hl data q) :
    letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
    let P := probDistOfRationals I.p data.nonnegative data.mass
    |(q : ℝ) - published.opRSumStar P (fun x y => (I.d₁ x y : ℝ)) (fun x y => (I.d₂ x y : ℝ))
      ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ) := by
  letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
  dsimp only
  rw [published.unrestricted_eq _ _ _
    (fun x y => Rat.cast_nonneg.mpr (data.distortion₁ x y))
    (fun x y => Rat.cast_nonneg.mpr (data.distortion₂ x y)) _
    ⟨Rat.cast_nonneg.mpr data.targets.1, Rat.cast_nonneg.mpr data.targets.2⟩]
  exact accuracy

/-- The canonical output word decodes to exactly the rational estimate with
no unread suffix. -/
theorem decodeEstimatorOutput (q : ℚ) : decodeRational (encodeRational q) = some (q, []) := by
  simpa only [List.append_nil] using decodeRational_encode q []

/-- The uniform rational algorithm accepts the original binary source data
and also handles the one-letter case. Its output is the same canonical word
returned by the fixed-alphabet timed machines. -/
theorem theorem5_uniform_estimator (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (data : ValidData I) :
    executeRateBinary solver I.binaryEncoding = some (encodeRational (I.solve solver)) ∧
      decodeRational (encodeRational (I.solve solver)) = some (I.solve solver, []) ∧
      withinTolerance I hk hl data (I.solve solver) := by
  refine ⟨?_, decodeEstimatorOutput _, I.solve_error solver hk hl data.nonnegative data.mass
    data.distortion₁ data.distortion₂ data.diagonal₁ data.diagonal₂ data.targets data.tolerance
    data.tolerance_le⟩
  have decoded := I.decodeBinary_encode []
  rw [List.append_nil] at decoded
  simp only [executeRateBinary, decoded, I.solveByMachine_eq solver hk hl data.nonnegative data.mass
    data.distortion₁ data.distortion₂ data.diagonal₁ data.diagonal₂ data.targets data.tolerance
    data.tolerance_le]

private noncomputable def timedEstimatorRun (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1))
    (data : ValidData I) {S : ℕ} (grid : I.GridMeshBound S) :
    let ix : Fin I.k := ⟨0, hk⟩
    let iy : Fin I.l := ⟨0, hl⟩
    let H := I.gridFoldOperandHeight solver S
    TM2OutputsInTime (estimatorMachine solver I.k I.l hk hl) I.binaryEncoding (some (encodeRational (I.solve solver)))
      (RateReplyFromSource.outputTime solver I (visitRoutine solver I.k I.l ix iy) S H (visitTime solver I ix iy H)) := by
  intro ix iy H
  have height := RateReplyReduce.height_of_grid solver I grid hk hl hd data.nonnegative data.mass
    data.distortion₁ data.distortion₂ data.diagonal₁ data.diagonal₂ data.targets data.tolerance data.tolerance_le
  have hWord (p : ℚ × ℚ) (mem : p ∈ I.penaltyGrid) :
      (encodeRational (solver.solve (I.programAt p))).length ≤ 4 * H + 7 := by
    exact (RateReplyReduce.Height.words solver I height p (by
      rw [RatePenaltyProducer.Grid.forInput_points]
      exact RationalTwoWayInput.solverRequestPoints_mem.mpr mem)).2.2
  let backend := timedVisit solver I ix iy hd data.targets data.tolerance data.tolerance_le
    data.nonnegative data.mass data.distortion₁ data.distortion₂ data.diagonal₁ data.diagonal₂
    (B := RateReplyFromSource.gridWidth solver I S) (H := H) hWord
  exact RateReplyFromSource.outputsInTime solver I backend hk hl hd data.tolerance data.targets data.nonnegative data.mass grid height

/-- With two positive targets, the original-input binary machine completes
within one polynomial in inverse tolerance, distortion ratio, and input length. -/
theorem theorem5_positive_target_time (solver : KhachiyanBinarySolver) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ clock : MvPolynomial (Fin 3) ℝ, ∀ (I : RationalTwoWayInput)
      (hkI : I.k = k) (hlI : I.l = l) (data : ValidData I), 0 < I.D.1 → 0 < I.D.2 →
      ∃ n : ℕ,
        Nonempty (TM2OutputsInTime (estimatorMachine solver k l hk hl) I.binaryEncoding
          (some (encodeRational (I.solve solver))) n) ∧
        withinTolerance I (hkI.symm ▸ hk) (hlI.symm ▸ hl) data (I.solve solver) ∧
        (n : ℝ) ≤ MvPolynomial.eval ![(I.tolerance : ℝ)⁻¹,
          (I.Dmax : ℝ) / min (I.D.1 : ℝ) (I.D.2 : ℝ), (I.binaryEncoding.length : ℝ)] clock := by
  let ix : Fin k := ⟨0, hk⟩
  let iy : Fin l := ⟨0, hl⟩
  obtain ⟨clock, deadline⟩ := RateReplyFromSource.positiveDeadline solver
    (visitRoutine solver k l ix iy) (visitClock solver k l ix iy) hk hl hd
  refine ⟨clock, ?_⟩
  intro I hkI hlI data h₁ h₂
  letI : Nonempty (Fin I.k) := ⟨⟨0, hkI.symm ▸ hk⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hlI.symm ▸ hl⟩⟩
  obtain ⟨S, grid, bound⟩ := deadline I hkI hlI data h₁ h₂
  subst k
  subst l
  let H := I.gridFoldOperandHeight solver S
  have visitBound := visitTime_le_clock solver I ix iy grid hd data.targets data.tolerance data.tolerance_le
  exact ⟨_, ⟨timedEstimatorRun solver I hk hl hd data grid⟩,
    I.solve_error solver hk hl data.nonnegative data.mass data.distortion₁ data.distortion₂
      data.diagonal₁ data.diagonal₂ data.targets data.tolerance data.tolerance_le,
    bound (visitTime solver I ix iy H) visitBound⟩

/-- On the hard zero face, the original-input binary machine completes within
one polynomial in the four printed numerical parameters and input length. -/
theorem theorem5_zero_face_time (solver : KhachiyanBinarySolver) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ clock : MvPolynomial (Fin 5) ℝ, ∀ (I : RationalTwoWayInput)
      (hkI : I.k = k) (hlI : I.l = l) (data : ValidData I), 0 < rationalHardZeroCount I.D →
      ∃ n : ℕ,
        Nonempty (TM2OutputsInTime (estimatorMachine solver k l hk hl) I.binaryEncoding
          (some (encodeRational (I.solve solver))) n) ∧
        withinTolerance I (hkI.symm ▸ hk) (hlI.symm ▸ hl) data (I.solve solver) ∧
        (n : ℝ) ≤ MvPolynomial.eval ![(I.tolerance : ℝ)⁻¹, (I.pmin : ℝ)⁻¹, (I.Dmax : ℝ) / (I.dmin : ℝ),
          RateReplyMeshClock.remainingTargetRatio I, (I.binaryEncoding.length : ℝ)] clock := by
  let ix : Fin k := ⟨0, hk⟩
  let iy : Fin l := ⟨0, hl⟩
  obtain ⟨clock, deadline⟩ := RateReplyFromSource.zeroFaceDeadline solver
    (visitRoutine solver k l ix iy) (visitClock solver k l ix iy) hk hl hd
  refine ⟨clock, ?_⟩
  intro I hkI hlI data hJ
  letI : Nonempty (Fin I.k) := ⟨⟨0, hkI.symm ▸ hk⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hlI.symm ▸ hl⟩⟩
  obtain ⟨S, grid, bound⟩ := deadline I hkI hlI data hJ
  subst k
  subst l
  let H := I.gridFoldOperandHeight solver S
  have visitBound := visitTime_le_clock solver I ix iy grid hd data.targets data.tolerance data.tolerance_le
  exact ⟨_, ⟨timedEstimatorRun solver I hk hl hd data grid⟩,
    I.solve_error solver hk hl data.nonnegative data.mass data.distortion₁ data.distortion₂
      data.diagonal₁ data.diagonal₂ data.targets data.tolerance data.tolerance_le,
    bound (visitTime solver I ix iy H) visitBound⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
