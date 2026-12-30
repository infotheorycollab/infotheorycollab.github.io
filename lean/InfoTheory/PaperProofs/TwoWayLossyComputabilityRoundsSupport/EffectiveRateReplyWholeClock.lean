import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyMachine
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyPipelinePolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyAxisPolynomial

/-! # One polynomial clock from the input bits through the standard halting output -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFromSource

open RationalRegisters RationalRegisters.BernsteinTiming
open ReducerCanonicalLayout
open ReducerEntropyLayout.Timing (timing_eval_mono)
open scoped BigOperators

private noncomputable def metadataClock (solver : KhachiyanBinarySolver) (k l : ℕ) (B : Poly) : Poly :=
  MvPolynomial.eval₂ MvPolynomial.C
    ![B, MvPolynomial.C (k * l + 2) * (B + 1) + 8, B + 5, B + 1 + MvPolynomial.C (literalHeight k l)]
    (framedClock solver k l)

private theorem evalMetadataCons (x : Fin 2 → ℕ) {m : ℕ} (first : Poly) (rest : Fin m → Poly) :
    (fun i => MvPolynomial.eval x (Matrix.vecCons first rest i)) =
      Matrix.vecCons (MvPolynomial.eval x first) (fun i => MvPolynomial.eval x (rest i)) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem evalMetadataEmpty (x : Fin 2 → ℕ) :
    (fun i => MvPolynomial.eval x ((![] : Fin 0 → Poly) i)) = (![] : Fin 0 → ℕ) := by
  funext i
  exact Fin.elim0 i

private theorem metadataClock_eval (solver : KhachiyanBinarySolver) (k l : ℕ) (x : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval x (metadataClock solver k l B) =
      MvPolynomial.eval (clockInput k l (MvPolynomial.eval x B)) (framedClock solver k l) := by
  rw [metadataClock, MvPolynomial.eval_eval₂]
  have comp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℕ := by
    ext n
    simp
  rw [comp, MvPolynomial.eval₂_id]
  congr 1
  simp only [evalMetadataCons, evalMetadataEmpty, clockInput, map_add, map_mul, map_one, map_ofNat,
    MvPolynomial.eval_C]

private theorem metadataWidth_le_clock (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hγ : 0 < I.tolerance) :
    metadataWidth solver I ≤
      MvPolynomial.eval (clockInput I.k I.l I.binaryEncoding.length) (framedClock solver I.k I.l) := by
  have hWidth : metadataWidth solver I ≤ ReducerCanonicalLayout.time solver I := by
    unfold metadataWidth ReducerCanonicalLayout.time ReducerSourceMetadata.finalWidth
      ReducerSourceMetadata.time ReducerThresholdPreamble.completeTime
    dsimp only
    omega
  have h := ReducerCanonicalLayout.time_le solver I hγ
  simp only [framedClock, map_add, map_mul, MvPolynomial.eval_ofNat]
  omega

private theorem axisPreparation_mono (solver : KhachiyanBinarySolver) {B U S : ℕ} (h : B ≤ U) :
    RatePenaltyAxes.resultHeight B S ≤ RatePenaltyAxes.resultHeight U S ∧
      RatePenaltyAxes.budget solver B S ≤ RatePenaltyAxes.budget solver U S := by
  constructor
  · unfold RatePenaltyAxes.resultHeight RatePenaltyAxes.bothHeight RatePenaltyAxes.axisHeight
      RatePenaltyAxes.ceilingHeight RatePenaltyAxes.prepareHeight listHeight
    gcongr
  · unfold RatePenaltyAxes.budget RatePenaltyAxes.axisBudget RatePenaltyAxes.resultHeight
      RatePenaltyAxes.bothHeight RatePenaltyAxes.axisHeight RatePenaltyAxes.ceilingHeight
      RatePenaltyAxes.prepareHeight listHeight stepBudget
    gcongr

private theorem axisClock_bounds (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (x : Fin 2 → ℕ) (B S : Poly) (hB : MvPolynomial.eval x B = I.binaryEncoding.length)
    (hγ : 0 < I.tolerance) :
    gridWidth solver I (MvPolynomial.eval x S) ≤
        MvPolynomial.eval x (penaltyAxesHeight (metadataClock solver I.k I.l B) S) ∧
      RatePenaltyAxes.budget solver (metadataWidth solver I) (MvPolynomial.eval x S) ≤
        MvPolynomial.eval x (penaltyAxesTime solver (metadataClock solver I.k I.l B) S) := by
  let U := MvPolynomial.eval x (metadataClock solver I.k I.l B)
  have m : metadataWidth solver I ≤ U := by
    simpa only [U, metadataClock_eval, hB] using metadataWidth_le_clock solver I hγ
  rw [penaltyAxesHeight_eval, penaltyAxesTime_eval]
  exact axisPreparation_mono solver m

private theorem gridClock_mono (solver : KhachiyanBinarySolver) (x : Fin 2 → ℕ)
    {L R B H V L' R' B' H' V' : Poly}
    (hL : MvPolynomial.eval x L ≤ MvPolynomial.eval x L')
    (hR : MvPolynomial.eval x R ≤ MvPolynomial.eval x R')
    (hB : MvPolynomial.eval x B ≤ MvPolynomial.eval x B')
    (hH : MvPolynomial.eval x H ≤ MvPolynomial.eval x H')
    (hV : MvPolynomial.eval x V ≤ MvPolynomial.eval x V') :
    MvPolynomial.eval x (RateReplyPipeline.clock solver L R B H V) ≤
      MvPolynomial.eval x (RateReplyPipeline.clock solver L' R' B' H' V') := by
  simp only [RateReplyPipeline.clock, penaltyTime, step, RateReplyPipeline.reducerClock,
    map_add, map_mul, map_pow, map_one, MvPolynomial.eval_C, MvPolynomial.eval_ofNat]
  gcongr

noncomputable def bodyClock (solver : KhachiyanBinarySolver) (k l : ℕ) (S B visit : Poly) : Poly :=
  let metadata := metadataClock solver k l B
  metadata + (MvPolynomial.C ((axisLiterals k l).length + 1) + penaltyAxesTime solver metadata S) +
    RateReplyPipeline.clock solver S S (penaltyAxesHeight metadata S) (RateReplyReduce.heightClock solver k l S B) visit

theorem bodyTime_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (x : Fin 2 → ℕ) (S B visit : Poly) (visitTime : ℕ)
    (hB : MvPolynomial.eval x B = I.binaryEncoding.length)
    (hVisit : visitTime ≤ MvPolynomial.eval x visit)
    (mesh : I.GridMeshBound (MvPolynomial.eval x S))
    (height : RateReplyReduce.Height solver I (I.gridFoldOperandHeight solver (MvPolynomial.eval x S)))
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance)
    (hD : 0 ≤ I.D) (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    time solver I (MvPolynomial.eval x S) (I.gridFoldOperandHeight solver (MvPolynomial.eval x S)) visitTime ≤
      MvPolynomial.eval x (bodyClock solver I.k I.l S B visit) := by
  let s := MvPolynomial.eval x S
  let w := gridWidth solver I s
  let g := RatePenaltyProducer.Grid.forInput I
  let pH := RateReplyReduce.heightClock solver I.k I.l S B
  let metadata := metadataClock solver I.k I.l B
  have hAxis := axisClock_bounds solver I x B S hB hγ
  have hMeta : framedMetadataTime solver I ≤ MvPolynomial.eval x metadata := by
    simpa only [metadata, metadataClock_eval, hB] using framedMetadataTime_le solver I hk hl hγ hD.1 hD.2 hP0 hP1
  have hLeft : g.count false ≤ s := mesh.axis₁
  have hRight : g.count true ≤ s := mesh.axis₂
  have hH : MvPolynomial.eval x pH = I.gridFoldOperandHeight solver s :=
    RateReplyReduce.heightClock_eval solver I x S B hB
  have hExact : RateReplyReduce.Height solver I (MvPolynomial.eval x pH) := by
    rwa [hH]
  have hGrid₀ := RateReplyPipeline.time_le solver I x (MvPolynomial.C (g.count false))
    (MvPolynomial.C (g.count true)) (MvPolynomial.C w) pH (MvPolynomial.C visitTime)
    (by simp [g]) (by simp [g]) hExact
  have hGrid₁ := gridClock_mono solver x (L := MvPolynomial.C (g.count false))
    (R := MvPolynomial.C (g.count true)) (B := MvPolynomial.C w) (H := pH) (V := MvPolynomial.C visitTime)
    (L' := S) (R' := S) (B' := penaltyAxesHeight metadata S) (H' := pH) (V' := visit)
    (by simpa only [MvPolynomial.eval_C, s] using hLeft) (by simpa only [MvPolynomial.eval_C, s] using hRight)
    (by simpa only [MvPolynomial.eval_C, w, metadata, s] using hAxis.1)
    le_rfl (by simpa only [MvPolynomial.eval_C] using hVisit)
  have hGrid := hGrid₀.trans hGrid₁
  simp only [MvPolynomial.eval_C, hH] at hGrid
  simp only [bodyClock, map_add, MvPolynomial.eval_C, RateReplyFromSource.time, sourceAxesTime, axisTime]
  exact Nat.add_le_add (Nat.add_le_add hMeta (Nat.add_le_add_left hAxis.2 _)) hGrid

variable {k l : ℕ} {W : Type} [DecidableEq W] [Fintype W] {Ω : W → Type}

/-- Cleanup uses the stack lengths of the one timed path, bounded by the
binary input length plus a fixed number of pushes per transition. -/
noncomputable def wholeClock (solver : KhachiyanBinarySolver) (k l : ℕ)
    (implementation : Routine (Alphabet solver k l Ω)) (S B visit : Poly) : Poly :=
  let work := routine solver k l implementation
  let out := outputTape (k := k) (l := l) (W := W) solver
  let input : Track solver k l W := inputTape
  let T := bodyClock solver k l S B visit
  let pushes := MvPolynomial.C (tm2PushBound (work.machine input out))
  let clear := MvPolynomial.C (TimedRoutineHalt.keys out).length
  1 + (T + (clear * (B + T * pushes + 1) + 1))

private theorem cleanupClock_mono (inputLength pushBound tapes : ℕ) {t T : ℕ} (h : t ≤ T) :
    1 + (t + (tapes * (inputLength + t * pushBound + 1) + 1)) ≤
      1 + (T + (tapes * (inputLength + T * pushBound + 1) + 1)) := by
  have pushed := Nat.mul_le_mul_right pushBound h
  have cap := Nat.add_le_add_right (Nat.add_le_add_left pushed inputLength) 1
  exact Nat.add_le_add_left (Nat.add_le_add h
    (Nat.add_le_add_right (Nat.mul_le_mul_left tapes cap) 1)) 1

theorem outputTime_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (implementation : Routine (Alphabet solver I.k I.l Ω))
    (x : Fin 2 → ℕ) (S B visit : Poly) (visitTime : ℕ)
    (hB : MvPolynomial.eval x B = I.binaryEncoding.length)
    (hVisit : visitTime ≤ MvPolynomial.eval x visit)
    (mesh : I.GridMeshBound (MvPolynomial.eval x S))
    (height : RateReplyReduce.Height solver I (I.gridFoldOperandHeight solver (MvPolynomial.eval x S)))
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance)
    (hD : 0 ≤ I.D) (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    outputTime solver I implementation (MvPolynomial.eval x S)
      (I.gridFoldOperandHeight solver (MvPolynomial.eval x S)) visitTime ≤
      MvPolynomial.eval x (wholeClock solver I.k I.l implementation S B visit) := by
  have h := bodyTime_le solver I x S B visit visitTime hB hVisit mesh height hk hl hγ hD hP0 hP1
  let work := routine solver I.k I.l implementation
  let out := outputTape (k := I.k) (l := I.l) (W := W) solver
  let input : Track solver I.k I.l W := inputTape
  have cleanup := cleanupClock_mono I.binaryEncoding.length (tm2PushBound (work.machine input out))
    (TimedRoutineHalt.keys out).length h
  simpa only [wholeClock, map_add, map_one, map_mul, MvPolynomial.eval_C, hB, outputTime,
    TimedRoutineHalt.time, TimedRoutineHalt.stackCap, work, input, out] using cleanup

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFromSource
