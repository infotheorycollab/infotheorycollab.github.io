import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalCertificate
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinComputedFieldHeightPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldClock

/-! # Component clocks for the original binary Bernstein LP machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open InfoTheory Turing TimedTransducer LPFieldProducer
open scoped BigOperators
open BernsteinFieldBank (dimension)
open BernsteinFieldBank.Prefix
open BernsteinTiming (Poly step step_eval fixedListWidth fixedListWidth_eval)
open MvPolynomial (C X eval aeval)

noncomputable def widthPolynomial (k l : ℕ) (length : Poly) : Poly :=
  C (k * l + 6 + (fieldLiteralWidth k l + 1)) + 4 * length

@[simp] theorem widthPolynomial_eval (x : Fin 2 → ℕ) (k l : ℕ) (length : Poly) :
    eval x (widthPolynomial k l length) = initialWidth k l (eval x length) := by
  simp only [widthPolynomial, initialWidth, sourceWidth_formula, map_add, map_mul, map_ofNat, MvPolynomial.eval_C]
  omega

noncomputable def setupPolynomial (solver : KhachiyanBinarySolver) (k l : ℕ) (B : Poly) : Poly :=
  let m := SourceRationalTemplate.payloadCount k l
  let measure := B * (2 * B + 3) + B + 2 + (6 * B + 29)
  let parse := 16 * B + 12 + (C m * (6 * B + 20) + 1) + measure
  let rows := SourceSlopeLP.rowCount k l
  let pieces := 1 + 5 * (3 + rows * 4)
  let literal := SourceSlopeLP.literalWidth k l
  let request := C (2 * (3 + rows) + 2) + C (3 + rows * 4) * (B + C literal)
  let emission := C (3 * pieces) + 3 * request + 2
  let solve := C solver.prefactor * (C (3 + rows) + (B + C literal) + 1) ^ solver.degree
  let width := widthPolynomial k l B
  parse + (emission + (solve + ((3 * (4 * width + 7) + 5) + C (initialBankTime k l))))

theorem setupPolynomial_bound (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (x : Fin 2 → ℕ) (B : Poly) (hB : eval x B = I.binaryEncoding.length) :
    originalSetupTime solver I hk hl ≤ eval x (setupPolynomial solver I.k I.l B) := by
  have parse := SourceCanonicalParsing.measuredTime_le I (fun _ => []) (fun _ => Nat.zero_le _)
  have emission := TapeTemplate.stepBound_le (SourceSlopeLP.requestTemplate I.k I.l) (SourceRationalTemplate.words I)
  rw [SourceSlopeLP.requestTemplate_output] at emission
  have pieces := SourceSlopeLP.requestTemplate_length_le I
  have request := SourceSlopeLP.program_request_length_le I
  have solve : solverTime solver (SourceSlopeLP.program I) ≤ solver.prefactor *
      (3 + SourceSlopeLP.rowCount I.k I.l + (I.binaryEncoding.length + SourceSlopeLP.literalWidth I.k I.l) + 1) ^ solver.degree := by
    unfold solverTime
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show 3 + SourceSlopeLP.rowCount I.k I.l + (SourceSlopeLP.program I).maxBitLength + 1 ≤ _ by
        have bits := SourceSlopeLP.program_width_le I
        omega) _)
  have slope : (encodeRational (SourceSlopeLP.slope I hk hl)).length ≤ 4 * initialWidth I.k I.l I.binaryEncoding.length + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength, initialWidth] using
      (sourceSlope_fits_width I hk hl (fieldLiteralWidth I.k I.l + 1)).bitLength_le
  unfold originalSetupTime
  simp only [setupPolynomial, widthPolynomial_eval, map_add, map_mul, map_pow, map_ofNat, map_one,
    MvPolynomial.eval_C, hB]
  refine Nat.add_le_add parse (Nat.add_le_add ?_ (Nat.add_le_add solve ?_))
  · unfold SourceSlopeLP.requestWidth at request
    omega
  · omega

/-- The clock shared by original-input and grid calls, after a source
bit-height has already been installed and before matrix fields are emitted. -/
noncomputable def headerClock (solver : KhachiyanBinarySolver) (k l : ℕ) (input S : Poly) : Poly :=
  let a := physicalMatrixSetup k l
  let e := physicalFields k l
  let count := (literalKeys k l).length
  let H := computedFieldHeightPolynomial k l a.terminalSteps 0 a.columnSteps input S
  let reset := (RegisterReset.code (BernsteinFieldBank.persistent (core e) .zero) (scratch e)).length
  (C (count + 2) * (4 * input + 8) + 1 + C (count + 1) + streamTimePolynomial solver k l input S) +
    (BernsteinTiming.terminalSetupTime solver a.link.terminal (heightPolynomial k l input S) +
      (computedSetupTimePolynomial solver a.workspace a.terminalSteps 0 a.columnSteps input S +
        ((C reset * step solver (fixedListWidth reset H) + 1) + (5 * step solver (fixedListWidth 5 H) + 1))))

theorem headerClock_eval (x : Fin 2 → ℕ) (solver : KhachiyanBinarySolver) (k l : ℕ) (input S : Poly) :
    let a := physicalMatrixSetup k l
    let e := physicalFields k l
    let B := eval x input
    let Q := eval x S
    let H := computedFieldHeight k l a.terminalSteps 0 a.columnSteps B Q
    eval x (headerClock solver k l input S) =
      (fieldLiteralsTime k l B + streamBudget solver k l B Q) +
        (BernsteinTerminalSetup.time solver a.link.terminal (height k l B Q) +
          (computedSetupTime solver a.workspace a.terminalSteps 0 a.columnSteps B Q +
            (clearFieldTime solver e H + startMatrixTime solver H))) := by
  simp only [headerClock, fixedListWidth_eval, step_eval, streamTimePolynomial_eval, computedFieldHeightPolynomial_eval,
    computedSetupTimePolynomial_eval, BernsteinTiming.terminalSetupTime_eval, heightPolynomial_eval,
    fieldLiteralsTime, LoadedBernsteinLiterals.budget, clearFieldTime, startMatrixTime,
    map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_C]

noncomputable def prefixPolynomial (solver : KhachiyanBinarySolver) (k l : ℕ) (B S : Poly) : Poly :=
  let input := widthPolynomial k l B
  let c := sourceWidthCoefficients k l (fieldLiteralWidth k l + 1)
  (affineHeightTimePolynomial solver c input + (step solver (fixedListWidth 1 input) + 1)) +
    headerClock solver k l input S

theorem prefixPolynomial_eval (solver : KhachiyanBinarySolver) (k l B S : ℕ) :
    let a := physicalMatrixSetup k l
    let e := physicalFields k l
    let input := initialWidth k l B
    let H := computedFieldHeight k l a.terminalSteps 0 a.columnSteps input S
    eval (![B, S] : Fin 2 → ℕ) (prefixPolynomial solver k l (X 0) (X 1)) =
      (initialWidthTime solver k l B + (fieldLiteralsTime k l input + streamBudget solver k l input S)) +
        (BernsteinTerminalSetup.time solver a.link.terminal (height k l input S) +
          (computedSetupTime solver a.workspace a.terminalSteps 0 a.columnSteps input S +
            (clearFieldTime solver e H + startMatrixTime solver H))) := by
  simp only [prefixPolynomial, affineHeightTimePolynomial_eval, fixedListWidth_eval, step_eval, headerClock_eval,
    initialWidthTime, widthPolynomial_eval, map_add, map_one, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_assoc]

private noncomputable def tensorHeightPolynomial (d : ℕ) (s t b c : Poly) : Poly :=
  (s + 1) ^ d * (c + C d * (t + s * (b + 1)) + 1)

noncomputable def requestCoefficientPolynomial (k l : ℕ) (B S : Poly) : Poly :=
  let d := (k - 1) + (l - 1)
  let w := B + C (k + 1) * (2 * S + 1) + C (l + 1) * (2 * S + 1)
  let entropy := C (k * l + k + l) * ((w + 6) + 2 * (C (k + l + 1) * (w + 1)) + 5) + 3
  let reward := entropy + (w + C l * (C k * (2 * w + 1) + 1)) + 1 +
    (w + C k * (C l * (2 * w + 1) + 1)) + 1
  let input := B + C (k * l) + reward
  let s := C (k + l + 2) + 3 * S + input
  let H := 1 + s + (2 * s + 5) + (2 * s + 4) +
    tensorHeightPolynomial d s s (4 * s) 0 +
    C d * (C d * (4 * s + 4 * s + tensorHeightPolynomial d s s (4 * s) (3 * s + 3) + 1) + 1)
  4 * H + 7

theorem requestCoefficientPolynomial_eval (k l : ℕ) (x : Fin 2 → ℕ) (B S : Poly) :
    eval x (requestCoefficientPolynomial k l B S) =
      4 * bernsteinLPHeightPolynomial ((k - 1) + (l - 1))
        (k + l + 3 * eval x S + 2 + bernsteinComputedInputHeight k l (eval x S) (eval x B)) + 7 := by
  simp only [requestCoefficientPolynomial, tensorHeightPolynomial, bernsteinLPHeightPolynomial,
    bernsteinComputedInputHeight, terminalRewardHeight, residualEntropyHeight, tensorHeight,
    map_add, map_mul, map_pow, map_one, map_zero, map_ofNat, MvPolynomial.eval_C]
  ring

noncomputable def originalMatrixClockInputs (k l : ℕ) (B S : Poly) : Fin 8 → Poly :=
  let a := physicalMatrixSetup k l
  let W := widthPolynomial k l B
  let H := computedFieldHeightPolynomial k l a.terminalSteps 0 a.columnSteps W (3 * S)
  let mass := BernsteinTiming.terminalMassHeight k l W S
  let V := S ^ dimension k l
  ![S, S, H, mass, B + 6, V, 2 * V + V * (1 + 2 * V), requestCoefficientPolynomial k l B S]

noncomputable def originalMatrixClockPolynomial (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) :
    MvPolynomial (Fin 8) ℕ :=
  BernsteinTiming.bernsteinMatrixClock solver (physicalFields k l) ix iy (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7)

/-- The polynomial witness has coefficients depending only on the two alphabets
and the fixed solver. Its arguments are the original length and common mesh cap. -/
noncomputable def originalClock (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) : Poly :=
  let B := X 0
  let S := X 1
  let core := setupPolynomial solver k l B + prefixPolynomial solver k l B (3 * S) +
    aeval (originalMatrixClockInputs k l B S) (originalMatrixClockPolynomial solver k l ix iy)
  let tm := (originalSolverRoutine solver k l ix iy).machine (sourceInput solver k l) (originalOutput solver k l)
  1 + (core + (C (Fintype.card (SourceTrack solver k l)) * (B + core * C (tm2PushBound tm) + 1) + 1))

section

attribute [local irreducible] physicalMatrixSetup

private theorem evalClockVectorCons (x : Fin 2 → ℕ) {m : ℕ} (first : Poly) (rest : Fin m → Poly) :
    (fun i => eval x (Matrix.vecCons first rest i)) =
      Matrix.vecCons (eval x first) (fun i => eval x (rest i)) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem evalClockVectorEmpty (x : Fin 2 → ℕ) :
    (fun i => eval x ((![] : Fin 0 → Poly) i)) = (![] : Fin 0 → ℕ) := by
  funext i
  exact Fin.elim0 i

theorem originalMatrixClockInputs_eval (k l len S : ℕ) (i : Fin 8) :
    let a := physicalMatrixSetup k l
    let W := initialWidth k l len
    let V := S ^ dimension k l
    eval (![len, S] : Fin 2 → ℕ) (originalMatrixClockInputs k l (X 0) (X 1) i) =
      (![S, S, computedFieldHeight k l a.terminalSteps 0 a.columnSteps W (3 * S),
        BernsteinTerminalSetup.massHeight k l W S, len + 6, V, 2 * V + V * (1 + 2 * V),
        4 * bernsteinLPHeightPolynomial (dimension k l)
          (k + l + 3 * S + 2 + bernsteinComputedInputHeight k l S len) + 7] : Fin 8 → ℕ) i := by
  intro a W V
  let x : Fin 2 → ℕ := ![len, S]
  have hLen : eval x (X 0) = len := by rw [MvPolynomial.eval_X]; rfl
  have hCap : eval x (X 1) = S := by rw [MvPolynomial.eval_X]; rfl
  have hWidth : eval x (widthPolynomial k l (X 0)) = W :=
    (widthPolynomial_eval x k l (X 0)).trans (congrArg (initialWidth k l) hLen)
  have mapped : (fun j => eval x (originalMatrixClockInputs k l (X 0) (X 1) j)) =
      (![S, S, computedFieldHeight k l a.terminalSteps 0 a.columnSteps W (3 * S),
        BernsteinTerminalSetup.massHeight k l W S, len + 6, V, 2 * V + V * (1 + 2 * V),
        4 * bernsteinLPHeightPolynomial (dimension k l)
          (k + l + 3 * S + 2 + bernsteinComputedInputHeight k l S len) + 7] : Fin 8 → ℕ) := by
    simp only [originalMatrixClockInputs, evalClockVectorCons, evalClockVectorEmpty,
      computedFieldHeightPolynomial_eval, BernsteinTiming.terminalMassHeight_eval, requestCoefficientPolynomial_eval,
      map_add, map_mul, map_one, map_ofNat, map_pow, hWidth, hLen, hCap, a, V]
  exact congrFun mapped i

end

theorem originalMatrixStreamClock_bound (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l)
    (n W H bits : ℕ) (hn : 2 ≤ n) (lp : EncodedRationalLP) (input : Fin 2 → ℕ) (args : Fin 8 → Poly)
    (h : ∀ i, (![n, n - 2, W, H, bits, lp.numVariables, lp.numConstraints, lp.maxBitLength] : Fin 8 → ℕ) i ≤
      eval input (args i)) :
    let e := physicalFields k l
    solveMatrixTime solver (visit e) lp (fieldWidth solver e ix iy n W H bits) (fieldTime solver e ix iy n W H bits) ≤
      eval input (aeval args (originalMatrixClockPolynomial solver k l ix iy)) := by
  intro e
  let p := originalMatrixClockPolynomial solver k l ix iy
  let x : Fin 8 → ℕ := ![n, n - 2, W, H, bits, lp.numVariables, lp.numConstraints, lp.maxBitLength]
  have cost := BernsteinTiming.bernsteinMatrixClock_eval_le x solver e ix iy hn
    (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7)
    (by rw [MvPolynomial.eval_X]; rfl) (by rw [MvPolynomial.eval_X]; rfl) lp
    (by rw [MvPolynomial.eval_X]; exact le_rfl) (by rw [MvPolynomial.eval_X]; exact le_rfl)
    (by rw [MvPolynomial.eval_X]; exact le_rfl)
  have composed : eval input (aeval args p) = eval (fun i => eval input (args i)) p := by
    simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.comp_aeval_apply args (MvPolynomial.aeval input) p
  change _ ≤ eval input (aeval args p)
  rw [composed]
  refine le_trans ?_ (ReducerEntropyLayout.Timing.timing_eval_mono p h)
  simp only [MvPolynomial.eval_X] at cost
  exact cost

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
