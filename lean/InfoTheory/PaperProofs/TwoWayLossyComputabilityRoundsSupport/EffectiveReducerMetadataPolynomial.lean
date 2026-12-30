import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSourceMetadata
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyPolynomial

/-! # Explicit natural polynomials for the complete source metadata deadline -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourceMetadata

open RationalRegisters
open ReducerEntropyLayout (traversalBudget cutSetQueries truncationBits)
open ReducerEntropyLayout.Timing

variable {σ R : Type} [DecidableEq R] [Fintype R]
variable {k l : ℕ}

private noncomputable def sourceRatio (B : Poly σ) : Poly σ := 64 * (B + 1)
private noncomputable def sourcePrecision (B : Poly σ) : Poly σ := 2 * sourceRatio B + 1
private noncomputable def sourceTerms (B : Poly σ) : Poly σ := sourcePrecision B + sourcePrecision B + 1
private noncomputable def cpWidth (B : Poly σ) : Poly σ := 32768 * (sourceTerms B + 1)

private noncomputable def cpPreamble (solver : KhachiyanBinarySolver) (N B : Poly σ) : Poly σ :=
  ((6 * instruction solver (sourceRatio B) + 1) +
    (N * (3 * instruction solver (16 * sourceRatio B + 16) + 3) + 2)) +
    (instruction solver (sourcePrecision B) + (15 * instruction solver (cpWidth B) + 1))

private theorem cpWidth_eval (x : σ → ℕ) (B : Poly σ) :
    MvPolynomial.eval x (cpWidth B) = ReducerCutSetPreparation.finalHeight (MvPolynomial.eval x B) := by
  simp [cpWidth, sourceTerms, sourcePrecision, sourceRatio, ReducerCutSetPreparation.finalHeight,
    ReducerCutSetPreparation.termsHeight, ReducerCutSetPreparation.precisionHeight, ReducerCutSetPreparation.ratioHeight]

private theorem cpPreamble_eval (solver : KhachiyanBinarySolver) (x : σ → ℕ) (N B : Poly σ) :
    MvPolynomial.eval x (cpPreamble solver N B) =
      ReducerCutSetPreparation.timeBudget solver (MvPolynomial.eval x N) (MvPolynomial.eval x B) := by
  simp [cpPreamble, sourcePrecision, sourceRatio, cpWidth_eval, ReducerCutSetPreparation.timeBudget,
    ReducerCutSetPreparation.precisionHeight, ReducerCutSetPreparation.ratioHeight]

private noncomputable def maximumCost (solver : KhachiyanBinarySolver) (count : ℕ) (C : Poly σ) : Poly σ :=
  MvPolynomial.C count * (instruction solver (2 * C + 1) + (3 * (4 * C + 7) + 6)) + 1

private theorem maximumCost_eval (solver : KhachiyanBinarySolver) (x : σ → ℕ) (count : ℕ) (C : Poly σ) :
    MvPolynomial.eval x (maximumCost solver count C) =
      count * ReducerSourceMaximum.visitTime solver (MvPolynomial.eval x C) + 1 := by
  simp [maximumCost, ReducerSourceMaximum.visitTime]

private noncomputable def minimumCost (solver : KhachiyanBinarySolver) (a : ReducerThresholdPreamble.Layout R)
    (B : Poly σ) : Poly σ :=
  let W := 2 * B + 1
  let visit := instruction solver W + 2 * (3 * (4 * W + 7) + 6) + 3
  let finish := 3 * (4 * B + 7) + 6
  (MvPolynomial.C a.source.probabilities.length * visit + 1) +
    (finish + (((MvPolynomial.C a.source.dOne.length * visit + 1) + 3) +
      ((MvPolynomial.C a.source.dTwo.length * visit + 1) + 3) + finish))

omit [DecidableEq R] [Fintype R] in
private theorem minimumCost_eval (solver : KhachiyanBinarySolver) (x : σ → ℕ)
    (a : ReducerThresholdPreamble.Layout R) (B : Poly σ) :
    MvPolynomial.eval x (minimumCost solver a B) =
      ReducerPositiveMinimum.minimaTime solver a.source (MvPolynomial.eval x B) := by
  simp [minimumCost, ReducerPositiveMinimum.minimaTime]
  rfl

private noncomputable def thresholdCost (solver : KhachiyanBinarySolver) (a : ReducerThresholdPreamble.Layout R)
    (B : Poly σ) : Poly σ :=
  let M := 2 * B + 1
  let C := M + M + 1
  let W := 8192 * (C + C + 1 + 1)
  (minimumCost solver a B + (3 * (3 * (4 * M + 7) + 6) + 2 * (instruction solver C + 3))) +
    (((13 * instruction solver W + 1) + (3 * (4 * W + 7) + 6)) + (6 * (4 * W + 7) + 12))

private theorem thresholdCost_eval (solver : KhachiyanBinarySolver) (x : σ → ℕ)
    (a : ReducerThresholdPreamble.Layout R) (B : Poly σ) :
    MvPolynomial.eval x (thresholdCost solver a B) =
      ReducerThresholdPreamble.completeTime solver a (MvPolynomial.eval x B) := by
  simp [thresholdCost, minimumCost_eval, ReducerThresholdPreamble.completeTime, ReducerThresholdPreamble.time,
    ReducerThresholdPreamble.finalWidth, ReducerThresholdPreamble.countWidth, ReducerThresholdPreamble.minWidth]

/-- The metadata clock is a natural polynomial in full encoded length, mass
height, log precision, and initial bank height, at fixed alphabets and solver. -/
noncomputable def clock (solver : KhachiyanBinarySolver) (a : Layout k l R)
    (L H bits B : Poly σ) : Poly σ :=
  let start := cpWidth B
  let t := traversal solver H bits (cutSetQueries k l) start
  let C := start + 16 * (t.2 + 1)
  (cpPreamble solver (L + 5) B + (t.1 + (4 * instruction solver (16 * (t.2 + 1)) + 1))) +
    (maximumCost solver (maximumInputs a).length C + thresholdCost solver a.threshold (2 * C + 1))

/-- Evaluating the polynomial on the exact encoded input measures gives the
literal transition bound of the same-bank metadata machine. -/
theorem clock_eval (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (a : Layout I.k I.l R)
    (x : σ → ℕ) (L H bits B : Poly σ)
    (hL : MvPolynomial.eval x L = I.binaryEncoding.length)
    (hH : MvPolynomial.eval x H = I.cutSetWordHeight)
    (hp : MvPolynomial.eval x bits = truncationBits I) :
    MvPolynomial.eval x (clock solver a L H bits B) = time solver I a (MvPolynomial.eval x B) := by
  have ht := traversal_eval solver x H bits (cutSetQueries I.k I.l) (cpWidth B)
  have ht1 := congrArg Prod.fst ht
  have ht2 := congrArg Prod.snd ht
  change MvPolynomial.eval x (traversal solver H bits (cutSetQueries I.k I.l) (cpWidth B)).1 = _ at ht1
  change MvPolynomial.eval x (traversal solver H bits (cutSetQueries I.k I.l) (cpWidth B)).2 = _ at ht2
  simp [clock, time, cpPreamble_eval, cpWidth_eval, hL, hH, hp, ht1, ht2, maximumCost_eval, thresholdCost_eval,
    ReducerCutSetPreparation.sourceResultWidth]

/-- For the actual source parameters, log precision is at most the full
encoded input length plus five. Natural coefficients preserve this bound. -/
theorem clock_encodedLength_bound (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (a : Layout I.k I.l R) (B : ℕ) (hγ : 0 < I.tolerance) :
    let x : Fin 4 → ℕ := ![I.binaryEncoding.length, I.cutSetWordHeight, I.binaryEncoding.length + 5, B]
    time solver I a B ≤ MvPolynomial.eval x
      (clock solver a (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)) := by
  let x : Fin 4 → ℕ := ![I.binaryEncoding.length, I.cutSetWordHeight, truncationBits I, B]
  let y : Fin 4 → ℕ := ![I.binaryEncoding.length, I.cutSetWordHeight, I.binaryEncoding.length + 5, B]
  let p := clock solver a (MvPolynomial.X (0 : Fin 4)) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
  have hxy : ∀ i, x i ≤ y i := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact I.cutSetPrecision_le hγ
    · exact le_rfl
  have h := clock_eval solver I a x (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
    (by simp [x]) (by simp [x]) (by simp [x])
  have hp : MvPolynomial.eval x p = time solver I a B := by simpa [x, p] using h
  rw [← hp]
  exact timing_eval_mono p hxy

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourceMetadata
