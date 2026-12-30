import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropySourceFold
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Explicit polynomial clocks and widths for the fixed entropy traversal -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout

open RationalRegisters
open ReducerEntropyQueries (Query)
open ReducerEntropyMassVisit (queryTime normalizedWidth preparedWidth weightedWidth finalWidth)

namespace Timing

variable {σ : Type}

abbrev Poly (σ : Type) := MvPolynomial σ ℕ

noncomputable def instruction (solver : KhachiyanBinarySolver) (B : Poly σ) : Poly σ :=
  324 * B + 691 + MvPolynomial.C solver.prefactor * (4 * B + 14) ^ solver.degree

@[simp] theorem instruction_eval (solver : KhachiyanBinarySolver) (x : σ → ℕ) (B : Poly σ) :
    MvPolynomial.eval x (instruction solver B) = stepBudget solver (MvPolynomial.eval x B) := by
  simp [instruction, stepBudget]

private noncomputable def termHeight (H p : Poly σ) : Poly σ := (2 * H + 3) * (2 * p + 1)

private noncomputable def seriesHeight (H p : Poly σ) : Poly σ :=
  2 * termHeight H p + (p + 1) * (termHeight H p + 1) + 2

private noncomputable def ratioHeight (H p : Poly σ) : Poly σ :=
  seriesHeight H p + termHeight H p + (4 * H + 6)

private noncomputable def rawHeight (H p : Poly σ) : Poly σ := 4 * ratioHeight H p + 2

private noncomputable def logWidth (H bits : Poly σ) : Poly σ :=
  let p := bits + 2
  let h := 2 * H + 1
  64 * (ratioHeight h p + 1) + (2 * (rawHeight h p + p + 1) + 3)

private noncomputable def prepWidth (count : ℕ) (C : Poly σ) : Poly σ :=
  262144 * (MvPolynomial.C (2 ^ (count + 1)) * (C + 1) + 1)

private noncomputable def visitWidth (count : ℕ) (C H bits : Poly σ) : Poly σ :=
  8 * (prepWidth count C + logWidth H bits + 1)

private noncomputable def seriesTime (solver : KhachiyanBinarySolver) (H p : Poly σ) : Poly σ :=
  let step := 5 * instruction solver (32 * (seriesHeight H p + 1)) + 1
  step + (p * (2 + step) + 2 + step)

private noncomputable def powerTime (solver : KhachiyanBinarySolver) (B n : Poly σ) : Poly σ :=
  (2 * instruction solver B + 1) + (n * (2 + (2 * instruction solver (B + B + 1) + 1)) + 2)

private noncomputable def initializeTime (solver : KhachiyanBinarySolver) (B p : Poly σ) : Poly σ :=
  let M := B + p + 1
  powerTime solver M p +
    (2 * instruction solver M + 1 + (powerTime solver M M + (2 * instruction solver (2 * M + 3) + 1)))

private noncomputable def roundTime (solver : KhachiyanBinarySolver) (M : Poly σ) : Poly σ :=
  ((M + 1) * (2 + (5 * instruction solver (2 * M + 3) + 6)) + 2) +
    4 * instruction solver (2 * M + 3) + 2

private noncomputable def queryCost (solver : KhachiyanBinarySolver) (count : ℕ) (C H bits : Poly σ) : Poly σ :=
  let p := bits + 2
  let h := 2 * H + 1
  let raw := rawHeight h p
  let cnt := MvPolynomial.C count
  3 * (4 * C + 7) + 3 +
    (((cnt + 1) * instruction solver (C + cnt * (C + 1)) + 1) +
    ((18 * instruction solver (prepWidth count C) + 1) +
    (((H * (3 * instruction solver (16 * H + 16) + 3) + 2) +
      ((seriesTime solver h p + seriesTime solver h p) +
        (6 * instruction solver (64 * (ratioHeight h p + 1)) + 1))) +
      (initializeTime solver raw p + roundTime solver (raw + p + 1)) +
      (3 * instruction solver (visitWidth count C H bits) + 1) + 3)))

private theorem width_eval (x : σ → ℕ) (count : ℕ) (C H bits : Poly σ) :
    MvPolynomial.eval x (visitWidth count C H bits) =
      finalWidth (MvPolynomial.eval x C) count (MvPolynomial.eval x H) (MvPolynomial.eval x bits) := by
  simp [visitWidth, prepWidth, logWidth, rawHeight, ratioHeight, seriesHeight, termHeight,
    finalWidth, weightedWidth, preparedWidth, normalizedWidth, ReducerRoundedLog.localWidth,
    ReducerRawLog.bankHeight, ReducerRawLog.rawHeight, ReducerRawLog.ratioHeight, ReducerAtanhLoop.visitHeight,
    atanhTermHeight]

private theorem queryCost_eval (solver : KhachiyanBinarySolver) (x : σ → ℕ) (count : ℕ) (C H bits : Poly σ) :
    MvPolynomial.eval x (queryCost solver count C H bits) =
      queryTime solver (MvPolynomial.eval x C) (MvPolynomial.eval x H) (MvPolynomial.eval x bits) count := by
  simp [queryCost, prepWidth, rawHeight, ratioHeight, seriesHeight, termHeight, seriesTime, initializeTime,
    roundTime, powerTime, width_eval, queryTime, preparedWidth, normalizedWidth, ReducerRawLog.rawHeight,
    ReducerRawLog.ratioHeight, ReducerAtanhPair.clockBound, ReducerAtanhLoop.visitHeight, atanhTermHeight,
    DyadicRounding.initializationBudget, DyadicRounding.roundingBudget, DyadicRounding.scanBudget,
    DyadicRounding.digitBudget, DyadicRounding.PowerRegisters.budget]

private noncomputable def widthAfter {k l : ℕ} (q : Query k l) (C H bits : Poly σ) : Poly σ :=
  visitWidth (ReducerEntropyQueries.cells q).length (32 * (C + 1)) H bits

private noncomputable def timeFor {k l : ℕ} (solver : KhachiyanBinarySolver) (q : Query k l) (C H bits : Poly σ) :
    Poly σ :=
  5 * instruction solver (32 * (C + 1)) + 1 +
    queryCost solver (ReducerEntropyQueries.cells q).length (32 * (C + 1)) H bits

/-- The terms and all intermediate widths are polynomials with natural
coefficients. The query list and exact LP solver are fixed. -/
noncomputable def traversal {k l : ℕ} (solver : KhachiyanBinarySolver) (H bits : Poly σ) :
    List (Query k l) → Poly σ → Poly σ × Poly σ
  | [], C => (1, C)
  | q :: rest, C =>
    let next := traversal solver H bits rest (widthAfter q C H bits)
    (timeFor solver q C H bits + next.1, next.2)

theorem traversal_eval {k l : ℕ} (solver : KhachiyanBinarySolver) (x : σ → ℕ) (H bits : Poly σ)
    (queries : List (Query k l)) (C : Poly σ) :
    let p := traversal solver H bits queries C
    (MvPolynomial.eval x p.1, MvPolynomial.eval x p.2) =
      traversalBudget solver (MvPolynomial.eval x H) (MvPolynomial.eval x bits) queries (MvPolynomial.eval x C) := by
  induction queries generalizing C with
  | nil => simp [traversal, traversalBudget]
  | cons q rest ih =>
    have hw : MvPolynomial.eval x (widthAfter q C H bits) =
        sourceWidth q (MvPolynomial.eval x C) (MvPolynomial.eval x H) (MvPolynomial.eval x bits) := by
      simp [widthAfter, width_eval, sourceWidth]
    have h := ih (widthAfter q C H bits)
    simp [traversal, traversalBudget, timeFor, queryCost_eval, sourceTime]
    rw [← hw]
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Natural polynomial coefficients permit replacing exact bit heights with
their common encoded-length bounds. -/
theorem timing_eval_mono (p : Poly σ) {x y : σ → ℕ} (h : ∀ i, x i ≤ y i) :
    MvPolynomial.eval x p ≤ MvPolynomial.eval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using Nat.add_le_add hp hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using Nat.mul_le_mul hp (h i)

end Timing

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout
