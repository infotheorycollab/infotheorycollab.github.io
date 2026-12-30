import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateBatchExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateExecution

/-! # Decode timed LP replies in the precise order consumed by the rate fold -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

private def readReplyFrame : List (Option Bool) → Option (List Bool × List (Option Bool))
  | [] => none
  | none :: tail => some ([], tail)
  | some bit :: tail => do
    let (next, rest) ← readReplyFrame tail
    return (bit :: next, rest)

private theorem readReplyFrame_framed (bits : List Bool) (rest : List (Option Bool)) :
    readReplyFrame (bits.map some ++ none :: rest) = some (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [readReplyFrame, ih]

/-- Read exactly the required number of framed, reduced rational replies. -/
def decodeFramedRationalReplies : ℕ → List (Option Bool) → Option (List ℚ × List (Option Bool))
  | 0, tail => some ([], tail)
  | n + 1, tape => do
    let (bits, tail) ← readReplyFrame tape
    let (q, unused) ← decodeRational bits
    if unused.isEmpty then
      let (qs, rest) ← decodeFramedRationalReplies n tail
      return (q :: qs, rest)
    else none

theorem decodeFramedRationalReplies_encoding (qs : List ℚ) (tail : List (Option Bool)) :
    decodeFramedRationalReplies qs.length (frameLPBitLists (qs.map encodeRational) ++ tail) = some (qs, tail) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hd := decodeRational_encode q []
    rw [List.append_nil] at hd
    have hframe : frameLPBitLists ((q :: qs).map encodeRational) ++ tail =
        (encodeRational q).map some ++ none :: (frameLPBitLists (qs.map encodeRational) ++ tail) := by
      simp [frameLPBitLists, List.append_assoc]
    rw [hframe]
    simp [decodeFramedRationalReplies, readReplyFrame_framed, hd, ih]

private theorem zip_map_values {α β : Type} (xs : List α) (f : α → β) :
    xs.zip (xs.map f) = xs.map (fun a => (a, f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

namespace RationalTwoWayInput

/-- The actual final grid fold and its arithmetic trace, given the framed LP reply tape. -/
def foldFramedReplies (I : RationalTwoWayInput) (tape : List (Option Bool)) : Option RationalPostResult := do
  let (replies, leftover) ← decodeFramedRationalReplies I.solverRequestPoints.length tape
  match replies, leftover with
  | q0 :: qs, [] =>
    let K : ℚ := (I.k * I.l : ℕ)
    let CP := cutSetApproximation I.tolerance I.p
    let seed := rationalDualCandidate K CP I.interiorBudget ((0, 0), q0)
    return rationalDualOutputFold K CP I.interiorBudget (I.solverRequestPoints.tail.zip qs) seed
  | _, _ => none

/-- Return the final rational value from the checked fold. -/
def readRateFromFramedReplies (I : RationalTwoWayInput) (tape : List (Option Bool)) : Option ℚ :=
  (I.foldFramedReplies tape).map RationalPostResult.value

theorem foldFramedReplies_exact (I : RationalTwoWayInput) (optimum : ℚ × ℚ → ℚ) :
    I.foldFramedReplies (frameLPBitLists (I.solverRequestPoints.map (encodeRational ∘ optimum))) =
      some (rationalDualPostprocess (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
        I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget optimum) := by
  have hd := decodeFramedRationalReplies_encoding (I.solverRequestPoints.map optimum) []
  simp only [List.length_map, List.map_map, List.append_nil] at hd
  simp only [foldFramedReplies, hd]
  simp [solverRequestPoints, rationalDualPostprocess, rationalDualReplyList, zip_map_values]

theorem readRateFromFramedReplies_exact (I : RationalTwoWayInput) (optimum : ℚ × ℚ → ℚ) :
    I.readRateFromFramedReplies (frameLPBitLists (I.solverRequestPoints.map (encodeRational ∘ optimum))) =
      some ((rationalDualPostprocess (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
        I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget optimum).value) := by
  rw [readRateFromFramedReplies, I.foldFramedReplies_exact, Option.map_some]

theorem readRateFromMachineReplies (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] :
    I.readRateFromFramedReplies (frameLPBitLists (I.solverRequests.map (fun P => encodeRational (solver.solve P)))) =
      some ((rationalDualPostprocess (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
        I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget (fun g => solver.solve (I.programAt g))).value) := by
  simpa only [solverRequests, List.map_map, Function.comp_def] using
    I.readRateFromFramedReplies_exact (fun g => solver.solve (I.programAt g))


/-- The exact ordered binary replies decode and fold to an answer within tolerance. -/
theorem readRateFromMachineReplies_error (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    let P := probDistOfRationals I.p hP0 hP1
    let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
    let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
    ∃ q : ℚ, I.readRateFromFramedReplies
        (frameLPBitLists (I.solverRequests.map (fun P => encodeRational (solver.solve P)))) = some q ∧
      |(q : ℝ) - rSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ) := by
  refine ⟨I.solve solver, ?_, I.solve_error solver hk hl hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1⟩
  have hsingle : ¬(I.k = 1 ∧ I.l = 1) := by omega
  rw [I.readRateFromMachineReplies solver, rationalDualPostprocess_value]
  simp [RationalTwoWayInput.solve, hk, hl, hsingle]


/-- The finite-alphabet LP dispatcher issues exactly the requests used by the rate
estimator. The output tape folds to a rational within the requested tolerance. -/
theorem GridMeshBound.framedMachine_accuracy {I : RationalTwoWayInput} {S : ℕ}
    (h : I.GridMeshBound S) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hf : ∀ k, Finite (solver.machine.tm.Γ k))
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    let P := probDistOfRationals I.p hP0 hP1
    let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
    let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
    let tm := LPBatchMachine.machine solver.machine
    let T := I.gridSolverStepCap solver S
    let L := I.gridInputTapeCap S
    let R := I.gridReplyHeightCap solver S
    (∀ k, Finite (tm.Γ k)) ∧ ∃ t ≤ 2 + (S ^ 2 + 1) * (2 * L + T + 2 * R + 4),
      ∃ (tape : List (Option Bool)) (q : ℚ),
        Nonempty (Turing.TM2OutputsInTime tm
          (frameLPBitLists (I.solverRequests.map EncodedRationalLP.encode)) (some tape) t) ∧
        I.readRateFromFramedReplies tape = some q ∧
        |(q : ℝ) - rSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ) := by
  have hw := I.solverRequests_feasible solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1
  obtain ⟨t, ht, hRun⟩ := h.framed_dispatch_steps solver hk hl hD hγ hw
  obtain ⟨q, hq, herr⟩ := I.readRateFromMachineReplies_error solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1
  exact ⟨LPBatchMachine.finiteAlphabet solver.machine hf, t, ht, _, q, hRun, hq, herr⟩

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
