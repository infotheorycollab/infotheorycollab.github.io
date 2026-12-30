import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitReply
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyHeight

/-! # A uniform polynomial budget on the exact finite program of each grid visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open RationalRegisters BernsteinFieldProgram LPFieldProducer
open BernsteinFieldBank (dimension)
open BernsteinFieldBank.Prefix
open BernsteinTiming (Poly step step_eval fixedListWidth_eval terminalMassHeight terminalMassHeight_eval)
open Turing
open ReducerEntropyLayout.Timing (timing_eval_mono)
open MvPolynomial (C X eval aeval)

private noncomputable def gridOperandClock (k l : ℕ) (B S : Poly) : Poly :=
  2 * S + 26 * (B + C (k * l + 1)) + 82

private theorem gridOperandClock_eval (x : Fin 2 → ℕ) (I : RationalTwoWayInput) (B S : Poly)
    (hB : eval x B = I.binaryEncoding.length) :
    eval x (gridOperandClock I.k I.l B S) = I.gridOperandHeight (eval x S) := by
  simp [gridOperandClock, RationalTwoWayInput.gridOperandHeight, hB, Nat.add_assoc]

private noncomputable def visitBaseClock (k l : ℕ) (B S : Poly) : Poly :=
  gridOperandClock k l B S + C (fieldLiteralWidth k l + 1)

private noncomputable def visitWidthClock (k l : ℕ) (B S : Poly) : Poly :=
  C visitWidthFactor * (visitBaseClock k l B S + 1)

private theorem visitBaseClock_eval (x : Fin 2 → ℕ) (I : RationalTwoWayInput) (B S : Poly)
    (hB : eval x B = I.binaryEncoding.length) :
    eval x (visitBaseClock I.k I.l B S) =
      dualSourceWidth I.k I.l (fieldLiteralWidth I.k I.l + 1) I.binaryEncoding.length (eval x S) := by
  rw [dualSourceWidth_eq]
  simp [visitBaseClock, gridOperandClock_eval, hB]

private theorem visitWidthClock_eval (x : Fin 2 → ℕ) (I : RationalTwoWayInput) (B S : Poly)
    (hB : eval x B = I.binaryEncoding.length) :
    eval x (visitWidthClock I.k I.l B S) = visitWidth I.k I.l I.binaryEncoding.length (eval x S) := by
  rw [visitWidth_formula]
  simp [visitWidthClock, visitBaseClock_eval, hB]

private noncomputable def preambleClock (solver : KhachiyanBinarySolver) (k l : ℕ) (B S : Poly) : Poly :=
  let U := visitBaseClock k l B S
  let V := 2 * U + 1
  let T := RateEnvelopeInput.Timing.bank V
  let W := visitWidthClock k l B S
  let lit := 4 * (4 * V + 8) + 1 + 3
  let scalarCopy := 3 * (4 * V + 7) + 3
  let scalar := lit + (scalarCopy + (RateEnvelopeInput.Timing.time solver V +
    (step solver (BernsteinTiming.fixedListWidth 1 T) + 1)))
  let installWidth := affineHeightTimePolynomial solver (visitWidthCoefficients k l) (BernsteinTiming.fixedListWidth 1 T) +
    (3 * (4 * W + 7) + 3)
  (2 * B + 3 + setupPolynomial solver k l B) +
    ((C (visitDmaxCount k l) * (step solver V + (3 * (4 * U + 7) + 6)) + 1) +
      ((4 * scalarCopy + 1) + (scalar + installWidth)))

private theorem preambleClock_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    visitPreambleTime solver I hk hl ≤ eval (![visitAxisCap I, I.binaryEncoding.length] : Fin 2 → ℕ)
      (preambleClock solver I.k I.l (X 1) (X 0)) := by
  let x : Fin 2 → ℕ := ![visitAxisCap I, I.binaryEncoding.length]
  let B := dualSourceWidth I.k I.l (fieldLiteralWidth I.k I.l + 1) I.binaryEncoding.length (visitAxisCap I)
  have evalLength : eval x (X 1) = I.binaryEncoding.length := by rw [MvPolynomial.eval_X]; rfl
  have evalCap : eval x (X 0) = visitAxisCap I := by rw [MvPolynomial.eval_X]; rfl
  have evalBase : eval x (visitBaseClock I.k I.l (X 1) (X 0)) = B := by
    simpa only [evalCap, B] using visitBaseClock_eval x I (X 1) (X 0) evalLength
  have evalWidth := visitWidthClock_eval x I (X 1) (X 0) evalLength
  rw [evalCap] at evalWidth
  have prep := setupPolynomial_bound solver I hk hl x (X 1) evalLength
  change (2 * I.binaryEncoding.length + 3 + originalSetupTime solver I hk hl) +
    (visitDmaxTime solver I.k I.l B + ((4 * (3 * (4 * (2 * B + 1) + 7) + 3) + 1) +
      (visitScalarsTime solver (2 * B + 1) +
        visitWidthTime solver I.k I.l (listHeight 1 (RateEnvelopeInput.width (2 * B + 1)))
          (visitWidth I.k I.l I.binaryEncoding.length (visitAxisCap I))))) ≤ eval x _
  dsimp only [visitDmaxTime, ReducerSourceMaximum.visitTime, visitScalarsTime, visitWidthTime]
  simp only [preambleClock, map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_C, evalLength, evalBase, evalWidth,
    RateEnvelopeInput.Timing.bank_eval, RateEnvelopeInput.Timing.time_eval, fixedListWidth_eval, step_eval,
    affineHeightTimePolynomial_eval, LoadedBernsteinLiterals.budget]
  omega

private noncomputable def matrixInputs (k l : ℕ) (B S : Poly) : Fin 8 → Poly :=
  let a := physicalMatrixSetup k l
  let W := visitWidthClock k l B (2 * S)
  let H := computedFieldHeightPolynomial k l a.terminalSteps 0 a.columnSteps W (3 * S)
  let M := terminalMassHeight k l W S
  let V := S ^ dimension k l
  ![S, S, H, M, W + 6, V, 2 * V + V * (1 + 2 * V), requestCoefficientPolynomial k l (gridOperandClock k l B S) S]

private theorem evalVisitVectorCons (x : Fin 2 → ℕ) {m : ℕ} (first : Poly) (rest : Fin m → Poly) :
    (fun i => eval x (Matrix.vecCons first rest i)) =
      Matrix.vecCons (eval x first) (fun i => eval x (rest i)) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem evalVisitVectorEmpty (x : Fin 2 → ℕ) :
    (fun i => eval x ((![] : Fin 0 → Poly) i)) = (![] : Fin 0 → ℕ) := by
  funext i
  exact Fin.elim0 i

private theorem visitVectorCons_le {m a b : ℕ} {v w : Fin m → ℕ} (head : a ≤ b) (tail : ∀ i, v i ≤ w i)
    (i : Fin (m + 1)) : Matrix.vecCons a v i ≤ Matrix.vecCons b w i := by
  cases i using Fin.cases with
  | zero => exact head
  | succ j => exact tail j

private theorem matrixInputs_eval (I : RationalTwoWayInput) (S : ℕ) (i : Fin 8) :
    let a := physicalMatrixSetup I.k I.l
    let W := visitWidth I.k I.l I.binaryEncoding.length (2 * S)
    let V := S ^ dimension I.k I.l
    eval (![S, I.binaryEncoding.length] : Fin 2 → ℕ) (matrixInputs I.k I.l (X 1) (X 0) i) =
      (![S, S, computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps W (3 * S),
        BernsteinTerminalSetup.massHeight I.k I.l W S, W + 6, V, 2 * V + V * (1 + 2 * V),
        4 * bernsteinLPHeightPolynomial (dimension I.k I.l)
          (I.k + I.l + 3 * S + 2 + bernsteinComputedInputHeight I.k I.l S (I.gridOperandHeight S)) + 7] : Fin 8 → ℕ) i := by
  intro a W V
  let x : Fin 2 → ℕ := ![S, I.binaryEncoding.length]
  have hCap : eval x (X 0) = S := by rw [MvPolynomial.eval_X]; rfl
  have hLength : eval x (X 1) = I.binaryEncoding.length := by rw [MvPolynomial.eval_X]; rfl
  have hWidth : eval x (visitWidthClock I.k I.l (X 1) (2 * X 0)) = W := by
    rw [visitWidthClock_eval x I _ _ hLength]
    simp only [map_mul, map_ofNat, hCap, W]
  have hOperand : eval x (gridOperandClock I.k I.l (X 1) (X 0)) = I.gridOperandHeight S := by
    rw [gridOperandClock_eval x I _ _ hLength, hCap]
  have evaluated : (fun j => eval x (matrixInputs I.k I.l (X 1) (X 0) j)) =
      (![S, S, computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps W (3 * S),
        BernsteinTerminalSetup.massHeight I.k I.l W S, W + 6, V, 2 * V + V * (1 + 2 * V),
        4 * bernsteinLPHeightPolynomial (dimension I.k I.l)
          (I.k + I.l + 3 * S + 2 + bernsteinComputedInputHeight I.k I.l S (I.gridOperandHeight S)) + 7] : Fin 8 → ℕ) := by
    simp only [matrixInputs, evalVisitVectorCons, evalVisitVectorEmpty, computedFieldHeightPolynomial_eval,
      terminalMassHeight_eval, requestCoefficientPolynomial_eval, map_add, map_mul, map_one, map_ofNat, map_pow,
      hWidth, hOperand, hCap, a, V]
  exact congrFun evaluated i

/-- The whole original-input grid visit is bounded by a fixed natural
polynomial of the mesh cap and original input length. -/
noncomputable def coreClock (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) : Poly :=
  let B := X 1
  let S := X 0
  aeval (![2 * S, B] : Fin 2 → Poly) (preambleClock solver k l (X 1) (X 0)) +
    aeval (![visitWidthClock k l B (2 * S), 3 * S] : Fin 2 → Poly) (headerClock solver k l (X 0) (X 1)) +
    aeval (matrixInputs k l B S) (originalMatrixClockPolynomial solver k l ix iy)

private theorem eval_substitute {σ : Type} (x : Fin 2 → ℕ) (f : σ → Poly) (p : MvPolynomial σ ℕ) :
    eval x (aeval f p) = eval (fun i => eval x (f i)) p := by
  simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.comp_aeval_apply f (MvPolynomial.aeval x) p

theorem visitCoreTime_le_clock (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    {S : ℕ} (grid : I.GridMeshBound S) (hg : p ∈ I.penaltyGrid)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ₁ : I.tolerance ≤ 1) :
    visitCoreTime solver I ix iy p ≤ eval (![S, I.binaryEncoding.length] : Fin 2 → ℕ)
      (coreClock solver I.k I.l ix iy) := by
  let b := I.binaryEncoding.length
  let x : Fin 2 → ℕ := ![S, b]
  let hk := Nat.zero_lt_of_lt ix.isLt
  let hl := Nat.zero_lt_of_lt iy.isLt
  let a := physicalMatrixSetup I.k I.l
  let e := physicalFields I.k I.l
  let q := visitAxisCap I
  let W := visitWidth I.k I.l b q
  let W' := visitWidth I.k I.l b (2 * S)
  let r := visitMesh I p
  let T := r.n + r.N + r.J
  let h := computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps W T
  let m := BernsteinTerminalSetup.massHeight I.k I.l W r.N
  let bits := binaryPrecision (I.envelopeTolerance / 64)
  let lp := I.programAt p
  have count : q ≤ 2 * S := visitAxisCap_le grid
  have W_le : W ≤ W' := by
    unfold W W'
    rw [visitWidth_formula, visitWidth_formula, dualSourceWidth_eq, dualSourceWidth_eq]
    unfold RationalTwoWayInput.gridOperandHeight
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 count) _) _) _) _)
  obtain ⟨pos₁, pos₂⟩ := I.interiorBudget_pos hk hl hD hγ
  obtain ⟨left, right⟩ := Finset.mem_product.mp hg
  have cutoff : 0 ≤ I.penaltyCutoff := zero_le_one.trans (RateEnvelopeInput.cutoff_ge_one I)
  have exactMesh : r = I.meshesAt p := visitMesh_eq I p hk hl hd
    (Rat.cast_nonneg.mp (rationalDualGrid_nonneg cutoff pos₁ left))
    (Rat.cast_nonneg.mp (rationalDualGrid_nonneg cutoff pos₂ right)) hγ hγ₁
  have hn : 2 ≤ r.n := (congrArg RationalBernsteinMeshes.n exactMesh).symm ▸ I.meshesAt_degree p
  obtain ⟨nd, nN, nJ⟩ := grid.mesh p hg
  rw [← congrArg RationalBernsteinMeshes.n exactMesh] at nd
  rw [← congrArg RationalBernsteinMeshes.N exactMesh] at nN
  rw [← congrArg RationalBernsteinMeshes.J exactMesh] at nJ
  have hDegree : r.n ≤ S := (Nat.le_succ _).trans nd
  have hGrid : r.N ≤ S := (Nat.le_succ _).trans nN
  have hDirections : r.J ≤ S := by omega
  have T_le : T ≤ 3 * S := by
    have total : T ≤ S + S + S := Nat.add_le_add (Nat.add_le_add hDegree hGrid) hDirections
    omega
  have h_le : h ≤ computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps W' (3 * S) := by
    unfold h
    rw [computedFieldHeight_formula, computedFieldHeight_formula]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add W_le T_le) 1)) _
  have m_le : m ≤ BernsteinTerminalSetup.massHeight I.k I.l W' S := by
    unfold m BernsteinTerminalSetup.massHeight BernsteinTerminalEntropy.massWidth
    have gridWidth := Nat.mul_le_mul_left (I.k + I.l + 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hGrid) 1)
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add W_le gridWidth) 1)) W_le) 8
  obtain ⟨_, _, εWidth, _, _⟩ := I.gridOperand_heights hg
    ((Nat.le_succ _).trans grid.axis₁) ((Nat.le_succ _).trans grid.axis₂)
  have bits_le : bits ≤ W' + 6 := by
    change binaryPrecision (I.envelopeTolerance / 64) ≤ _
    apply BernsteinTerminalPrecision.bits_bound (RateEnvelopeInput.epsilon_bounds I hk hl hγ hγ₁).1
    apply εWidth.mono
    change I.gridOperandHeight S ≤ visitWidth I.k I.l I.binaryEncoding.length (2 * S)
    rw [visitWidth_formula, dualSourceWidth_eq]
    unfold RationalTwoWayInput.gridOperandHeight
    simp [visitWidthFactor, RateEnvelopeInput.code]
    omega
  obtain ⟨vars, rows, widths⟩ := grid.program_sizes hγ hg
  let actual : Fin 8 → ℕ := ![r.n, r.n - 2, h, m, bits, lp.numVariables, lp.numConstraints, lp.maxBitLength]
  let bound := fun j => eval x (matrixInputs I.k I.l (X 1) (X 0) j)
  have all (j : Fin 8) : actual j ≤ bound j := by
    change actual j ≤ eval (![S, I.binaryEncoding.length] : Fin 2 → ℕ) _
    rw [matrixInputs_eval]
    exact visitVectorCons_le hDegree (visitVectorCons_le ((Nat.sub_le r.n 2).trans hDegree)
      (visitVectorCons_le h_le (visitVectorCons_le m_le (visitVectorCons_le bits_le
        (visitVectorCons_le vars (visitVectorCons_le rows (visitVectorCons_le widths
          (fun j : Fin 0 => Fin.elim0 j)))))))) j
  have matrixBound := originalMatrixStreamClock_bound solver I.k I.l ix iy r.n h m bits hn lp x
    (matrixInputs I.k I.l (X 1) (X 0)) all
  have prepBound := (preambleClock_le solver I hk hl).trans
    (timing_eval_mono (preambleClock solver I.k I.l (X 1) (X 0))
      (x := (![q, b] : Fin 2 → ℕ)) (y := (![2 * S, b] : Fin 2 → ℕ))
      (visitVectorCons_le count (visitVectorCons_le le_rfl (fun i : Fin 0 => Fin.elim0 i))))
  have headerBound := timing_eval_mono (headerClock solver I.k I.l (X 0) (X 1))
    (x := (![W, T] : Fin 2 → ℕ)) (y := (![W', 3 * S] : Fin 2 → ℕ))
    (visitVectorCons_le W_le (visitVectorCons_le T_le (fun i : Fin 0 => Fin.elim0 i)))
  have evalScale : eval x (X 0) = S := by rw [MvPolynomial.eval_X]; rfl
  have evalLength : eval x (X 1) = b := by rw [MvPolynomial.eval_X]; rfl
  have evalWidth : eval x (visitWidthClock I.k I.l (X 1) (2 * X 0)) = W' := by
    rw [visitWidthClock_eval x I _ _ evalLength]
    simp only [map_mul, map_ofNat, evalScale, W', b]
  have preEq :
      (fun i => eval x ((![2 * X 0, X 1] : Fin 2 → Poly) i)) = (![2 * S, b] : Fin 2 → ℕ) := by
    simp only [evalVisitVectorCons, evalVisitVectorEmpty, map_mul, map_ofNat, evalScale, evalLength]
  have headEq :
      (fun i => eval x ((![visitWidthClock I.k I.l (X 1) (2 * X 0), 3 * X 0] : Fin 2 → Poly) i)) =
        (![W', 3 * S] : Fin 2 → ℕ) := by
    simp only [evalVisitVectorCons, evalVisitVectorEmpty, map_mul, map_ofNat, evalScale, evalWidth]
  let matrixPart := solveMatrixTime solver (visit e) lp
    (fieldWidth solver e ix iy r.n h m bits) (fieldTime solver e ix iy r.n h m bits)
  let prepCost := eval (![2 * S, b] : Fin 2 → ℕ) (preambleClock solver I.k I.l (X 1) (X 0))
  let headerCost := eval (![W', 3 * S] : Fin 2 → ℕ) (headerClock solver I.k I.l (X 0) (X 1))
  let matrixCost := eval x (aeval (matrixInputs I.k I.l (X 1) (X 0)) (originalMatrixClockPolynomial solver I.k I.l ix iy))
  have matrixParts : visitMatrixTime solver I p W ix iy =
      eval (![W, T] : Fin 2 → ℕ) (headerClock solver I.k I.l (X 0) (X 1)) + matrixPart := by
    rw [headerClock_eval]
    simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, visitMatrixTime, matrixPart,
      a, e, r, T, h, m, bits, lp, Nat.add_assoc]
  have matrixBudget : visitMatrixTime solver I p W ix iy ≤ headerCost + matrixCost := by
    rw [matrixParts]
    exact Nat.add_le_add headerBound matrixBound
  have total : visitCoreTime solver I ix iy p ≤ (prepCost + headerCost) + matrixCost := by
    unfold visitCoreTime
    exact (Nat.add_le_add prepBound matrixBudget).trans_eq (Nat.add_assoc prepCost headerCost matrixCost).symm
  change _ ≤ eval x (coreClock solver I.k I.l ix iy)
  unfold coreClock
  simp only [map_add, eval_substitute, preEq, headEq]
  simpa only [prepCost, headerCost, matrixCost, eval_substitute] using total

noncomputable def visitClock (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) : Poly :=
  let core := coreClock solver k l ix iy
  let H := RateReplyReduce.heightClock solver k l (X 0) (X 1)
  let tm := (visitCoreRoutine solver k l ix iy).machine RateReplyFromSource.inputTape
    (.inr (.inl RateReplyClient.Tape.word))
  core + ((2 * (4 * H + 7) + 3) +
    (C (Fintype.card (SourceTrack solver k l)) * (core * C (tm2PushBound tm) + 1) + 1))

theorem visitTime_le_clock (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l)
    {S : ℕ} (grid : I.GridMeshBound S)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ₁ : I.tolerance ≤ 1) :
    visitTime solver I ix iy (I.gridFoldOperandHeight solver S) ≤
      eval (![S, I.binaryEncoding.length] : Fin 2 → ℕ) (visitClock solver I.k I.l ix iy) := by
  let x : Fin 2 → ℕ := ![S, I.binaryEncoding.length]
  have cap : visitCoreCap solver I ix iy ≤ eval x (coreClock solver I.k I.l ix iy) :=
    Finset.sup_le (fun p hp => visitCoreTime_le_clock solver I ix iy p grid hp hd hD hγ hγ₁)
  have height_eq : eval x (RateReplyReduce.heightClock solver I.k I.l (X 0) (X 1)) =
      I.gridFoldOperandHeight solver S := by
    simpa [x] using RateReplyReduce.heightClock_eval solver I x (X 0) (X 1) (by simp [x])
  change _ ≤ eval x (visitClock solver I.k I.l ix iy)
  unfold visitTime visitClock
  simp only [map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_C, visitPrivateTapeCount, height_eq]
  exact Nat.add_le_add cap (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) 1)) 1) _)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
