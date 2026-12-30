import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalClockPieces

/-! # A polynomial in the original binary length and the scalar Bernstein cap -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open InfoTheory Turing TimedTransducer LPFieldProducer
open scoped BigOperators
open BernsteinFieldBank (dimension)
open BernsteinFieldBank.Prefix
open BernsteinTiming (Poly step step_eval fixedListWidth fixedListWidth_eval)
open MvPolynomial (C X eval aeval)

private theorem fieldHeight_mono_mesh (k l terminalSteps columnSteps B : ℕ) {P Q : ℕ} (h : P ≤ Q) :
    computedFieldHeight k l terminalSteps 0 columnSteps B P ≤
      computedFieldHeight k l terminalSteps 0 columnSteps B Q := by
  rw [computedFieldHeight_formula, computedFieldHeight_formula]
  gcongr

private theorem massHeight_mono_grid (k l B : ℕ) {N S : ℕ} (h : N ≤ S) :
    BernsteinTerminalSetup.massHeight k l B N ≤ BernsteinTerminalSetup.massHeight k l B S := by
  unfold BernsteinTerminalSetup.massHeight BernsteinTerminalEntropy.massWidth
  gcongr

private theorem haltCost_mono (B push : ℕ) {keys count t T : ℕ} (hKeys : keys ≤ count) (hTime : t ≤ T) :
    1 + (t + (keys * (B + t * push + 1) + 1)) ≤ 1 + (T + (count * (B + T * push + 1) + 1)) := by
  gcongr

private theorem clockVectorCons_le {m a b : ℕ} {v w : Fin m → ℕ} (head : a ≤ b) (tail : ∀ i, v i ≤ w i)
    (i : Fin (m + 1)) : Matrix.vecCons a v i ≤ Matrix.vecCons b w i := by
  cases i using Fin.cases with
  | zero => exact head
  | succ j => exact tail j

section

attribute [local irreducible] physicalMatrixSetup

set_option maxHeartbeats 1000000 in
theorem originalRunTime_le_clock (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (ix : Fin I.k) (iy : Fin I.l) (hn : 2 ≤ (originalBernsteinMesh I hk hl).n)
    (hε : 0 < I.tolerance) (S : ℕ)
    (hDegree : (originalBernsteinMesh I hk hl).n ≤ S)
    (hGrid : (originalBernsteinMesh I hk hl).N ≤ S)
    (hDirection : (originalBernsteinMesh I hk hl).J ≤ S)
    (hVars : (originalMatrix I hk hl hn).toEncoded.numVariables ≤ S ^ dimension I.k I.l)
    (hRows : (originalMatrix I hk hl hn).toEncoded.numConstraints ≤
      let V := S ^ dimension I.k I.l
      2 * V + V * (1 + 2 * V))
    (hBits : (originalMatrix I hk hl hn).toEncoded.maxBitLength ≤
      4 * bernsteinLPHeightPolynomial (dimension I.k I.l)
        (I.k + I.l + 3 * S + 2 + bernsteinComputedInputHeight I.k I.l S I.binaryEncoding.length) + 7) :
    originalRunTime solver I hk hl ix iy hn ≤
      eval (![I.binaryEncoding.length, S] : Fin 2 → ℕ) (originalClock solver I.k I.l ix iy) := by
  let lp := (originalMatrix I hk hl hn).toEncoded
  let e := physicalFields I.k I.l
  let a := physicalMatrixSetup I.k I.l
  let r := originalBernsteinMesh I hk hl
  let len := I.binaryEncoding.length
  let B := initialWidth I.k I.l len
  let P := r.n + r.N + r.J
  let H := computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps B P
  let mass := BernsteinTerminalSetup.massHeight I.k I.l B r.N
  let bits := binaryPrecision (I.tolerance / 64)
  let y : Fin 2 → ℕ := ![len, S]
  let actual : Fin 8 → ℕ := ![r.n, r.n - 2, H, mass, bits, lp.numVariables, lp.numConstraints, lp.maxBitLength]
  have P_le : P ≤ 3 * S := by
    have sum_le : P ≤ S + S + S := Nat.add_le_add (Nat.add_le_add hDegree hGrid) hDirection
    omega
  obtain ⟨_, _, _, _, _, hTolWidth⟩ := I.binaryInput_heights
  have H_bound : H ≤ computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps B (3 * S) :=
    fieldHeight_mono_mesh I.k I.l a.terminalSteps a.columnSteps B P_le
  have mass_bound : mass ≤ BernsteinTerminalSetup.massHeight I.k I.l B S :=
    massHeight_mono_grid I.k I.l B hGrid
  have bits_bound : bits ≤ len + 6 := BernsteinTerminalPrecision.bits_bound hε hTolWidth
  have allBound (i : Fin 8) : actual i ≤ eval y (originalMatrixClockInputs I.k I.l (X 0) (X 1) i) := by
    change actual i ≤ eval (![len, S] : Fin 2 → ℕ) _
    rw [originalMatrixClockInputs_eval]
    exact clockVectorCons_le hDegree (clockVectorCons_le ((Nat.sub_le r.n 2).trans hDegree)
      (clockVectorCons_le H_bound (clockVectorCons_le mass_bound (clockVectorCons_le bits_bound
        (clockVectorCons_le hVars (clockVectorCons_le hRows (clockVectorCons_le hBits
          (fun j : Fin 0 => Fin.elim0 j)))))))) i
  let matrixPart := solveMatrixTime solver (visit e) lp
    (fieldWidth solver e ix iy r.n H mass bits) (fieldTime solver e ix iy r.n H mass bits)
  have matrixTime := originalMatrixStreamClock_bound solver I.k I.l ix iy r.n H mass bits hn lp y
    (originalMatrixClockInputs I.k I.l (X 0) (X 1)) allBound
  have prefixBound := ReducerEntropyLayout.Timing.timing_eval_mono
    (prefixPolynomial solver I.k I.l (X 0) (X 1))
    (x := (![len, P] : Fin 2 → ℕ)) (y := (![len, 3 * S] : Fin 2 → ℕ))
    (clockVectorCons_le le_rfl (clockVectorCons_le P_le (fun i : Fin 0 => Fin.elim0 i)))
  have prefixSubstitution :
      eval y (prefixPolynomial solver I.k I.l (X 0) (3 * X 1)) =
        eval (![len, 3 * S] : Fin 2 → ℕ) (prefixPolynomial solver I.k I.l (X 0) (X 1)) := by
    simp only [prefixPolynomial, affineHeightTimePolynomial_eval, fixedListWidth_eval, step_eval, headerClock_eval,
      widthPolynomial_eval, y, map_add, map_mul, map_ofNat, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have setupBound := setupPolynomial_bound solver I hk hl y (X 0) (by simp [y, len])
  let setup := eval y (setupPolynomial solver I.k I.l (X 0))
  let prefixCost := eval y (prefixPolynomial solver I.k I.l (X 0) (3 * X 1))
  let matrix := eval y (aeval (originalMatrixClockInputs I.k I.l (X 0) (X 1)) (originalMatrixClockPolynomial solver I.k I.l ix iy))
  have matrixTime_parts : originalMatrixTime solver I hk hl ix iy hn =
      eval (![len, P] : Fin 2 → ℕ) (prefixPolynomial solver I.k I.l (X 0) (X 1)) + matrixPart := by
    rw [prefixPolynomial_eval]
    simp only [originalMatrixTime, matrixPart, a, e, B, len, r, P, H, mass, bits, lp, Nat.add_assoc]
  have coreBound : originalSetupTime solver I hk hl + originalMatrixTime solver I hk hl ix iy hn ≤
      setup + prefixCost + matrix := by
    rw [matrixTime_parts, Nat.add_assoc]
    exact Nat.add_le_add setupBound (Nat.add_le_add (prefixBound.trans_eq prefixSubstitution.symm) matrixTime)
  unfold originalRunTime originalClock TimedRoutineHalt.time TimedRoutineHalt.stackCap
  simp only [map_add, map_mul, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C]
  change _ ≤ 1 + ((setup + prefixCost + matrix) + (_ * (len + (setup + prefixCost + matrix) * _ + 1) + 1))
  exact haltCost_mono _ _ (TimedRoutineHalt.keys_length_le (originalOutput solver I.k I.l)) coreBound

end

private theorem eval_le_real_eval {σ : Type} (p : MvPolynomial σ ℕ) {a : σ → ℕ} {b : σ → ℝ}
    (h : ∀ i, (a i : ℝ) ≤ b i) :
    (eval a p : ℝ) ≤ MvPolynomial.eval₂ (Nat.castRingHom ℝ) b p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa only [map_add, Nat.cast_add, MvPolynomial.eval₂_add] using add_le_add hp hq
  | mul_X p i hp =>
    simpa only [map_mul, Nat.cast_mul, MvPolynomial.eval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
      (mul_le_mul hp (h i) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hp))

/-- The first two arguments are inverse tolerance and the slope parameter.
The third is the complete binary input length. -/
noncomputable def originalPrintedClock (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l)
    (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  let cap := C c * ((X 1 + 9) * X 0) ^ 43 + 1
  MvPolynomial.eval₂ (C.comp (Nat.castRingHom ℝ)) ![X 2, cap] (originalClock solver k l ix iy)

private theorem originalPrintedClock_bound (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l)
    {c A ε : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hε : 0 < ε) (B : ℕ) :
    (eval (![B, Nat.ceil (c * ((A + 9) / ε) ^ 43)] : Fin 2 → ℕ) (originalClock solver k l ix iy) : ℝ) ≤
    eval (![ε⁻¹, A, B] : Fin 3 → ℝ) (originalPrintedClock solver k l ix iy c) := by
  let x : Fin 3 → ℝ := ![ε⁻¹, A, B]
  let p := originalClock solver k l ix iy
  change _ ≤ eval x (originalPrintedClock solver k l ix iy c)
  rw [originalPrintedClock, MvPolynomial.eval_eval₂]
  have hom : (eval x).comp (C.comp (Nat.castRingHom ℝ)) = Nat.castRingHom ℝ := by
    apply RingHom.ext
    intro n
    simp
  rw [hom]
  apply eval_le_real_eval p
  intro i
  fin_cases i
  · simp [x]
  · have nonnegative : 0 ≤ c * ((A + 9) / ε) ^ 43 := by positivity
    simpa [x, div_eq_mul_inv] using (Nat.ceil_lt_add_one nonnegative).le

/-- The printed Bernstein LP has the one-sided envelope guarantee, and one
fixed finite machine computes its optimum from the original rational words in
time polynomial in inverse tolerance, the slope parameter, and input length. -/
theorem theorem4_original_input_bernstein_lp {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (_hk : I.k = k) (_hl : I.l = l)
      (hki : 0 < I.k) (hli : 0 < I.l) (hD : 0 ≤ I.D) (hε : 0 < I.tolerance) (hε₁ : I.tolerance ≤ 1)
      (hp : ∀ i, 0 ≤ I.p i) (hp₁ : ∑ i, I.p i = 1)
      (hx : ∀ x y, 0 ≤ I.d₁ x y) (hy : ∀ x y, 0 ≤ I.d₂ x y)
      (hdiagx : ∀ x, I.d₁ x x = 0) (hdiagy : ∀ y, I.d₂ y y = 0),
    letI : Nonempty (Fin I.k) := ⟨⟨0, hki⟩⟩
    letI : Nonempty (Fin I.l) := ⟨⟨0, hli⟩⟩
    let ix : Fin I.k := ⟨0, hki⟩
    let iy : Fin I.l := ⟨0, hli⟩
    let G := sconc (terminalReward (probDistOfRationals I.p hp hp₁)
      (fun x y => (I.d₁ x y : ℝ)) (fun x y => (I.d₂ x y : ℝ))
      ((I.D.1 : ℝ), (I.D.2 : ℝ))) ProbDist.uniform ProbDist.uniform
    let A := A0Const (Fin I.k) (Fin I.l) (rationalBernsteinDistortionMax hki I.d₁ : ℝ)
      (rationalBernsteinDistortionMax hli I.d₂ : ℝ) ((I.D.1 : ℝ), (I.D.2 : ℝ))
    let S := Nat.ceil (C * ((A + 9) / (I.tolerance : ℝ)) ^ 43)
    let B := I.binaryEncoding.length
    let dim := (I.k - 1) + (I.l - 1)
    let V := S ^ dim
    let R := 2 * V + V * (1 + 2 * V)
    let W := 4 * bernsteinLPHeightPolynomial dim
      (I.k + I.l + 3 * S + 2 + bernsteinComputedInputHeight I.k I.l S B) + 7
    let r := originalBernsteinMesh I hki hli
    ∃ hn : 2 ≤ r.n,
      let lp := (originalMatrix I hki hli hn).toEncoded
      let L := solver.solve lp
      (∃ c, lp.feasible c) ∧ (L : ℝ) = (originalMatrix I hki hli hn).value ∧
      G ≤ (L : ℝ) ∧ (L : ℝ) ≤ G + (5 / 8 : ℝ) * (I.tolerance : ℝ) ∧ (L : ℝ) < G + (I.tolerance : ℝ) ∧
      lp.numVariables ≤ V ∧ lp.numConstraints ≤ R ∧ lp.maxBitLength ≤ W ∧
      let n := eval (![B, S] : Fin 2 → ℕ) (originalClock solver I.k I.l ix iy)
      Nonempty (TM2OutputsInTime (originalMachine solver I.k I.l ix iy) I.binaryEncoding
        (some ((encodeRational L).map solver.machine.outputAlphabet.symm)) n) ∧
      (n : ℝ) ≤ eval (![(I.tolerance : ℝ)⁻¹, A, B] : Fin 3 → ℝ) (originalPrintedClock solver I.k I.l ix iy C) := by
  obtain ⟨C, hC, proofFromOriginal⟩ := original_machine_certificate hk hl hd
  refine ⟨C, hC, ?_⟩
  intro solver I hki hli hk' hl' hD hε hε₁ hp hp₁ hx hy hdiagx hdiagy
  letI : Nonempty (Fin I.k) := ⟨⟨0, hk'⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hl'⟩⟩
  obtain ⟨hn, feasible, value, lower, upper, strict, vars, rows, width, degree, grid, directions, ⟨run⟩⟩ :=
    proofFromOriginal solver I hki hli hk' hl' hD hε hε₁ hp hp₁ hx hy hdiagx hdiagy
  refine ⟨hn, feasible, value, lower, upper, strict, vars, rows, width, ⟨enlargeTime run ?_⟩, ?_⟩
  · apply originalRunTime_le_clock _ _ _ _ _ _ _ hε _ _ _ _ vars rows width <;> omega
  · apply originalPrintedClock_bound _ _ _ _ _ (zero_le_one.trans hC) ?_ (Rat.cast_pos.mpr hε) _
    have hAlphabet : 1 ≤ (Fintype.card (Fin I.k) * Fintype.card (Fin I.l) : ℝ) := by
      simp only [Fintype.card_fin]
      exact_mod_cast Nat.mul_pos hk' hl'
    have hLog : 0 ≤ log2 (Fintype.card (Fin I.k) * Fintype.card (Fin I.l) : ℝ) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg hAlphabet) (Real.log_pos (by norm_num)).le
    have hD₁ := (hx ⟨0, hk'⟩ ⟨0, hk'⟩).trans (le_rationalBernsteinDistortionMax hk' I.d₁ _ _)
    have hD₂ := (hy ⟨0, hl'⟩ ⟨0, hl'⟩).trans (le_rationalBernsteinDistortionMax hl' I.d₂ _ _)
    unfold A0Const
    exact add_nonneg (add_nonneg hLog (mul_nonneg (Rat.cast_nonneg.mpr hD.1) (Rat.cast_nonneg.mpr hD₁)))
      (mul_nonneg (Rat.cast_nonneg.mpr hD.2) (Rat.cast_nonneg.mpr hD₂))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
