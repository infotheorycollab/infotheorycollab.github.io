import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvatureExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Polynomial budgets for the physical Bernstein curvature coefficient -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

open BernsteinCurvatureExecution

private noncomputable def listWidth (count : ℕ) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := MvPolynomial.C (2 ^ count) * (B + 1)

private theorem listWidth_eval (inputs : σ → ℕ) (count : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (listWidth count B) = listHeight count (MvPolynomial.eval inputs B) := by
  simp [listWidth, listHeight]

private noncomputable def shiftWidth (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  scalarHeight BernsteinWeight.code.length n (listWidth 3 B)

private theorem shiftWidth_eval (inputs : σ → ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (shiftWidth n B) =
      BernsteinShiftedWeight.width (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [shiftWidth, BernsteinShiftedWeight.width, scalarHeight_eval, listWidth_eval]

private noncomputable def shiftTime (solver : KhachiyanBinarySolver) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  (3 * step solver (listWidth 3 B) + 1) +
    (MvPolynomial.C BernsteinWeight.code.length * phase solver n (shiftWidth n B) + 1 + 3 + 3)

private theorem shiftTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (shiftTime solver n B) =
      BernsteinShiftedWeight.time solver (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [shiftTime, BernsteinShiftedWeight.time, step_eval, phase_eval, listWidth_eval, shiftWidth_eval]
  rfl

private noncomputable def visitWidth (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  listWidth 1 (shiftWidth n (listWidth 5 B))

private theorem visitWidth_eval (inputs : σ → ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (visitWidth n B) =
      BernsteinStencilVisit.width (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [visitWidth, BernsteinStencilVisit.width, listWidth_eval, shiftWidth_eval]

private noncomputable def visitTime (solver : KhachiyanBinarySolver) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  (5 * step solver (listWidth 5 B) + 1) +
    (shiftTime solver n (listWidth 5 B) + (step solver (visitWidth n B) + 1))

private theorem visitTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (visitTime solver n B) =
      BernsteinStencilVisit.time solver (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [visitTime, BernsteinStencilVisit.time, step_eval, listWidth_eval, shiftTime_eval, visitWidth_eval,
    BernsteinStencilVisit.width]

private noncomputable def tripletWidth (n : MvPolynomial σ ℕ) : ℕ → MvPolynomial σ ℕ → MvPolynomial σ ℕ
  | 0, B => B
  | count + 1, B => tripletWidth n count (visitWidth n B)

private noncomputable def tripletTime (solver : KhachiyanBinarySolver) (n : MvPolynomial σ ℕ) : ℕ → MvPolynomial σ ℕ → MvPolynomial σ ℕ
  | 0, _ => 1
  | count + 1, B => visitTime solver n B + tripletTime solver n count (visitWidth n B)

private theorem tripletWidth_eval (inputs : σ → ℕ) (n : MvPolynomial σ ℕ) (count : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (tripletWidth n count B) =
      BernsteinStencilVisit.visitWidth (MvPolynomial.eval inputs n) count (MvPolynomial.eval inputs B) := by
  induction count generalizing B with
  | zero => rfl
  | succ count ih => simp [tripletWidth, BernsteinStencilVisit.visitWidth, ih, visitWidth_eval]

private theorem tripletTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (n : MvPolynomial σ ℕ)
    (count : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (tripletTime solver n count B) =
      BernsteinStencilVisit.visitTime solver (MvPolynomial.eval inputs n) count (MvPolynomial.eval inputs B) := by
  induction count generalizing B with
  | zero => simp [tripletTime, BernsteinStencilVisit.visitTime]
  | succ count ih => simp [tripletTime, BernsteinStencilVisit.visitTime, ih, visitTime_eval, visitWidth_eval]

private noncomputable def stencilWidth (kind : BernsteinStencilWeight.Order) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  listWidth (BernsteinStencilArithmetic.code kind).length (listWidth 3 (B + tripletWidth n 3 B))

private theorem stencilWidth_eval (inputs : σ → ℕ) (kind : BernsteinStencilWeight.Order) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (stencilWidth kind n B) =
      BernsteinStencilWeight.width kind (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [stencilWidth, BernsteinStencilWeight.width, listWidth_eval, tripletWidth_eval]
  rfl

private noncomputable def stencilTime (solver : KhachiyanBinarySolver) (kind : BernsteinStencilWeight.Order)
    (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  tripletTime solver n 3 B +
    ((3 * step solver (listWidth 3 (B + tripletWidth n 3 B)) + 1) +
      (MvPolynomial.C (BernsteinStencilArithmetic.code kind).length * step solver (stencilWidth kind n B) + 1))

private theorem stencilTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ)
    (kind : BernsteinStencilWeight.Order) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (stencilTime solver kind n B) =
      BernsteinStencilWeight.time solver kind (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [stencilTime, BernsteinStencilWeight.time, step_eval, listWidth_eval, tripletTime_eval, tripletWidth_eval,
    stencilWidth_eval]
  rfl

private noncomputable def factorWidth (kind : BernsteinStencilWeight.Order) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let H := listWidth 9 B
  listWidth 1 (H + stencilWidth kind n H)

private theorem factorWidth_eval (inputs : σ → ℕ) (kind : BernsteinStencilWeight.Order) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (factorWidth kind n B) =
      siteWidth kind (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [factorWidth, siteWidth, evaluatedWidth, prepareWidth, listWidth_eval, stencilWidth_eval]

private noncomputable def factorTime (solver : KhachiyanBinarySolver) (kind : BernsteinStencilWeight.Order)
    (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  (9 * step solver (listWidth 9 B) + 1) +
    (stencilTime solver kind n (listWidth 9 B) + (step solver (factorWidth kind n B) + 1))

private theorem factorTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ)
    (kind : BernsteinStencilWeight.Order) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (factorTime solver kind n B) =
      siteTime solver kind (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [factorTime, siteTime, prepareWidth, listWidth_eval, step_eval, stencilTime_eval, factorWidth_eval]

variable {d b : ℕ}

private noncomputable def lowered (ι : Fin b → Fin d) (p : Site d b) (M : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  M + MvPolynomial.C (2 - (drop ι p).val)

private theorem lowered_eval (inputs : σ → ℕ) (ι : Fin b → Fin d) (p : Site d b)
    {n : ℕ} (hn : 2 ≤ n) {M : MvPolynomial σ ℕ} (hm : MvPolynomial.eval inputs M = n - 2) :
    MvPolynomial.eval inputs (lowered ι p M) = reduced n ι p := by
  simp [lowered, hm, reduced_eq hn]

private noncomputable def curvatureTraceWidth (ι : Fin b → Fin d) (M : MvPolynomial σ ℕ) :
    List (Site d b) → MvPolynomial σ ℕ → MvPolynomial σ ℕ
  | [], B => B
  | p :: tail, B => curvatureTraceWidth ι M tail (factorWidth (kind ι p) (lowered ι p M) B)

private noncomputable def curvatureTraceTime (solver : KhachiyanBinarySolver) (ι : Fin b → Fin d) (M : MvPolynomial σ ℕ) :
    List (Site d b) → MvPolynomial σ ℕ → MvPolynomial σ ℕ
  | [], _ => 1
  | p :: tail, B =>
    factorTime solver (kind ι p) (lowered ι p M) B +
      curvatureTraceTime solver ι M tail (factorWidth (kind ι p) (lowered ι p M) B)

private theorem curvatureTraceWidth_eval (inputs : σ → ℕ) (ι : Fin b → Fin d)
    {n : ℕ} (hn : 2 ≤ n) {M : MvPolynomial σ ℕ} (hm : MvPolynomial.eval inputs M = n - 2)
    (order : List (Site d b)) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (curvatureTraceWidth ι M order B) =
      traceWidth ι n order (MvPolynomial.eval inputs B) := by
  induction order generalizing B with
  | nil => rfl
  | cons p tail ih =>
    simp [curvatureTraceWidth, traceWidth, ih, factorWidth_eval, lowered_eval inputs ι p hn hm]

private theorem curvatureTraceTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ)
    (ι : Fin b → Fin d) {n : ℕ} (hn : 2 ≤ n) {M : MvPolynomial σ ℕ} (hm : MvPolynomial.eval inputs M = n - 2)
    (order : List (Site d b)) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (curvatureTraceTime solver ι M order B) =
      traceTime solver ι n order (MvPolynomial.eval inputs B) := by
  induction order generalizing B with
  | nil => simp [curvatureTraceTime, traceTime]
  | cons p tail ih =>
    simp [curvatureTraceTime, traceTime, ih, factorWidth_eval, factorTime_eval, lowered_eval inputs ι p hn hm]

private noncomputable def curvatureReadyWidth (ι : Fin b → Fin d) (M B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  listWidth b (curvatureTraceWidth ι M (sites d b) B)

private theorem curvatureReadyWidth_eval (inputs : σ → ℕ) (ι : Fin b → Fin d)
    {n : ℕ} (hn : 2 ≤ n) {M : MvPolynomial σ ℕ} (hm : MvPolynomial.eval inputs M = n - 2) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (curvatureReadyWidth ι M B) =
      readyWidth ι n (MvPolynomial.eval inputs B) := by
  simp [curvatureReadyWidth, readyWidth, listWidth_eval, curvatureTraceWidth_eval inputs ι hn hm]

/-- Exact width polynomial in the shifted degree and input width. -/
noncomputable def curvatureBank (ι : Fin b → Fin d) (M B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let H := curvatureReadyWidth ι M B
  H + listWidth (BernsteinCurvatureContraction.code d b).length H

/-- Exact transition budget polynomial for either fixed alphabet block. -/
noncomputable def curvatureTime (solver : KhachiyanBinarySolver) (ι : Fin b → Fin d) (M B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let H := curvatureReadyWidth ι M B
  let length := (BernsteinCurvatureContraction.code d b).length
  curvatureTraceTime solver ι M (sites d b) B +
    ((MvPolynomial.C b * step solver H + 1) +
      (MvPolynomial.C length * step solver (listWidth length H) + 1))

theorem curvatureBank_eval (inputs : σ → ℕ) (ι : Fin b → Fin d)
    {n : ℕ} (hn : 2 ≤ n) {M : MvPolynomial σ ℕ} (hm : MvPolynomial.eval inputs M = n - 2) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (curvatureBank ι M B) =
      width ι n (MvPolynomial.eval inputs B) := by
  simp [curvatureBank, width, listWidth_eval, curvatureReadyWidth_eval inputs ι hn hm]

theorem curvatureTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (ι : Fin b → Fin d)
    {n : ℕ} (hn : 2 ≤ n) {M : MvPolynomial σ ℕ} (hm : MvPolynomial.eval inputs M = n - 2) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (curvatureTime solver ι M B) =
      time solver ι n (MvPolynomial.eval inputs B) := by
  simp [curvatureTime, time, step_eval, listWidth_eval, curvatureReadyWidth_eval inputs ι hn hm,
    curvatureTraceTime_eval solver inputs ι hn hm]

private theorem eval_mono_nat (p : MvPolynomial σ ℕ) {x y : σ → ℕ} (h : ∀ i, x i ≤ y i) :
    MvPolynomial.eval x p ≤ MvPolynomial.eval y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa only [map_add] using Nat.add_le_add hp hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using Nat.mul_le_mul hp (h i)

/-- Evaluating the same polynomial at larger bounds for the unshifted degree
and the loaded height also bounds the time and height of the physical run. -/
theorem curvature_bounds (solver : KhachiyanBinarySolver) (ι : Fin b → Fin d)
    {n B N H : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hBH : B ≤ H) :
    time solver ι n B ≤ MvPolynomial.eval ![N, H]
      (curvatureTime solver ι (MvPolynomial.X 0) (MvPolynomial.X 1)) ∧
    width ι n B ≤ MvPolynomial.eval ![N, H]
      (curvatureBank ι (MvPolynomial.X 0) (MvPolynomial.X 1)) := by
  have h (i : Fin 2) : (![n - 2, B] : Fin 2 → ℕ) i ≤ (![N, H] : Fin 2 → ℕ) i := by
    fin_cases i
    · exact (Nat.sub_le _ _).trans hnN
    · exact hBH
  constructor
  · have ht := eval_mono_nat (curvatureTime solver ι (MvPolynomial.X 0) (MvPolynomial.X 1)) h
    simpa [curvatureTime_eval solver ![n - 2, B] ι hn (M := MvPolynomial.X 0) (by simp)] using ht
  · have hb := eval_mono_nat (curvatureBank ι (MvPolynomial.X 0) (MvPolynomial.X 1)) h
    simpa [curvatureBank_eval ![n - 2, B] ι hn (M := MvPolynomial.X 0) (by simp)] using hb

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
