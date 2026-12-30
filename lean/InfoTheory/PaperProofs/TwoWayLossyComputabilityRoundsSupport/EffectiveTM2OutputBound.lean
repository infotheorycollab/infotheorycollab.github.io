import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBitBudget
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Bounds on the output length of a finite-stack binary computation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Turing

/-- Number of pushes on the longest executed branch of one labeled statement. -/
private def statementPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ next => statementPushBound next + 1
  | .peek _ _ next => statementPushBound next
  | .pop _ _ next => statementPushBound next
  | .load _ next => statementPushBound next
  | .branch _ left right => max (statementPushBound left) (statementPushBound right)
  | .goto _ | .halt => 0

private theorem stepAux_stackLength_le {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} (statement : Turing.TM2.Stmt Γ Λ σ) (state : σ)
    (contents : ∀ k, List (Γ k)) (outputStack : K) :
    ((Turing.TM2.stepAux statement state contents).stk outputStack).length ≤
      (contents outputStack).length + statementPushBound statement := by
  induction statement generalizing state contents with
  | push k f next ih =>
    rw [Turing.TM2.stepAux.eq_1, statementPushBound]
    refine (ih state _).trans ?_
    by_cases h : outputStack = k
    · subst outputStack
      simp
      omega
    · simp [Function.update_of_ne h]
  | peek k f next ih =>
    simpa only [Turing.TM2.stepAux.eq_2, statementPushBound] using
      ih (f state (contents k).head?) contents
  | pop k f next ih =>
    rw [Turing.TM2.stepAux.eq_3, statementPushBound]
    refine (ih (f state (contents k).head?) _).trans ?_
    by_cases h : outputStack = k
    · subst outputStack
      simp [List.length_tail]
    · simp [Function.update_of_ne h]
  | load f next ih =>
    simpa only [Turing.TM2.stepAux.eq_4, statementPushBound] using ih (f state) contents
  | branch f left right hLeft hRight =>
    cases h : f state
    · simpa only [Turing.TM2.stepAux.eq_5, h, Bool.cond_false, statementPushBound] using
        (hRight state contents).trans (Nat.add_le_add_left (le_max_right (statementPushBound left) _) _)
    · simpa only [Turing.TM2.stepAux.eq_5, h, Bool.cond_true, statementPushBound] using
        (hLeft state contents).trans (Nat.add_le_add_left (le_max_left _ (statementPushBound right)) _)
  | goto f => simp [Turing.TM2.stepAux, statementPushBound]
  | halt => simp [Turing.TM2.stepAux, statementPushBound]

/-- One label transition can add at most this many symbols to any one stack. -/
def tm2PushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun label => statementPushBound (tm.m label))

private theorem tm2_step_stackLength_le (tm : FinTM2) {before after : tm.Cfg}
    (h : tm.step before = some after) (outputStack : tm.K) :
    (after.stk outputStack).length ≤ (before.stk outputStack).length + tm2PushBound tm := by
  rcases before with ⟨label, state, contents⟩
  cases label with
  | none => simp at h
  | some label =>
    simp at h
    have hAfter := Option.some.inj h
    subst after
    refine (stepAux_stackLength_le (tm.m label) state contents outputStack).trans ?_
    apply Nat.add_le_add_left
    let _ := tm.ΛFin
    exact Finset.le_sup (f := fun index => statementPushBound (tm.m index)) (Finset.mem_univ label)

private theorem tm2_iterate_stackLength_le (tm : FinTM2) (when : ℕ)
    {before after : tm.Cfg} (h : (flip bind tm.step)^[when] (some before) = some after)
    (outputStack : tm.K) :
    (after.stk outputStack).length ≤
      (before.stk outputStack).length + when * tm2PushBound tm := by
  induction when generalizing after with
  | zero =>
    have heq : before = after := Option.some.inj h
    subst after
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hMid : (flip bind tm.step)^[n] (some before) with
    | none =>
      rw [hMid] at h
      contradiction
    | some middle =>
      rw [hMid] at h
      change tm.step middle = some after at h
      have hBefore := ih hMid
      have hAfter := tm2_step_stackLength_le tm h outputStack
      rw [Nat.succ_mul]
      omega

/-- The bound on pushes per transition controls every endpoint tape,
including the working tapes of a routine that has yet to clear them. -/
theorem tm2_stack_length_le_of_time (tm : FinTM2) {before after : tm.Cfg} {time : ℕ}
    (run : StateTransition.EvalsToInTime tm.step before (some after) time) (t : tm.K) :
    (after.stk t).length ≤ (before.stk t).length + time * tm2PushBound tm := by
  exact (tm2_iterate_stackLength_le tm run.steps run.evals_in_steps t).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ run.steps_le_m) _)

private theorem list_length_cast {K : Type} {Γ : K → Type} {a b : K} (h : a = b)
    (xs : List (Γ b)) : (cast (congrArg (fun k => List (Γ k)) h.symm) xs).length = xs.length := by
  subst a
  rfl

/-- A machine produces at most its input length plus the maximum number of pushes per
label transition times the number of transitions. This covers a shared input/output stack. -/
theorem tm2_output_length_le_of_time (tm : FinTM2)
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) (time : ℕ)
    (run : TM2OutputsInTime tm input (some output) time) :
    output.length ≤ input.length + time * tm2PushBound tm := by
  have hRun : (flip bind tm.step)^[run.steps] (some (initList tm input)) =
      some (haltList tm output) := run.evals_in_steps
  have hLength := tm2_iterate_stackLength_le tm run.steps hRun tm.k₁
  have hOutput : ((haltList tm output).stk tm.k₁).length = output.length := by
    simp [haltList]
  have hInput : ((initList tm input).stk tm.k₁).length ≤ input.length := by
    unfold initList
    dsimp only
    split
    next h => exact le_of_eq (list_length_cast (Γ := tm.Γ) h input)
    next _ => simp
  rw [hOutput] at hLength
  exact hLength.trans (Nat.add_le_add hInput (Nat.mul_le_mul_right _ run.steps_le_m))

/-- The actual binary encoding length bounds the heights of both rational components. -/
theorem bernsteinRatHeight_of_binary_length {q : ℚ} {B : ℕ}
    (h : (encodeRational q).length ≤ B) : BernsteinRatHeight q B := by
  rw [encodeRational_length] at h
  have hNum : Nat.clog 2 (q.num.natAbs + 1) ≤ B := by omega
  have hDen : Nat.clog 2 (q.den + 1) ≤ B := by omega
  exact ⟨(Nat.le_succ _).trans ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) hNum)),
    (Nat.le_succ _).trans ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) hDen))⟩

/-- The LP machine's processed input length and label-step bound control the exact
rational reply height available to the dual-grid fold. -/
theorem KhachiyanBinarySolver.rational_height_le (solver : KhachiyanBinarySolver)
    (program : EncodedRationalLP) (hFeasible : ∃ x, program.feasible x)
    (hBounded : program.objectiveBoundedBelow) :
    BernsteinRatHeight (solver.solve program)
      (program.encode.length +
        (solver.prefactor * (program.numVariables + program.numConstraints +
          program.maxBitLength + 1) ^ solver.degree) * tm2PushBound solver.machine.tm) := by
  apply bernsteinRatHeight_of_binary_length
  simpa only [List.length_map] using tm2_output_length_le_of_time solver.machine.tm _ _ _
    (solver.outputsInTime program hFeasible hBounded)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
