import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveCountedRationalLoop
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterSequence
import Mathlib.Algebra.Order.Floor.Semiring

/-! # An exact rational-register ceiling for Bernstein mesh selection -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.MeshCeiling

open StateTransition Turing TimedTransducer
open RationalPrimitiveTemplate (operands)

/-- Three distinct cells hold the integer candidate, the remaining amount and one. -/
structure Cells (R : Type) where
  candidate : R
  residual : R
  one : R
  candidate_ne_residual : candidate ≠ residual
  candidate_ne_one : candidate ≠ one
  residual_ne_one : residual ≠ one

variable {R : Type}

private def increment (cells : Cells R) : Instruction R :=
  ⟨.add, cells.candidate, cells.one, cells.candidate⟩

private def decrement (cells : Cells R) : Instruction R :=
  ⟨.sub, cells.residual, cells.one, cells.residual⟩

variable [DecidableEq R]

private def advance (cells : Cells R) (s : RegisterState R) : RegisterState R :=
  (s.next (increment cells)).next (decrement cells)

/-- Register state after each increment and residual subtraction. -/
def trajectory (cells : Cells R) (s : RegisterState R) : ℕ → RegisterState R
  | 0 => s
  | n + 1 => advance cells (trajectory cells s n)

private theorem increment_candidate (cells : Cells R) (s : RegisterState R) :
    (s.next (increment cells)).bank cells.candidate = s.bank cells.candidate + s.bank cells.one := by
  exact (increment cells).execute_destination s.bank

private theorem increment_residual (cells : Cells R) (s : RegisterState R) :
    (s.next (increment cells)).bank cells.residual = s.bank cells.residual :=
  (increment cells).execute_other s.bank cells.candidate_ne_residual.symm

private theorem increment_one (cells : Cells R) (s : RegisterState R) :
    (s.next (increment cells)).bank cells.one = s.bank cells.one :=
  (increment cells).execute_other s.bank cells.candidate_ne_one.symm

private theorem advance_candidate (cells : Cells R) (s : RegisterState R) :
    (advance cells s).bank cells.candidate = s.bank cells.candidate + s.bank cells.one := by
  have h := (decrement cells).execute_other (s.next (increment cells)).bank cells.candidate_ne_residual
  exact h.trans (increment_candidate cells s)

private theorem advance_residual (cells : Cells R) (s : RegisterState R) :
    (advance cells s).bank cells.residual = s.bank cells.residual - s.bank cells.one := by
  simp [advance, RegisterState.next, decrement, increment, Instruction.execute, AtanhOperation.eval,
    cells.candidate_ne_residual.symm, cells.candidate_ne_one.symm]

private theorem advance_one (cells : Cells R) (s : RegisterState R) :
    (advance cells s).bank cells.one = s.bank cells.one := by
  have h := (decrement cells).execute_other (s.next (increment cells)).bank cells.residual_ne_one.symm
  exact h.trans (increment_one cells s)

theorem trajectory_values (cells : Cells R) (s : RegisterState R)
    (hZero : s.bank cells.candidate = 0) (hOne : s.bank cells.one = 1) (i : ℕ) :
    let v := trajectory cells s i
    v.bank cells.candidate = (i : ℚ) ∧
      v.bank cells.residual = s.bank cells.residual - (i : ℚ) ∧ v.bank cells.one = 1 := by
  induction i with
  | zero => simp [trajectory, hZero, hOne]
  | succ i ih =>
    obtain ⟨hc, hr, hOne'⟩ := ih
    simp only [trajectory, advance_candidate, advance_residual, advance_one, hc, hr, hOne', Nat.cast_succ]
    exact ⟨trivial, by ring, trivial⟩

theorem trajectory_preserves (cells : Cells R) (s : RegisterState R) {r : R}
    (hc : r ≠ cells.candidate) (hr : r ≠ cells.residual) (i : ℕ) :
    (trajectory cells s i).bank r = s.bank r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact ((decrement cells).execute_other ((trajectory cells s i).next (increment cells)).bank hr).trans
      (((increment cells).execute_other (trajectory cells s i).bank hc).trans ih)

private theorem candidate_height {i S : ℕ} (hi : i ≤ S) : BernsteinRatHeight (i : ℚ) S :=
  BernsteinRatHeight.natCast (hi.trans ((Nat.lt_two_pow_self (n := S)).le))

private theorem encoded_length_le {q : ℚ} {H : ℕ} (hq : BernsteinRatHeight q H) :
    (encodeRational q).length ≤ 4 * H + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using hq.bitLength_le

theorem trajectory_held_lengths (cells : Cells R) (s : RegisterState R)
    (hZero : s.bank cells.candidate = 0) (hOne : s.bank cells.one = 1) {H S i : ℕ}
    (hi : i ≤ S) (hInput : BernsteinRatHeight (s.bank cells.residual) H)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * (H + S + 1) + 7) (side : Bool) :
    ((trajectory cells s i).held side).length ≤ 4 * (H + S + 1) + 7 := by
  cases i with
  | zero => exact hHeld side
  | succ i =>
    obtain ⟨_, hr, hone⟩ := trajectory_values cells s hZero hOne i
    have hNat := candidate_height (show i ≤ S by omega)
    let before := trajectory cells s i
    change (operands (encodeRational ((before.next (increment cells)).bank cells.residual))
      (encodeRational ((before.next (increment cells)).bank cells.one)) side).length ≤ _
    rw [increment_residual, increment_one]
    cases side
    · change (encodeRational (before.bank cells.residual)).length ≤ _
      exact encoded_length_le (show BernsteinRatHeight (before.bank cells.residual) _ by
        rw [show before.bank cells.residual = _ from hr]
        exact hInput.sub hNat)
    · change (encodeRational (before.bank cells.one)).length ≤ _
      exact encoded_length_le (show BernsteinRatHeight (before.bank cells.one) _ by
        rw [show before.bank cells.one = 1 from hone]
        exact BernsteinRatHeight.one.mono (Nat.zero_le _))

theorem trajectory_height (cells : Cells R) (s : RegisterState R)
    (hZero : s.bank cells.candidate = 0) (hOne : s.bank cells.one = 1) {H S i : ℕ}
    (hi : i ≤ S) (hInput : ∀ r, BernsteinRatHeight (s.bank r) H) (r : R) :
    BernsteinRatHeight ((trajectory cells s i).bank r) (H + S + 1) := by
  obtain ⟨hc, hr, _⟩ := trajectory_values cells s hZero hOne i
  have hNat := candidate_height hi
  by_cases hCandidate : r = cells.candidate
  · subst r
    rw [hc]
    exact hNat.mono (by omega)
  · by_cases hResidual : r = cells.residual
    · subst r
      rw [hr]
      exact (hInput cells.residual).sub hNat
    · rw [trajectory_preserves cells s hCandidate hResidual]
      exact (hInput r).mono (by omega)

variable [Fintype R]

private def visit (solver : KhachiyanBinarySolver) (cells : Cells R) : Routine (Alphabet solver R) :=
  (compileInstruction solver (increment cells)).followedBy (compileInstruction solver (decrement cells))

private def visitCost (solver : KhachiyanBinarySolver) (cells : Cells R) (B : ℕ) (s : RegisterState R) : ℕ :=
  instructionCost solver B (increment cells) s +
    instructionCost solver B (decrement cells) (s.next (increment cells))

omit [Fintype R] in
private theorem visit_fits (cells : Cells R) (s : RegisterState R)
    (hZero : s.bank cells.candidate = 0) (hOne : s.bank cells.one = 1) {H S i : ℕ}
    (hi : i ≤ S) (hInput : BernsteinRatHeight (s.bank cells.residual) H)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * (H + S + 1) + 7) :
    let v := trajectory cells s i
    Fits (H + S + 1) (increment cells) v ∧ Fits (H + S + 1) (decrement cells) (v.next (increment cells)) := by
  let v := trajectory cells s i
  obtain ⟨hc, hr, hone⟩ := trajectory_values cells s hZero hOne i
  have hNat := candidate_height hi
  have hcH : BernsteinRatHeight (v.bank cells.candidate) (H + S + 1) := by
    rw [show v.bank cells.candidate = _ from hc]
    exact hNat.mono (by omega)
  have hOneH : BernsteinRatHeight (v.bank cells.one) (H + S + 1) := by
    rw [show v.bank cells.one = 1 from hone]
    exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  have hrH : BernsteinRatHeight ((v.next (increment cells)).bank cells.residual) (H + S + 1) := by
    rw [increment_residual, show v.bank cells.residual = _ from hr]
    exact hInput.sub hNat
  have hOneH' : BernsteinRatHeight ((v.next (increment cells)).bank cells.one) (H + S + 1) := by
    rw [increment_one]
    exact hOneH
  refine ⟨⟨hcH, hOneH, hcH, trajectory_held_lengths cells s hZero hOne hi hInput hHeld⟩,
    ⟨hrH, hOneH', hrH, ?_⟩⟩
  intro side
  cases side
  · exact encoded_length_le hcH
  · exact encoded_length_le hOneH

private def visitInTime (solver : KhachiyanBinarySolver) (cells : Cells R) (s : RegisterState R)
    {B : ℕ} (hInc : Fits B (increment cells) s) (hDec : Fits B (decrement cells) (s.next (increment cells))) :
    (visit solver cells).Runs (memory solver s) (memory solver (advance cells s)) (visitCost solver cells B s) :=
  Routine.followedByInTime _ _ (instructionInTime solver _ _ hInc.1 hInc.2.1)
    (instructionInTime solver _ _ hDec.1 hDec.2.1)

/-- The same finite control increments the candidate until the residual is nonpositive. -/
def routine (solver : KhachiyanBinarySolver) (cells : Cells R) : Routine (Alphabet solver R) :=
  CountedLoop.routine (visit solver cells) (slot cells.residual) (Equiv.refl Bool)

set_option maxHeartbeats 600000 in
/-- Execute an exact ceiling with canonical rational registers. The number of
increments is bounded by the supplied numeric bound, even when the register word is short. -/
def inTime (solver : KhachiyanBinarySolver) (cells : Cells R) (s : RegisterState R)
    (hZero : s.bank cells.candidate = 0) (hOne : s.bank cells.one = 1) {H S : ℕ}
    (hInput : BernsteinRatHeight (s.bank cells.residual) H)
    (hCeil : Nat.ceil (s.bank cells.residual) ≤ S)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * (H + S + 1) + 7) :
    (routine solver cells).Runs (memory solver s)
      (memory solver (trajectory cells s (Nat.ceil (s.bank cells.residual))))
      (S * (2 + 2 * stepBudget solver (H + S + 1)) + 2) := by
  let q := s.bank cells.residual
  let n := Nat.ceil q
  let state (i : ℕ) := trajectory cells s (n - i)
  let value (i : ℕ) := q - ((n - i : ℕ) : ℚ)
  let time (i : ℕ) := visitCost solver cells (H + S + 1) (state (i + 1))
  have hStop : value 0 ≤ 0 := by
    change q - ((n - 0 : ℕ) : ℚ) ≤ 0
    simpa only [Nat.sub_zero] using sub_nonpos.mpr (Nat.le_ceil q)
  have hGuard : ∀ i < n, 0 < value (i + 1) := by
    intro i hi
    change 0 < q - ((n - (i + 1) : ℕ) : ℚ)
    apply sub_pos.mpr
    by_contra! h
    have h' : n ≤ n - (i + 1) := Nat.ceil_le.mpr h
    omega
  have hWord (i : ℕ) (_hi : i ≤ n) :
      memory solver (state i) (slot cells.residual) = (encodeRational (value i)).map (Equiv.refl Bool).symm := by
    have h := (trajectory_values cells s hZero hOne (n - i)).2.1
    change encodeRational ((state i).bank cells.residual) = (encodeRational (value i)).map id
    rw [List.map_id, show (state i).bank cells.residual = value i from h]
  have hFits (i : ℕ) :
      Fits (H + S + 1) (increment cells) (state (i + 1)) ∧
      Fits (H + S + 1) (decrement cells) ((state (i + 1)).next (increment cells)) :=
    visit_fits cells s hZero hOne
      (show n - (i + 1) ≤ S from (Nat.sub_le n (i + 1)).trans hCeil) hInput hHeld
  have hVisit (i : ℕ) (hi : i < n) :
      (visit solver cells).Runs (memory solver (state (i + 1))) (memory solver (state i)) (time i) := by
    have h : n - i = n - (i + 1) + 1 := by omega
    have hState : state i = advance cells (state (i + 1)) := by
      change trajectory cells s (n - i) = _
      rw [h, trajectory]
    rw [hState]
    exact visitInTime solver cells _ (hFits i).1 (hFits i).2
  have hCost (i : ℕ) (_ : i < n) : time i ≤ 2 * stepBudget solver (H + S + 1) := by
    have h := Nat.add_le_add (instructionCost_le solver (hFits i).1) (instructionCost_le solver (hFits i).2)
    simpa only [time, visitCost, two_mul] using h
  have h := CountedLoop.inTimeWithPositiveGuard (visit solver cells) (slot cells.residual) (Equiv.refl Bool)
    (fun i => memory solver (state i)) value time n (2 * stepBudget solver (H + S + 1))
    hStop hGuard hWord hVisit hCost
  have h' := enlargeTime h (Nat.add_le_add_right (Nat.mul_le_mul_right _ hCeil) 2)
  change (CountedLoop.routine (visit solver cells) (slot cells.residual) (Equiv.refl Bool)).Runs
    (memory solver s) (memory solver (trajectory cells s n)) _
  simpa only [state, Nat.sub_self, Nat.sub_zero, trajectory] using h'

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.MeshCeiling
