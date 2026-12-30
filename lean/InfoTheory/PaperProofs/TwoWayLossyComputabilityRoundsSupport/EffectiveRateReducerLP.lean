import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDualPostprocess
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBitBudget

/-! # An exact constant-size LP for one rate-estimator reply -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open scoped BigOperators

/-- All variable fields of one reducer visit. The source/mesh producer supplies
the cut-set and penalty fields, and the dispatcher supplies the LP reply. -/
inductive RateVisitField
  | multiplier | cutSet | targetOne | targetTwo | penaltyOne | penaltyTwo | reply | previous
  deriving DecidableEq

/-- Each coefficient is a literal or a signed copy of an existing input field. -/
inductive RateVisitEntry
  | zero | one | negOne
  | copy (field : RateVisitField) (negate : Bool)
  deriving DecidableEq

namespace RateVisitEntry

def value (fields : RateVisitField → ℚ) : RateVisitEntry → ℚ
  | .zero => 0
  | .one => 1
  | .negOne => -1
  | .copy field false => fields field
  | .copy field true => -fields field

end RateVisitEntry

structure RateReducerVisit where
  multiplier : ℚ
  cutSet : ℚ
  targets : ℚ × ℚ
  penalties : ℚ × ℚ
  reply : ℚ
  previous : Option ℚ

namespace RateReducerVisit

def field (v : RateReducerVisit) : RateVisitField → ℚ
  | .multiplier => v.multiplier
  | .cutSet => v.cutSet
  | .targetOne => v.targets.1
  | .targetTwo => v.targets.2
  | .penaltyOne => v.penalties.1
  | .penaltyTwo => v.penalties.2
  | .reply => v.reply
  | .previous => v.previous.getD 0

private def matrix (hasPrevious : Bool) : Fin 8 → Fin 4 → RateVisitEntry :=
  ![![.one, .zero, .zero, .zero], ![.negOne, .zero, .zero, .zero],
    ![.zero, .one, .zero, .zero], ![.zero, .negOne, .zero, .zero],
    ![.zero, .zero, .one, .zero], ![.zero, .zero, .negOne, .zero],
    ![.copy .multiplier true, .copy .targetOne true, .copy .targetTwo true, .negOne],
    ![.zero, .zero, .zero, if hasPrevious then .negOne else .zero]]

private def rightHandSide : Fin 8 → RateVisitEntry :=
  ![.copy .reply false, .copy .reply true, .copy .penaltyOne false, .copy .penaltyOne true,
    .copy .penaltyTwo false, .copy .penaltyTwo true, .copy .cutSet true, .copy .previous true]

private def objective : Fin 4 → RateVisitEntry := ![.zero, .zero, .zero, .one]

/-- The first three variables are pinned to the reply and the two penalty
coordinates. The fourth is the least upper bound of the new score and, when
present, the previous score. For the first reply the last row reads zero ≤ zero. -/
def program (v : RateReducerVisit) : EncodedRationalLP where
  numVariables := 4
  numConstraints := 8
  coef i j := (matrix v.previous.isSome i j).value v.field
  rhs i := (rightHandSide i).value v.field
  objective j := (objective j).value v.field

/-- Exact field-copy order for the binary LP encoding. -/
def entrySchedule (hasPrevious : Bool) : List RateVisitEntry :=
  List.ofFn objective ++ (List.ofFn fun i => List.ofFn (matrix hasPrevious i) ++ [rightHandSide i]).flatten

theorem program_encode (v : RateReducerVisit) :
    v.program.encode = encodeSizedNat 4 ++ encodeSizedNat 8 ++
      (entrySchedule v.previous.isSome).flatMap (encodeRational ∘ RateVisitEntry.value v.field) := by
  have entries : v.program.entries = (entrySchedule v.previous.isSome).map
      (RateVisitEntry.value v.field) := by
    simp [EncodedRationalLP.entries, program, entrySchedule]
  rw [EncodedRationalLP.encode, entries, List.flatMap_map]
  rfl

def score (v : RateReducerVisit) : ℚ :=
  (rationalDualCandidate v.multiplier v.cutSet v.targets (v.penalties, v.reply)).value

def update (v : RateReducerVisit) : ℚ := v.previous.elim v.score (max v.score)

private theorem feasible_iff (v : RateReducerVisit) (x : Fin 4 → ℝ) :
    v.program.feasible x ↔ x 0 = v.reply ∧ x 1 = v.penalties.1 ∧ x 2 = v.penalties.2 ∧
      (v.score : ℝ) ≤ x 3 ∧ ∀ q ∈ v.previous, (q : ℝ) ≤ x 3 := by
  change (∀ i : Fin 8, (∑ j : Fin 4, ((matrix v.previous.isSome i j).value v.field : ℝ) *
    x j) ≤ ((rightHandSide i).value v.field : ℝ)) ↔ _
  rcases v with ⟨K, CP, D, lam, q, previous⟩
  cases previous <;>
    simp [matrix, rightHandSide, field, RateVisitEntry.value, score, rationalDualCandidate_value,
      Fin.forall_fin_succ, Fin.sum_univ_succ]
  all_goals
    constructor
    · rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅, rest⟩
      have hq : x 0 = ↑q := by linarith
      have hPenalty₁ : x 1 = ↑lam.1 := by linarith
      have hPenalty₂ : x 2 = ↑lam.2 := by linarith
      refine ⟨hq, hPenalty₁, hPenalty₂, ?_⟩
      simp only [hq, hPenalty₁, hPenalty₂] at rest
      first
      | nlinarith
      | exact ⟨by nlinarith [rest.1], by linarith [rest.2]⟩
    · rintro ⟨hq, hPenalty₁, hPenalty₂, hscore⟩
      simp only [hq, hPenalty₁, hPenalty₂]
      repeat' apply And.intro
      all_goals linarith

private theorem objective_eq (v : RateReducerVisit) (x : Fin 4 → ℝ) :
    EncodedRationalLP.affineValue v.program.objective x = x 3 := by
  change (∑ j : Fin 4, ((objective j).value v.field : ℝ) * x j) = x 3
  simp [objective, RateVisitEntry.value, Fin.sum_univ_succ]

private theorem update_le_iff (v : RateReducerVisit) (x : ℝ) :
    (v.update : ℝ) ≤ x ↔ (v.score : ℝ) ≤ x ∧ ∀ q ∈ v.previous, (q : ℝ) ≤ x := by
  rcases v with ⟨K, CP, D, lam, q, previous⟩
  cases previous <;> simp [update, Rat.cast_max, max_le_iff]

theorem program_optimal (v : RateReducerVisit) : v.program.hasOptimalValue v.update := by
  constructor
  · let witness : Fin 4 → ℝ := ![v.reply, v.penalties.1, v.penalties.2, v.update]
    refine ⟨witness, (v.feasible_iff witness).mpr ?_, ?_⟩
    · have h := (v.update_le_iff (v.update : ℝ)).mp le_rfl
      exact ⟨rfl, rfl, rfl, h⟩
    · rw [objective_eq]
      rfl
  · intro x hx
    change Fin 4 → ℝ at x
    rw [objective_eq]
    exact (v.update_le_iff (x 3)).mpr (v.feasible_iff x |>.mp hx).2.2.2

theorem program_feasible (v : RateReducerVisit) : ∃ x, v.program.feasible x := by
  obtain ⟨⟨x, hx, _⟩, _⟩ := v.program_optimal
  exact ⟨x, hx⟩

theorem program_bounded (v : RateReducerVisit) : v.program.objectiveBoundedBelow := by
  obtain ⟨_, optimal⟩ := v.program_optimal
  refine ⟨(v.update : ℝ), ?_⟩
  rintro _ ⟨x, hf, rfl⟩
  exact optimal x hf

theorem solve_program (v : RateReducerVisit) (solver : KhachiyanBinarySolver) :
    solver.solve v.program = v.update := by
  have a := solver.correct v.program v.program_feasible v.program_bounded
  exact_mod_cast (EncodedRationalLP.optimalValue_eq_sInf a).trans
    (EncodedRationalLP.optimalValue_eq_sInf v.program_optimal).symm

private theorem entry_size (v : RateReducerVisit) (B : ℕ) (hB : 7 ≤ B)
    (h : ∀ s, (encodeRational (v.field s)).length ≤ B) (entry : RateVisitEntry) :
    (encodeRational (entry.value v.field)).length ≤ B := by
  cases entry with
  | zero => exact le_trans (by decide : (encodeRational (0 : ℚ)).length ≤ 7) hB
  | one => exact le_trans (by decide : (encodeRational (1 : ℚ)).length ≤ 7) hB
  | negOne => exact le_trans (by decide : (encodeRational (-1 : ℚ)).length ≤ 7) hB
  | copy s sign => cases sign <;> simpa [RateVisitEntry.value, encodeRational_length] using h s

theorem program_width (v : RateReducerVisit) (B : ℕ) (hB : 7 ≤ B)
    (h : ∀ s, (encodeRational (v.field s)).length ≤ B) : v.program.maxBitLength ≤ B :=
  v.program.maxBitLength_le (fun i j => v.entry_size B hB h (matrix v.previous.isSome i j))
    (fun i => v.entry_size B hB h (rightHandSide i))
    (fun j => v.entry_size B hB h (objective j))

theorem program_length (v : RateReducerVisit) (B : ℕ) (hB : 7 ≤ B)
    (h : ∀ s, (encodeRational (v.field s)).length ≤ B) :
    v.program.encode.length ≤ 26 + 44 * B := by
  have hb : v.program.encode.length ≤ 26 + 44 * v.program.maxBitLength := v.program.encoded_length_le
  have hWidth := v.program_width B hB h
  omega

/-- The same binary solver executes the reducer update. Its extra cost is charged
per visit at the largest encoded field length. -/
def solveProgramInTime (v : RateReducerVisit) (solver : KhachiyanBinarySolver)
    (B : ℕ) (hB : 7 ≤ B) (h : ∀ s, (encodeRational (v.field s)).length ≤ B) :
    Turing.TM2OutputsInTime solver.machine.tm
      (v.program.encode.map solver.machine.inputAlphabet.symm)
      (some ((encodeRational v.update).map solver.machine.outputAlphabet.symm))
      (solver.prefactor * (B + 13) ^ solver.degree) := by
  have run := solver.outputsInTime v.program v.program_feasible v.program_bounded
  rw [v.solve_program solver] at run
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
    have hw := v.program_width B hB h
    change 4 + 8 + v.program.maxBitLength + 1 ≤ B + 13
    omega) _)

end RateReducerVisit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
