import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalLP
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalAtanhEvaluation
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Two-variable LPs for exact rational primitive operations -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open EncodedRationalLP

/-- With the first variable pinned, the second equality evaluates one
rational operator. The fields use the second input, its sign flip and fixed literals. -/
def rationalPrimitiveRelation (op : AtanhOperation) (y : ℚ) : (ℚ × ℚ) × ℚ :=
  match op with
  | .add => ((-1, 1), y)
  | .sub => ((-1, 1), -y)
  | .mul => ((-y, 1), 0)
  | .div => if y = 0 then ((0, 1), 0) else ((-1, y), 0)

/-- The two equalities are emitted as pairs of closed inequalities. -/
def rationalPrimitiveLP (op : AtanhOperation) (x y : ℚ) : EncodedRationalLP :=
  let r := rationalPrimitiveRelation op y
  { numVariables := 2
    numConstraints := 4
    objective := ![0, 1]
    coef := ![![1, 0], ![-1, 0], ![r.1.1, r.1.2], ![-r.1.1, -r.1.2]]
    rhs := ![x, -x, r.2, -r.2] }

private theorem rationalPrimitiveRelation_correct (op : AtanhOperation) (x y : ℚ) (z : ℝ) :
    let r := rationalPrimitiveRelation op y
    (r.1.1 : ℝ) * (x : ℝ) + (r.1.2 : ℝ) * z = (r.2 : ℝ) ↔
      z = (op.eval x y : ℝ) := by
  cases op with
  | add =>
    simp [rationalPrimitiveRelation, AtanhOperation.eval]
    constructor <;> intro h <;> linarith
  | sub =>
    simp [rationalPrimitiveRelation, AtanhOperation.eval]
    constructor <;> intro h <;> linarith
  | mul =>
    simp [rationalPrimitiveRelation, AtanhOperation.eval, mul_comm]
    constructor <;> intro h <;> linarith
  | div =>
    by_cases h : y = 0
    · simp [rationalPrimitiveRelation, AtanhOperation.eval, h]
    · have hy : (y : ℝ) ≠ 0 := by exact_mod_cast h
      simp only [rationalPrimitiveRelation, h, ite_false, Rat.cast_neg, Rat.cast_one,
        Rat.cast_zero, neg_mul, one_mul, AtanhOperation.eval, Rat.cast_div, eq_div_iff hy]
      constructor <;> intro h' <;> linarith only [h', mul_comm (y : ℝ) z]

private theorem primitiveAffineValue (a b : ℚ) (z : Fin 2 → ℝ) :
    affineValue ![a, b] z = (a : ℝ) * z 0 + (b : ℝ) * z 1 := by
  unfold affineValue
  rw [Fin.sum_univ_two]
  rfl

theorem rationalPrimitiveLP_feasible_iff (op : AtanhOperation) (x y : ℚ) (z : Fin 2 → ℝ) :
    (rationalPrimitiveLP op x y).feasible z ↔
      z 0 = (x : ℝ) ∧ z 1 = (op.eval x y : ℝ) := by
  let r := rationalPrimitiveRelation op y
  constructor
  · intro hz
    have h₀ := hz (0 : Fin 4)
    change affineValue ![1, 0] z ≤ (x : ℝ) at h₀
    have h₁ := hz (1 : Fin 4)
    change affineValue ![-1, 0] z ≤ ((-x : ℚ) : ℝ) at h₁
    simp only [primitiveAffineValue, Rat.cast_one, Rat.cast_zero, Rat.cast_neg, one_mul, zero_mul,
      add_zero, neg_mul] at h₀ h₁
    have hp : z 0 = (x : ℝ) := by linarith
    have h₂ := hz (2 : Fin 4)
    change affineValue ![r.1.1, r.1.2] z ≤ (r.2 : ℝ) at h₂
    have h₃ := hz (3 : Fin 4)
    change affineValue ![-r.1.1, -r.1.2] z ≤ ((-r.2 : ℚ) : ℝ) at h₃
    simp only [primitiveAffineValue, Rat.cast_neg, neg_mul] at h₂ h₃
    have hr : (r.1.1 : ℝ) * z 0 + (r.1.2 : ℝ) * z 1 = (r.2 : ℝ) := by
      linarith only [h₂, h₃]
    rw [hp] at hr
    exact ⟨hp, (rationalPrimitiveRelation_correct op x y (z 1)).mp hr⟩
  · rintro ⟨hp, hq⟩ i
    have hr : (r.1.1 : ℝ) * z 0 + (r.1.2 : ℝ) * z 1 = (r.2 : ℝ) := by
      rw [hp]
      exact (rationalPrimitiveRelation_correct op x y (z 1)).mpr hq
    fin_cases i
    · change affineValue ![1, 0] z ≤ (x : ℝ)
      simp [primitiveAffineValue, hp]
    · change affineValue ![-1, 0] z ≤ ((-x : ℚ) : ℝ)
      simp [primitiveAffineValue, hp]
    · change affineValue ![r.1.1, r.1.2] z ≤ (r.2 : ℝ)
      simpa only [primitiveAffineValue] using hr.le
    · change affineValue ![-r.1.1, -r.1.2] z ≤ ((-r.2 : ℚ) : ℝ)
      simp only [primitiveAffineValue, Rat.cast_neg, neg_mul]
      linarith only [hr]

private theorem rationalPrimitiveLP_objective (op : AtanhOperation) (x y : ℚ) (z : Fin 2 → ℝ) :
    affineValue (rationalPrimitiveLP op x y).objective z = z 1 := by
  change affineValue ![0, 1] z = z 1
  simp [primitiveAffineValue]

theorem rationalPrimitiveLP_feasible (op : AtanhOperation) (x y : ℚ) :
    ∃ z, (rationalPrimitiveLP op x y).feasible z := by
  refine ⟨![(x : ℝ), (op.eval x y : ℝ)], ?_⟩
  simp [rationalPrimitiveLP_feasible_iff]

theorem rationalPrimitiveLP_bounded (op : AtanhOperation) (x y : ℚ) :
    (rationalPrimitiveLP op x y).objectiveBoundedBelow := by
  refine ⟨(op.eval x y : ℝ), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hObj := rationalPrimitiveLP_objective op x y z
  have hResult := ((rationalPrimitiveLP_feasible_iff op x y z).mp hz).2
  exact le_of_eq (hResult.symm.trans hObj.symm)

theorem KhachiyanBinarySolver.rationalPrimitiveLP_solve (solver : KhachiyanBinarySolver)
    (op : AtanhOperation) (x y : ℚ) :
    solver.solve (rationalPrimitiveLP op x y) = op.eval x y := by
  obtain ⟨⟨z, hz, hValue⟩, _⟩ := solver.correct (rationalPrimitiveLP op x y)
    (rationalPrimitiveLP_feasible op x y) (rationalPrimitiveLP_bounded op x y)
  have hObj := rationalPrimitiveLP_objective op x y z
  have hResult := ((rationalPrimitiveLP_feasible_iff op x y z).mp hz).2
  have hExact : (solver.solve (rationalPrimitiveLP op x y) : ℝ) = (op.eval x y : ℝ) :=
    hValue.symm.trans (hObj.trans hResult)
  exact_mod_cast hExact

/-- The existing solver returns the exact primitive result on the four-row tape. -/
def KhachiyanBinarySolver.rationalPrimitiveLP_inTime (solver : KhachiyanBinarySolver)
    (op : AtanhOperation) (x y : ℚ) :
    let P := rationalPrimitiveLP op x y
    Turing.TM2OutputsInTime solver.machine.tm
      (P.encode.map solver.machine.inputAlphabet.symm)
      (some ((encodeRational (op.eval x y)).map solver.machine.outputAlphabet.symm))
      (solver.prefactor * (2 + 4 + P.maxBitLength + 1) ^ solver.degree) := by
  have h := solver.outputsInTime (rationalPrimitiveLP op x y)
    (rationalPrimitiveLP_feasible op x y) (rationalPrimitiveLP_bounded op x y)
  rw [solver.rationalPrimitiveLP_solve op x y] at h
  exact h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
