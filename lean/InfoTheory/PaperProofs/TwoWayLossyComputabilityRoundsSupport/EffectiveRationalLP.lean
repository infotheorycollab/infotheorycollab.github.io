import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Rat.Cast.Order

/-!
# Binary-encoded rational linear programming

The cited polynomial LP theorem is used through a machine acting on encoded matrices and
returning the rational optimal objective value. Its correctness is stated over real feasible
vectors, so it applies to the real Bernstein witness.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open scoped BigOperators

/-- A self-delimiting binary encoding with length linear in the bit length of the natural. -/
def encodeSizedNat (n : ℕ) : List Bool :=
  let bits := Computability.encodeNat n
  List.replicate bits.length true ++ [false] ++ bits

/-- Encode a signed reduced numerator and a positive denominator. -/
def encodeRational (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (encodeSizedNat q.num.natAbs ++ encodeSizedNat q.den)

/-- A program minimizing a linear objective subject to weak linear inequalities. -/
structure EncodedRationalLP where
  numVariables : ℕ
  numConstraints : ℕ
  coef : Fin numConstraints → Fin numVariables → ℚ
  rhs : Fin numConstraints → ℚ
  objective : Fin numVariables → ℚ

namespace EncodedRationalLP

def entries (P : EncodedRationalLP) : List ℚ :=
  List.ofFn P.objective ++
    (List.ofFn fun i => List.ofFn (P.coef i) ++ [P.rhs i]).flatten

def encode (P : EncodedRationalLP) : List Bool :=
  encodeSizedNat P.numVariables ++ encodeSizedNat P.numConstraints ++ P.entries.flatMap encodeRational

def maxBitLength (P : EncodedRationalLP) : ℕ :=
  P.entries.foldl (fun m q => max m (encodeRational q).length) 0

def affineValue {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * x i

def feasible (P : EncodedRationalLP) (x : Fin P.numVariables → ℝ) : Prop :=
  ∀ i, affineValue (P.coef i) x ≤ (P.rhs i : ℝ)

def objectiveBoundedBelow (P : EncodedRationalLP) : Prop :=
  BddBelow {v | ∃ x, P.feasible x ∧ v = affineValue P.objective x}

def hasOptimalValue (P : EncodedRationalLP) (q : ℚ) : Prop :=
  (∃ x, P.feasible x ∧ affineValue P.objective x = (q : ℝ)) ∧
    ∀ x, P.feasible x → (q : ℝ) ≤ affineValue P.objective x

theorem optimalValue_eq_sInf {P : EncodedRationalLP} {q : ℚ} (hq : P.hasOptimalValue q) :
    (q : ℝ) = sInf {v | ∃ x, P.feasible x ∧ v = affineValue P.objective x} := by
  obtain ⟨⟨x, hx, hxq⟩, hleast⟩ := hq
  have hmem : (q : ℝ) ∈ {v | ∃ x, P.feasible x ∧ v = affineValue P.objective x} :=
    ⟨x, hx, hxq.symm⟩
  have hb : ∀ y ∈ {v | ∃ x, P.feasible x ∧ v = affineValue P.objective x}, (q : ℝ) ≤ y := by
    rintro _ ⟨x', hx', rfl⟩
    exact hleast x' hx'
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hb) (csInf_le ⟨_, hb⟩ hmem)

end EncodedRationalLP

/-- The exact rational LP optimization consequence of Khachiyan (1980, §6), stated in a
binary Turing machine model. The output and time bound concern the same machine. -/
structure KhachiyanBinarySolver where
  machine : Turing.TM2ComputableAux Bool Bool
  solve : EncodedRationalLP → ℚ
  prefactor : ℕ
  degree : ℕ
  prefactor_pos : 0 < prefactor
  correct : ∀ P : EncodedRationalLP, (∃ x, P.feasible x) →
    P.objectiveBoundedBelow → P.hasOptimalValue (solve P)
  outputsInTime : ∀ P : EncodedRationalLP, (∃ x, P.feasible x) →
    P.objectiveBoundedBelow →
      Turing.TM2OutputsInTime machine.tm
        (P.encode.map machine.inputAlphabet.symm)
        (some ((encodeRational (solve P)).map machine.outputAlphabet.symm))
        (prefactor * (P.numVariables + P.numConstraints + P.maxBitLength + 1) ^ degree)

def KhachiyanBinarySolver.halts (solver : KhachiyanBinarySolver) (P : EncodedRationalLP)
    (hF : ∃ x, P.feasible x) (hB : P.objectiveBoundedBelow) :
    Turing.TM2Outputs solver.machine.tm
      (P.encode.map solver.machine.inputAlphabet.symm)
      (some ((encodeRational (solver.solve P)).map solver.machine.outputAlphabet.symm)) :=
  (solver.outputsInTime P hF hB).toTM2Outputs

/-- Sum of the guaranteed step bounds for the LP solver calls on a finite grid. -/
def KhachiyanBinarySolver.batchStepBound {α : Type} (solver : KhachiyanBinarySolver)
    (grid : Finset α) (program : α → EncodedRationalLP) : ℕ :=
  ∑ g ∈ grid, solver.prefactor * ((program g).numVariables + (program g).numConstraints +
    (program g).maxBitLength + 1) ^ solver.degree

theorem KhachiyanBinarySolver.batchStepBound_le {α : Type} (solver : KhachiyanBinarySolver)
    (grid : Finset α) (program : α → EncodedRationalLP) {vars constraints bits : ℕ}
    (h : ∀ g ∈ grid, (program g).numVariables ≤ vars ∧
        (program g).numConstraints ≤ constraints ∧ (program g).maxBitLength ≤ bits) :
    solver.batchStepBound grid program ≤
      grid.card * (solver.prefactor * (vars + constraints + bits + 1) ^ solver.degree) := by
  unfold KhachiyanBinarySolver.batchStepBound
  calc _ ≤ ∑ _ ∈ grid, solver.prefactor * (vars + constraints + bits + 1) ^ solver.degree := by
        refine Finset.sum_le_sum fun g hg => ?_
        obtain ⟨hv, hc, hb⟩ := h g hg
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by simp

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
