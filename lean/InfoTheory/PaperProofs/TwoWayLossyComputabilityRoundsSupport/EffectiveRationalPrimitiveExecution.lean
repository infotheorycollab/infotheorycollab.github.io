import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalPrimitiveTemplate
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition

/-! # Timed evaluation of the rational primitives from two loaded operand tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalPrimitiveTemplate

open StateTransition Turing TimedTransducer

def emitter (op : AtanhOperation) : TM2ComputableAux Bool Bool where
  tm := machine op
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

/-- Emit the exact coefficient tape, transfer it, and execute the certified LP machine. -/
def executionMachine (solver : KhachiyanBinarySolver) (op : AtanhOperation) : FinTM2 :=
  (compose (emitter op) solver.machine).tm

def executionInitial (solver : KhachiyanBinarySolver) (op : AtanhOperation) (x y : ℚ) :
    (executionMachine solver op).Cfg :=
  composePreloadedInitial (emitter op) solver.machine (initial op (encodeRational x) (encodeRational y))

def executionFinal (solver : KhachiyanBinarySolver) (op : AtanhOperation) (x y : ℚ) :
    (executionMachine solver op).Cfg :=
  composePreloadedFinal (emitter op) solver.machine
    (finished op (encodeRational x) (encodeRational y) (rationalPrimitiveLP op x y).encode)
    (haltList solver.machine.tm ((encodeRational (op.eval x y)).map solver.machine.outputAlphabet.symm))

@[simp] theorem executionInitial_operand (solver : KhachiyanBinarySolver) (op : AtanhOperation)
    (x y : ℚ) (field : Bool) :
    (executionInitial solver op x y).stk (.inl (.inl field)) =
      operands (encodeRational x) (encodeRational y) field := rfl

@[simp] theorem executionFinal_operand (solver : KhachiyanBinarySolver) (op : AtanhOperation)
    (x y : ℚ) (field : Bool) :
    (executionFinal solver op x y).stk (.inl (.inl field)) =
      operands (encodeRational x) (encodeRational y) field :=
  composePreloadedFinal_preserved (emitter op) solver.machine _ _ (.inl field) Sum.inl_ne_inr

@[simp] theorem executionFinal_output (solver : KhachiyanBinarySolver) (op : AtanhOperation) (x y : ℚ) :
    (executionFinal solver op x y).stk (executionMachine solver op).k₁ =
      (encodeRational (op.eval x y)).map solver.machine.outputAlphabet.symm := by
  change (haltList solver.machine.tm ((encodeRational (op.eval x y)).map
    solver.machine.outputAlphabet.symm)).stk solver.machine.tm.k₁ = _
  rw [halt_stacks, isolatedStack_at]

theorem executionMachine_finiteAlphabet (solver : KhachiyanBinarySolver) (op : AtanhOperation)
    (finite : ∀ k, Finite (solver.machine.tm.Γ k)) (k : (executionMachine solver op).K) :
    Finite ((executionMachine solver op).Γ k) :=
  compose_finiteAlphabet (emitter op) solver.machine (finiteAlphabet op) finite k

/-- The emission, exact solver budget, and the two copies of the request tape. -/
def executionTime (solver : KhachiyanBinarySolver) (op : AtanhOperation) (x y : ℚ) (B : ℕ) : ℕ :=
  time op (encodeRational x) (encodeRational y) + solver.prefactor * (4 * B + 14) ^ solver.degree +
    2 * (rationalPrimitiveLP op x y).encode.length + 2

/-- Execute one arithmetic primitive by an actual finite-stack program. The
operands survive the call and the exact canonical result is on the solver output tape. -/
def executionInTime (solver : KhachiyanBinarySolver) (op : AtanhOperation)
    {x y : ℚ} {B : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    EvalsToInTime (executionMachine solver op).step (executionInitial solver op x y)
      (some (executionFinal solver op x y)) (executionTime solver op x y B) := by
  let sent := (rationalPrimitiveLP op x y).encode
  let emitted := finished op (encodeRational x) (encodeRational y) sent
  let last := haltList solver.machine.tm ((encodeRational (op.eval x y)).map solver.machine.outputAlphabet.symm)
  have hWord : emitted.stk (emitter op).tm.k₁ = sent.map (emitter op).outputAlphabet.symm := by
    change sent = sent.map id
    rw [List.map_id]
  have hSolve := solver.rationalPrimitiveLP_inTime_bound op hx hy
  rw [rationalPrimitiveLPTape_encode] at hSolve
  exact composePreloadedIntoInTime (emitter op) solver.machine
    (initial op (encodeRational x) (encodeRational y)) emitted sent last rfl rfl hWord
    (outputsEncodedInTime op x y) hSolve

theorem executionTime_le (solver : KhachiyanBinarySolver) (op : AtanhOperation)
    {x y : ℚ} {B : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    executionTime solver op x y B ≤ 280 * B + 610 + solver.prefactor * (4 * B + 14) ^ solver.degree := by
  have hEmit := time_height_le op hx hy
  have hLen := rationalPrimitiveLPTape_length_le op hx hy
  rw [rationalPrimitiveLPTape_encode] at hLen
  unfold executionTime
  omega

def executionInPolynomialTime (solver : KhachiyanBinarySolver) (op : AtanhOperation)
    {x y : ℚ} {B : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    EvalsToInTime (executionMachine solver op).step (executionInitial solver op x y)
      (some (executionFinal solver op x y)) (280 * B + 610 + solver.prefactor * (4 * B + 14) ^ solver.degree) :=
  enlargeTime (executionInTime solver op hx hy) (executionTime_le solver op hx hy)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalPrimitiveTemplate
