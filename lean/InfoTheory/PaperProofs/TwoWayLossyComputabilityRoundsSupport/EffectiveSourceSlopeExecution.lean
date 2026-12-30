import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceSlopeTape
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceRationalTransfer

/-! # Timed Bernstein slope preamble from the original binary source -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceSlopeLP

open StateTransition Turing TimedTransducer

private abbrev producer (k l : ℕ) := SourceRationalTemplate.auxiliary (requestTemplate k l)

/-- A finite machine specialized to the two alphabet sizes and the cited solver. -/
def compiler (solver : KhachiyanBinarySolver) (k l : ℕ) : TM2ComputableAux Bool Bool :=
  TimedTransducer.compose (producer k l) solver.machine

theorem compiler_finiteAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ)
    (hSolver : ∀ i, Finite (solver.machine.tm.Γ i)) (i : (compiler solver k l).tm.K) :
    Finite ((compiler solver k l).tm.Γ i) :=
  TimedTransducer.compose_finiteAlphabet (producer k l) solver.machine
    (SourceRationalTemplate.finiteAlphabet (requestTemplate k l)) hSolver i

private theorem initial_eq (solver : KhachiyanBinarySolver) (k l : ℕ) (input : List Bool) :
    initList (compiler solver k l).tm input =
      composePreloadedInitial (producer k l) solver.machine (initList (producer k l).tm input) := by
  simp only [compiler, composePreloadedInitial, LPCallMachine.configuration, initList]
  congr 1
  funext j
  rcases j with i | (j | j)
  · by_cases h : i = (producer k l).tm.k₀
    · subst i
      simp [LPCallMachine.joinTapes]
      rfl
    · have hn : (Sum.inl i : (compiler solver k l).tm.K) ≠ (compose (producer k l) solver.machine).tm.k₀ :=
        fun h' => h (Sum.inl.inj h')
      simp only [LPCallMachine.joinTapes, dite_eq_right h]
      exact dite_eq_right hn
  · have hn : (Sum.inr (.inl j) : (compiler solver k l).tm.K) ≠
        (compose (producer k l) solver.machine).tm.k₀ := Sum.inr_ne_inl
    simp only [LPCallMachine.joinTapes]
    exact dite_eq_right hn
  · have hn : (Sum.inr (.inr j) : (compiler solver k l).tm.K) ≠
        (compose (producer k l) solver.machine).tm.k₀ := Sum.inr_ne_inl
    simp only [LPCallMachine.joinTapes]
    exact dite_eq_right hn

/-- The slope is available on the solver output tape after the call.
The raw source fields remain available in the first machine's tapes. -/
def endpoint (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    (compiler solver I.k I.l).tm.Cfg :=
  composePreloadedFinal (producer I.k I.l) solver.machine
    (SourceRationalTemplate.finishedTemplate I (requestTemplate I.k I.l) (program I).encode)
    (haltList solver.machine.tm ((encodeRational (slope I hk hl)).map solver.machine.outputAlphabet.symm))

@[simp] theorem endpoint_label (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : (endpoint solver I hk hl).l = none := rfl

@[simp] theorem endpoint_state (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    (endpoint solver I hk hl).var = (compiler solver I.k I.l).tm.initialState := rfl

@[simp] theorem endpoint_output (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    ((endpoint solver I hk hl).stk (compiler solver I.k I.l).tm.k₁).map
      (compiler solver I.k I.l).outputAlphabet = encodeRational (slope I hk hl) := by
  change ((haltList solver.machine.tm ((encodeRational (slope I hk hl)).map
    solver.machine.outputAlphabet.symm)).stk solver.machine.tm.k₁).map solver.machine.outputAlphabet = _
  rw [TimedTransducer.halt_stacks, TimedTransducer.isolatedStack_at]
  simp [List.map_map, Function.comp_def]

@[simp] theorem endpoint_source (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (slot : SourceRationalTemplate.RawField I.k I.l) :
    (endpoint solver I hk hl).stk (.inl (.inl (SourceRationalTemplate.sourceIndex slot))) =
      (SourceFixedStorage.installed I).stk (SourceRationalTemplate.sourceIndex slot) := by
  exact (composePreloadedFinal_preserved (producer I.k I.l) solver.machine _ _
    (.inl (SourceRationalTemplate.sourceIndex slot)) Sum.inl_ne_inr).trans
      (SourceRationalTemplate.finishedTemplate_source I _ _ slot)

/-- The bound charges source installation, the emitted LP and both transfers,
and the certified solver call at the fixed preamble dimensions. -/
def stepBound (solver : KhachiyanBinarySolver) (k l B : ℕ) : ℕ :=
  let W := requestWidth k l B
  let T := 1 + 5 * (3 + rowCount k l * 4)
  (13 * B + 7 + (3 * T + 3 * W + 2)) +
    solver.prefactor * (3 + rowCount k l + (B + literalWidth k l) + 1) ^ solver.degree +
    2 * W + 2

set_option maxHeartbeats 600000 in
/-- Read the exact rational source and compute the Bernstein slope in polynomial
time at fixed alphabet sizes, maintaining the original source stacks. -/
def runInPolynomialTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hlam : 0 ≤ I.D) :
    EvalsToInTime (compiler solver I.k I.l).tm.step
      (initList (compiler solver I.k I.l).tm I.binaryEncoding)
      (some (endpoint solver I hk hl)) (stepBound solver I.k I.l I.binaryEncoding.length) := by
  let t := requestTemplate I.k I.l
  let a := producer I.k I.l
  let P := program I
  let decoded := encodeRational (slope I hk hl)
  have hA := SourceRationalTemplate.emitSourceTemplateInTime I t
  rw [show TapeTemplate.output t (SourceRationalTemplate.words I) = P.encode from
    requestTemplate_output I] at hA
  have hB := solver.outputsInTime P (program_feasible I hk hl hlam) (program_bounded I hk hl hlam)
  rw [show solver.solve P = slope I hk hl from solve_eq solver I hk hl hlam] at hB
  let emitted := SourceRationalTemplate.finishedTemplate I t P.encode
  have hWord : emitted.stk a.tm.k₁ = P.encode.map a.outputAlphabet.symm := by
    change P.encode = P.encode.map id
    rw [List.map_id]
  have hRun := composePreloadedIntoInTime a solver.machine
    (initList a.tm I.binaryEncoding) emitted
    P.encode (haltList solver.machine.tm (decoded.map solver.machine.outputAlphabet.symm))
    (SourceRationalTemplate.finishedTemplate_label I t _)
    (SourceRationalTemplate.finishedTemplate_state I t _) hWord hA hB
  rw [← initial_eq] at hRun
  have hT := TapeTemplate.stepBound_le t (SourceRationalTemplate.words I)
  rw [show TapeTemplate.output t (SourceRationalTemplate.words I) = P.encode from
    requestTemplate_output I] at hT
  have hPieces : t.length ≤ 1 + 5 * (3 + rowCount I.k I.l * 4) := requestTemplate_length_le I
  have hTape : P.encode.length ≤ requestWidth I.k I.l I.binaryEncoding.length :=
    program_request_length_le I
  have hEmit : TapeTemplate.stepBound t (SourceRationalTemplate.words I) ≤
      3 * (1 + 5 * (3 + rowCount I.k I.l * 4)) +
      3 * requestWidth I.k I.l I.binaryEncoding.length + 2 := by omega
  have hFuel : solver.prefactor * (P.numVariables + P.numConstraints + P.maxBitLength + 1) ^ solver.degree ≤
      solver.prefactor * (3 + rowCount I.k I.l +
        (I.binaryEncoding.length + literalWidth I.k I.l) + 1) ^ solver.degree := by
    have hWidth : P.maxBitLength ≤ I.binaryEncoding.length + literalWidth I.k I.l := program_width_le I
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show 3 + rowCount I.k I.l + P.maxBitLength + 1 ≤ _ by omega) _)
  exact enlargeTime hRun (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hEmit _) hFuel) (Nat.mul_le_mul_left 2 hTape)) 2)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceSlopeLP
