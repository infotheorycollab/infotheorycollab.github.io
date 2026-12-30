import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPMatrixCounterStart

/-! # Exact startup frame for the persistent LP matrix counter -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {R : Type} [DecidableEq R]

def counterWrites : List LPFieldCounter.Register := [.stride, .total, .remaining, .ordinal]

private theorem startCounter_other (s : RegisterState LPFieldCounter.Register) (r : LPFieldCounter.Register)
    (h : r ∉ counterWrites) : (sequenceResult LPFieldCounter.initializeCounter s).bank r = s.bank r := by
  simp only [counterWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [LPFieldCounter.initializeCounter, sequenceResult_bank, Instruction.execute, Function.update_of_ne,
    h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem initialized_keeps (layout : CounterLayout R) (s : RegisterState R) (r : R)
    (h : r ∉ counterWrites.map layout.view) : (initialized layout s).bank r = s.bank r := by
  by_cases inView : r ∈ Set.range layout.view
  · obtain ⟨f, rfl⟩ := inView
    unfold initialized
    rw [installed_at]
    exact startCounter_other _ f (fun hf => h (List.mem_map_of_mem hf))
  · exact initialized_other layout s inView

theorem initialized_fits_exact (layout : CounterLayout R) (lp : EncodedRationalLP)
    (s : RegisterState R) {B : ℕ} (fit : BankFits B s)
    (vars : s.bank (layout.view .variables) = (lp.numVariables : ℚ))
    (rows : s.bank (layout.view .constraints) = (lp.numConstraints : ℚ))
    (one : s.bank (layout.view .one) = 1)
    (stride : BernsteinRatHeight ((lp.numVariables + 1 : ℕ) : ℚ) B)
    (entries : BernsteinRatHeight (lp.entries.length : ℚ) B)
    (zero : BernsteinRatHeight 0 B) : BankFits B (initialized layout s) := by
  let z : RegisterState LPFieldCounter.Register := ⟨fun f => s.bank (layout.view f), s.held⟩
  let t := sequenceResult LPFieldCounter.initializeCounter z
  have values := LPFieldCounter.initialize_exact lp z vars rows one
  have copyAt (f : LPFieldCounter.Register) : (initialized layout s).bank (layout.view f) = t.bank f :=
    installed_at _ _ _ _
  constructor
  · intro r
    by_cases inView : r ∈ Set.range layout.view
    · obtain ⟨f, rfl⟩ := inView
      rw [copyAt]
      cases f
      case stride => rwa [values.1, ← Nat.cast_add_one]
      case total => rwa [values.2.1]
      case remaining => rwa [values.2.2.1]
      case ordinal => rwa [values.2.2.2]
      all_goals
        rw [startCounter_other z _ (by decide)]
        exact fit.values _
    · rw [initialized_other layout s inView]
      exact fit.values r
  · intro side
    change (t.held side).length ≤ _
    have operandsAtEnd : t.held side = encodeRational 1 := by
      cases side <;> simp [t, z, LPFieldCounter.initializeCounter, sequenceResult, RegisterState.next,
        Instruction.execute, AtanhOperation.eval, RationalPrimitiveTemplate.operands, one]
    rw [operandsAtEnd]
    have hOne := fit.values (layout.view .one)
    rw [one] at hOne
    simpa only [encodeRational_length, bernsteinRatBitLength] using hOne.bitLength_le

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
