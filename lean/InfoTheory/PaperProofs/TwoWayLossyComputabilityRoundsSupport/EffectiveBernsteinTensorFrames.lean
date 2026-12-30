import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTensorRows

/-! # The exact tensor evaluator preserves its loaded degree and literal one -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTensorWeight

private theorem foldRetainsInputs {d n : ℕ} (indices : List (Fin d)) (s : RegisterState (Register d))
    {digits : BernsteinLPColumn d n} {point : Fin d → ℚ} (h : InputFits s digits point) :
    InputFits (result indices s) digits point := by
  induction indices generalizing s with
  | nil => exact h
  | cons i rest ih =>
    have constants := coordinate_constants i s (Nat.le_of_lt_succ (digits i).isLt)
      (point i) h.degree (h.columns i) (h.points i) h.one
    exact ih _ ⟨constants.1, constants.2,
      fun j => (coordinate_parameters i s _ Sum.inr_ne_inl).trans (h.columns j),
      fun j => (coordinate_parameters i s _ Sum.inr_ne_inl).trans (h.points j)⟩

theorem signedRetainsInputs {d n : ℕ} (negative : Bool) (s : RegisterState (Register d))
    {digits : BernsteinLPColumn d n} {point : Fin d → ℚ} (h : InputFits s digits point) :
    InputFits (signedResult negative s) digits point := by
  let z := result (List.finRange d) s
  have base := foldRetainsInputs (List.finRange d) s h
  cases negative
  · exact base
  · let negation : List (Instruction (Register d)) :=
      [⟨.sub, .inl .one, .inl .one, .inl .coefficient⟩, ⟨.sub, .inl .coefficient, product, product⟩]
    change InputFits (sequenceResult negation z) digits point
    have protectedInput {r : Register d} (notCoefficient : r ≠ .inl .coefficient)
        (notProduct : r ≠ product) : (sequenceResult negation z).bank r = z.bank r := by
      simp [negation, sequenceResult_bank, Instruction.execute, Function.update_of_ne, notCoefficient, notProduct]
    exact ⟨(protectedInput (by rintro ⟨⟩) Sum.inl_ne_inr).trans base.degree,
      (protectedInput (by rintro ⟨⟩) Sum.inl_ne_inr).trans base.one,
      fun i => (protectedInput Sum.inr_ne_inl (fun h => Sum.inr_ne_inl (Sum.inr.inj h))).trans (base.columns i),
      fun i => (protectedInput Sum.inr_ne_inl (fun h => Sum.inr_ne_inl (Sum.inr.inj h))).trans (base.points i)⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTensorWeight
