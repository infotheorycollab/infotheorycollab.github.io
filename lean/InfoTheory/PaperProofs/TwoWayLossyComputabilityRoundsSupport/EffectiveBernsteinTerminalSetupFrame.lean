import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinGridRhsLayout

/-! # The terminal grid evaluation frames the original source and fixed entropy parameters -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal

open ReducerEntropyLayout (constant cutSetQueries)

variable {k l : ℕ}

private theorem entropy_keeps_constant (queries : List (ReducerEntropyQueries.Query k l))
    (s : RegisterState (ReducerEntropyLayout.Register k l)) (H bits : ℕ) (j : Fin 6) :
    (BernsteinTerminalEntropy.finish queries s H bits).bank (constant j) = s.bank (constant j) := by
  induction queries generalizing s with
  | nil => rfl
  | cons q rest ih =>
    exact (ih (BernsteinTerminalEntropy.result q s H bits)).trans
      (BernsteinTerminalEntropy.result_other q s H bits (by rintro ⟨⟩) (by intro f; rintro ⟨⟩))

private theorem output_reads_constants (s : RegisterState (Register k l))
    (ix : Fin k) (iy : Fin l) (H bits : ℕ) (j : Fin 6) :
    (output s ix iy H bits).bank (entropy (constant j)) = s.bank (entropy (constant j)) := by
  let e := installed entropy s.bank (BernsteinTerminalEntropy.finish (cutSetQueries k l) (read entropy s) H bits)
  let x := installed leftView e.bank (BayesLoss.result (List.finRange l) ix (read leftView e))
  change (installed rightView x.bank _).bank (entropy (constant j)) = _
  rw [installed_other rightView _ _ (by rintro ⟨((((p | d) | a) | w) | ⟨⟩), eq⟩ <;> cases eq)]
  change (installed leftView e.bank _).bank (entropy (constant j)) = _
  rw [installed_other leftView _ _ (by rintro ⟨((((⟨a, b⟩ | d) | c) | w) | ⟨⟩), eq⟩ <;> cases eq)]
  change (installed entropy s.bank _).bank (entropy (constant j)) = _
  rw [installed_at]
  exact entropy_keeps_constant _ _ _ _ _

private theorem output_reads_left (s : RegisterState (Register k l))
    (ix : Fin k) (iy : Fin l) (H bits : ℕ) (p : Fin k × Fin k) :
    (output s ix iy H bits).bank (distortionLeft p) = s.bank (distortionLeft p) := by
  let e := installed entropy s.bank (BernsteinTerminalEntropy.finish (cutSetQueries k l) (read entropy s) H bits)
  let x := installed leftView e.bank (BayesLoss.result (List.finRange l) ix (read leftView e))
  change (installed rightView x.bank _).bank (distortionLeft p) = _
  rw [installed_other rightView _ _ (right_keeps_left (.inl p)), ← left_distortion]
  change (installed leftView e.bank (BayesLoss.result (List.finRange l) ix (read leftView e))).bank
    (leftView (.inl (.inl (BayesScoreRegisters.distortion p)))) = _
  rw [installed_at]
  refine (BayesLoss.result_preserves_source (List.finRange l) ix (read leftView e) (.inr p)).trans ?_
  exact installed_other entropy _ _ (by rintro ⟨_, ⟨⟩⟩)

private theorem output_reads_right (s : RegisterState (Register k l))
    (ix : Fin k) (iy : Fin l) (H bits : ℕ) (p : Fin l × Fin l) :
    (output s ix iy H bits).bank (distortionRight p) = s.bank (distortionRight p) := by
  let e := installed entropy s.bank (BernsteinTerminalEntropy.finish (cutSetQueries k l) (read entropy s) H bits)
  let x := installed leftView e.bank (BayesLoss.result (List.finRange l) ix (read leftView e))
  change (installed rightView x.bank _).bank (distortionRight p) = _
  rw [← right_distortion, installed_at]
  refine (BayesLoss.result_preserves_source (List.finRange k) iy (read rightView x) (.inr p)).trans ?_
  exact (installed_other leftView _ _ (left_keeps_right (.inl p))).trans
    (installed_other entropy _ _ (by rintro ⟨_, ⟨⟩⟩))

inductive MajorantSource : MajorantExtra k l → Prop where
  | probability (p : Fin k × Fin l) : MajorantSource (.inr (.inr p))
  | distortion₁ (p : Fin k × Fin k) : MajorantSource (.inl (distortionLeft p))
  | distortion₂ (p : Fin l × Fin l) : MajorantSource (.inl (distortionRight p))
  | entropyConstant (j : Fin 6) : MajorantSource (.inl (entropy (constant j)))

private theorem extra_source_of_nonscratch {R : Type} (e : MajorantBank k l ↪ R) (t : MajorantExtra k l)
    (h : e (.inr t) ∉ majorantScratch e) : MajorantSource t := by
  rcases t with (((((p | j) | (s | q)) | ((d | u) | (f | v)))) | (a | z))
  all_goals first | exact .probability _ | exact .entropyConstant _ | exact .distortion₁ _ | exact .distortion₂ _ |
    exact (h ((mem_majorantScratch e _).mpr ⟨_, rfl, rfl⟩)).elim

private theorem finish_outside_source {R : Type} (e : MajorantBank k l ↪ R) {t : MajorantExtra k l}
    (h : MajorantSource t) : e (.inr t) ∉ Set.range (gridLayout e).rightHandSide.finish := by
  rintro ⟨f, eq⟩
  have bad := e.injective eq
  cases h <;> cases f <;> cases bad

private theorem lookup_outside_terminalSource {R : Type} (e : MajorantBank k l ↪ R) {r : Register k l}
    (h : ∀ p, r ≠ likelihood p) (f : BernsteinLikelihoodExecution.Field k l) :
    e (terminalSlot r) ≠ (gridLayout e).likelihoodFields f := by
  rcases f with ((a | (p | q)) | (i | side))
  · intro eq; have bad := e.injective eq; cases bad
  · intro eq; have bad := e.injective eq; cases bad
  · exact fun eq => h q (Sum.inl.inj (Sum.inr.inj (e.injective eq)))
  · intro eq; have bad := e.injective eq; cases bad
  · cases side <;> intro eq <;> have bad := e.injective eq <;> cases bad

/-- Every non-scratch majorant register survives the terminal grid-RHS visit. -/
theorem gridRhs_extra_other {R : Type} [DecidableEq R] (e : MajorantBank k l ↪ R)
    (ix : Fin k) (iy : Fin l) (s : RegisterState R) (H bits : ℕ) (t : MajorantExtra k l)
    (h : e (.inr t) ∉ majorantScratch e) :
    (gridRhsOutput (gridLayout e) (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt)
      s ix iy H bits).bank (e (.inr t)) = s.bank (e (.inr t)) := by
  let a := gridLayout e
  let hk := Nat.zero_lt_of_lt ix.isLt
  let hl := Nat.zero_lt_of_lt iy.isLt
  let z := BernsteinLikelihoodExecution.result a.likelihoodFields hk hl s
  have kind := extra_source_of_nonscratch e t h
  unfold gridRhsOutput rhsOutput
  rw [installed_other _ _ _ (finish_outside_source e kind)]
  change (totalsOnBank a.rightHandSide z ix iy H bits).bank (e (.inr t)) = _
  have terminal (r : Register k l) (hLK : ∀ p, r ≠ likelihood p)
      (hTotals : (output (read a.rightHandSide.totals z) ix iy H bits).bank r =
        (read a.rightHandSide.totals z).bank r) :
      (totalsOnBank a.rightHandSide z ix iy H bits).bank (e (terminalSlot r)) = s.bank (e (terminalSlot r)) := by
    have keeps := BernsteinLikelihoodExecution.result_preservesOutside a.likelihoodFields hk hl s
      (e (terminalSlot r)) (lookup_outside_terminalSource e hLK)
    change (installed a.rightHandSide.totals z.bank _).bank (a.rightHandSide.totals r) = _
    rw [installed_at]
    exact hTotals.trans keeps
  cases kind with
  | probability p =>
    rw [totalsOnBank, installed_other _ _ _ (by rintro ⟨r, eq⟩; have bad := e.injective eq; cases bad)]
    exact BernsteinLikelihoodExecution.result_preserves_source a.likelihoodFields hk hl s p
  | distortion₁ p => exact terminal (distortionLeft p) (by intro q eq; cases eq) (output_reads_left _ _ _ _ _ p)
  | distortion₂ p => exact terminal (distortionRight p) (by intro q eq; cases eq) (output_reads_right _ _ _ _ _ p)
  | entropyConstant j =>
    exact terminal (entropy (constant j)) (by intro q eq; cases eq) (output_reads_constants _ _ _ _ _ j)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal
