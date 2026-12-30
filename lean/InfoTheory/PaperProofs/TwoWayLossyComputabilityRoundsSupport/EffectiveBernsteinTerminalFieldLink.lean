import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldDispatchFrame
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalSetupGrid
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalSetupTransport

/-! # Feed the physically initialized terminal constants to each exact majorant row -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent output rowView guardedRow flatView flatWidth rowWidth unrankWidth)
open BernsteinRowContinuation (GuardWords accepted_mode)
open BernsteinTerminal (MajorantExtra terminalSlot majorantScratch)
open scoped BigOperators

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J B Q : ℕ}

structure TerminalLink (e : Bank k l ↪ R) where
  terminal : BernsteinTerminalSetup.Bank k l ↪ R
  majorant_eq : BernsteinTerminalSetup.majorant terminal = majorant e
  extra_outside : ∀ x, terminal (.inr x) ∉ Set.range e

omit [DecidableEq R] [Fintype R] in
theorem TerminalLink.core_eq {e : Bank k l ↪ R} (t : TerminalLink e) :
    BernsteinTerminalSetup.getCore t.terminal = core e := by
  change (BernsteinTerminal.core k l).trans (BernsteinTerminalSetup.majorant t.terminal) = core e
  rw [t.majorant_eq]
  rfl

omit [DecidableEq R] [Fintype R] in
theorem majorant_extra_outside_core (e : Bank k l ↪ R) (x : MajorantExtra k l) :
    majorant e (.inr x) ∉ Set.range (core e) := by
  rintro ⟨r, eq⟩
  exact Sum.inl_ne_inr (e.injective eq)

omit [DecidableEq R] [Fintype R] in
private theorem terminalExtra_outside_core {e : Bank k l ↪ R} (t : TerminalLink e) (x : BernsteinTerminalSetup.Extra) :
    t.terminal (.inr x) ∉ Set.range (core e) := by
  rintro ⟨r, eq⟩
  exact t.extra_outside x ⟨.inl r, eq⟩

omit [DecidableEq R] [Fintype R] in
/-- The terminal setup retains its original probability and distortion words during either address decoder. -/
theorem TerminalLink.protectedFrame {e : Bank k l ↪ R} (link : TerminalLink e) {s t : RegisterState R}
    (coreFrame : ∀ f : BernsteinFieldBank.Persistent, t.bank (persistent (core e) f) = s.bank (persistent (core e) f))
    (external : ∀ r ∉ Set.range (core e), t.bank r = s.bank r) :
    ∀ r, BernsteinTerminalSetup.Protected link.terminal r → t.bank r = s.bank r := by
  intro r h
  cases h with
  | core f _ => simpa only [link.core_eq] using coreFrame f
  | sourceHeight => exact external _ (terminalExtra_outside_core link _)
  | massHeight => exact external _ (terminalExtra_outside_core link _)
  | probability z =>
    change t.bank (BernsteinTerminalSetup.majorant link.terminal (BernsteinTerminal.sourceSlot z)) = _
    rw [link.majorant_eq]
    exact external _ (majorant_extra_outside_core e _)
  | left i j =>
    change t.bank (BernsteinTerminalSetup.majorant link.terminal (terminalSlot (BernsteinTerminal.distortionLeft (i, j)))) = _
    rw [link.majorant_eq]
    exact external _ (majorant_extra_outside_core e _)
  | right i j =>
    change t.bank (BernsteinTerminalSetup.majorant link.terminal (terminalSlot (BernsteinTerminal.distortionRight (i, j)))) = _
    rw [link.majorant_eq]
    exact external _ (majorant_extra_outside_core e _)
  | entropy j =>
    let address := terminalSlot (k := k) (l := l) (BernsteinTerminal.entropy (ReducerEntropyLayout.constant j))
    change t.bank (BernsteinTerminalSetup.majorant link.terminal address) =
      s.bank (BernsteinTerminalSetup.majorant link.terminal address)
    rw [link.majorant_eq]
    exact external _ (majorant_extra_outside_core e _)

private theorem rowReady_outside_core (e : Bank k l ↪ R) {s : RegisterState R} {i C H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i C H K) (r : R)
    (outside : r ∉ Set.range (core e)) :
    (BernsteinRowField.ready (guardedRow (core e)) s H K).bank r = s.bank r :=
  (BernsteinRowField.ready_other _ _ _ _ (fun eq => outside ⟨.output, eq.symm⟩)).trans
    (BernsteinFieldBank.row_preserves_outside_scratch (core e) load (outside_core_scratch e outside))

omit [DecidableEq R] [Fintype R] in
private theorem outside_for_terminal_scratch (e : Bank k l ↪ R) {r : R} (h : r ∈ majorantScratch (majorant e)) :
    r ∉ Set.range (core e) := by
  obtain ⟨x, _, eq⟩ := (BernsteinTerminal.mem_majorantScratch (majorant e) r).mp h
  rw [← eq]
  exact majorant_extra_outside_core e x

theorem rowInputsOfTerminal {e : Bank k l ↪ R} (link : TerminalLink e) (ix : Fin k) (iy : Fin l)
    (s : RegisterState R) (i : Row k l n N J) {M ε : ℚ} {p : Fin k × Fin l → ℚ}
    {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ} {penalty : ℚ × ℚ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i.val
        (BernsteinFieldBank.dispatchInputWidth B) (rowWidth B) (unrankWidth B))
    (ready : BernsteinTerminalSetup.Ready link.terminal s p dx dy penalty ε N Q)
    (scratchZero : ∀ r ∈ majorantScratch (majorant e), s.bank r = 0)
    (upper : s.bank (persistent (core e) .rewardUpper) = M)
    (denom : s.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1))
    (hN : 0 < N) (hε : 0 < ε) (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1)
    (hPHeight : ∀ z, BernsteinRatHeight (p z) Q) (hEHeight : BernsteinRatHeight ε Q) :
    RowInputs e ix iy s i M ε p dx dy penalty B (BernsteinTerminalSetup.massHeight k l Q N) := by
  let z := BernsteinRowField.ready (guardedRow (core e)) s (rowWidth B) (unrankWidth B)
  have kept (f : BernsteinFieldBank.Persistent) : z.bank (persistent (core e) f) = s.bank (persistent (core e) f) :=
    rowReady_preserves_protected e load (.persistent f) trivial
  have readyRow := ready.transport (link.protectedFrame kept (rowReady_outside_core e load))
  have clearRow : ∀ r ∈ majorantScratch (majorant e), z.bank r = 0 := fun r hr =>
    (rowReady_outside_core e load r (outside_for_terminal_scratch e hr)).trans (scratchZero r hr)
  have one : z.bank (persistent (core e) .one) = 1 := by
    simpa only [link.core_eq] using readyRow.source.one
  have eps : z.bank (persistent (core e) .tolerance) = ε := by
    simpa only [link.core_eq] using readyRow.source.epsilon
  refine ⟨⟨(kept _).trans upper, one⟩, eps, (kept _).trans denom, ?_, ?_⟩
  · intro m accept
    have digits := acceptedSimplexOnReady (core e) s i m (.inl ()) load accept
    have hGrid := BernsteinTerminalSetup.gridInputs link.terminal z ix iy m hN readyRow
      (by simpa only [link.core_eq] using digits)
      (by simpa only [link.majorant_eq] using clearRow) hP hSum hPHeight hε hEHeight
    simpa only [BernsteinTerminalSetup.grid, link.majorant_eq] using hGrid
  · intro row accept
    have guard := BernsteinRowField.ready_guards (guardedRow (core e)) i s load
    rw [accepted_mode i accept] at guard
    exact rhs_retainsRowGuards e ix iy _ _ z row guard

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
