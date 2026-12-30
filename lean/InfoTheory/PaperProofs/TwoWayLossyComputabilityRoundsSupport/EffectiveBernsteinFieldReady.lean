import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOuterGuards
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalFieldLink

/-! # Assemble all fixed branch inputs from one retained source bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent flatView flatWidth dispatchInputWidth rowWidth unrankWidth)
open scoped BigOperators

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J B Q : ℕ}

structure FieldReady {e : Bank k l ↪ R} (link : TerminalLink e) (s : RegisterState R)
    (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalty : ℚ × ℚ) (M ε : ℚ) (n N J B Q : ℕ) : Prop where
  fixed : FixedWords e s n N J B
  terminal : BernsteinTerminalSetup.Ready link.terminal s p dx dy penalty ε N Q
  upper : s.bank (persistent (core e) .rewardUpper) = M
  denom : s.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1)
  clear : ∀ r ∈ BernsteinTerminal.majorantScratch (majorant e), s.bank r = 0

omit [DecidableEq R] [Fintype R] in
theorem FieldReady.transport {e : Bank k l ↪ R} {link : TerminalLink e} {s t : RegisterState R}
    {p : Fin k × Fin l → ℚ} {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ}
    {penalty : ℚ × ℚ} {M ε : ℚ} (before : FieldReady link s p dx dy penalty M ε n N J B Q)
    (coreWords : ∀ r, BernsteinFieldBank.Protected r → t.bank (core e r) = s.bank (core e r))
    (outsideCore : ∀ r ∉ Set.range (core e), t.bank r = s.bank r) :
    FieldReady link t p dx dy penalty M ε n N J B Q := by
  refine ⟨before.fixed.preserve (fun r h => coreWords r h.1), before.terminal.transport
    (link.protectedFrame (fun f => coreWords (.persistent f) trivial) outsideCore),
    (coreWords (.persistent .rewardUpper) trivial).trans before.upper,
    (coreWords (.persistent .curvatureDenominator) trivial).trans before.denom, ?_⟩
  intro r hr
  have out : r ∉ Set.range (core e) := by
    obtain ⟨x, _, eq⟩ := (BernsteinTerminal.mem_majorantScratch (majorant e) r).mp hr
    rw [← eq]
    exact majorant_extra_outside_core e x
  exact (outsideCore r out).trans (before.clear r hr)

theorem FieldReady.encoderReady {e : Bank k l ↪ R} {link : TerminalLink e} {s : RegisterState R}
    {p : Fin k × Fin l → ℚ} {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ}
    {penalty : ℚ × ℚ} {M ε : ℚ} {i : ℕ} (before : FieldReady link s p dx dy penalty M ε n N J B Q)
    (load : LPFlatField.Loaded (flatView (core e)) s ((n + 1) ^ dimension k l) i B (flatWidth B)) :
    FieldReady link (BernsteinFieldProgram.encoderReady e s B) p dx dy penalty M ε n N J B Q := by
  apply before.transport (encoderReady_preserves_protected e load)
  intro r outside
  refine (LPFieldDispatch.guard_other (dispatch e) _ r ?_).trans
    (BernsteinFieldBank.flat_preserves_outside_scratch (core e) load (outside_core_scratch e outside))
  intro g eq
  change r = BernsteinFieldBank.dispatchGuard (core e) g at eq
  rw [BernsteinFieldBank.dispatchGuard_word] at eq
  exact outside ⟨_, eq.symm⟩

theorem readySelection {e : Bank k l ↪ R} (link : TerminalLink e) (ix : Fin k) (iy : Fin l)
    (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ)
    (hN : 0 < N) (hε : 0 < ε) (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1)
    (hPHeight : ∀ z, BernsteinRatHeight (p z) Q) (hEHeight : BernsteinRatHeight ε Q) :
    SelectionInputs e ix iy (fun s => FieldReady link s p dx dy penalty M ε n N J B Q)
      M ε p dx dy penalty n N J B (BernsteinTerminalSetup.massHeight k l Q N) := by
  refine ⟨fun _ h => h.fixed, ?_, ?_, ?_⟩
  · intro s h r c load rank
    exact columnStageFromFixedWords e s r c load h.fixed rank
  · intro s h r load
    exact rowInputsOfTerminal link ix iy s r load h.terminal h.clear h.upper h.denom hN hε hP hSum hPHeight hEHeight
  · rintro s h w bound address guard fits g
    let gIndex : Fin 4 := ⟨g.number, by cases g <;> decide⟩
    have guardAddress : (dispatch e).guard g = core e (.dispatchGuard gIndex) :=
      BernsteinFieldBank.dispatchGuard_word (core e) g
    have original := guard g
    rw [guardAddress] at original
    change (fieldResult (n := n) (N := N) (J := J) e ix iy B (BernsteinTerminalSetup.massHeight k l Q N)
      (binaryPrecision (ε / 64)) w s).bank ((dispatch e).guard g) = _
    rw [guardAddress]
    rcases w with ⟨(_ | _ | _ | tag), r, c⟩
    · have load := h.fixed.objectiveLoaded ⟨c, bound⟩ address.column_eq fits
      exact (objective_preserves_outerGuard e load gIndex).trans original
    · have row := h.fixed.rowLoaded address.row_eq fits
      have col := columnStageFromFixedWords e s ⟨r, bound.1⟩ ⟨c, bound.2⟩ row h.fixed address.column_eq
      have frame := constraintCoefficient_preserves_outerGuard e s _ _ row col gIndex
      simpa [fieldResult, bound.1, bound.2] using frame.trans original
    · have row := h.fixed.rowLoaded address.row_eq fits
      have frame := constraintRhs_preserves_outerGuard e s ⟨r, bound.1⟩ ix iy
        (BernsteinTerminalSetup.massHeight k l Q N) (binaryPrecision (ε / 64)) row gIndex
      simpa [fieldResult, bound.1] using frame.trans original
    · exact False.elim bound

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
