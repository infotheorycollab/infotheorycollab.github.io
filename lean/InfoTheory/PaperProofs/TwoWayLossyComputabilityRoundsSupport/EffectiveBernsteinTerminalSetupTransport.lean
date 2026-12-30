import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalSetupLayout

/-! # Frame the persistent terminal setup through repeated row visits -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup

open BernsteinFieldBank (persistent)
open BernsteinTerminal (sourceSlot terminalSlot distortionLeft distortionRight)

variable {k l : ℕ} {R : Type}

/-- Exactly the physical words read by the setup invariant. The caller proves these
are framed by its decoder, scratch reset and data-row routine. -/
inductive Protected (e : Bank k l ↪ R) : R → Prop where
  | core (f : BernsteinFieldBank.Persistent)
      (h : f ∈ [BernsteinFieldBank.Persistent.zero, .one, .two, .three, .eight,
        .tolerance, .grid, .penalty₁, .penalty₂]) : Protected e (persistent (getCore e) f)
  | sourceHeight : Protected e (BernsteinTerminalSetup.sourceHeight e)
  | probability (z : Fin k × Fin l) : Protected e (majorant e (sourceSlot z))
  | left (i j : Fin k) : Protected e (majorant e (terminalSlot (distortionLeft (i, j))))
  | right (i j : Fin l) : Protected e (majorant e (terminalSlot (distortionRight (i, j))))
  | massHeight : Protected e (precision e .massHeight)
  | entropy (j : Fin 6) : Protected e (entropyWord e j)

theorem SourceWords.transport {e : Bank k l ↪ R} {s t : RegisterState R}
    {p : Fin k × Fin l → ℚ} {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ}
    {penalty : ℚ × ℚ} {ε : ℚ} {N Q : ℕ}
    (h : SourceWords e s p dx dy penalty ε N Q)
    (same : ∀ r, Protected e r → t.bank r = s.bank r) :
    SourceWords e t p dx dy penalty ε N Q :=
  ⟨(same _ (.core _ (by decide))).trans h.zero, (same _ (.core _ (by decide))).trans h.one, (same _ (.core _ (by decide))).trans h.two,
    (same _ (.core _ (by decide))).trans h.three, (same _ (.core _ (by decide))).trans h.eight, (same _ (.core _ (by decide))).trans h.epsilon,
    (same _ (.core _ (by decide))).trans h.grid, (same _ (.core _ (by decide))).trans h.penalty₁, (same _ (.core _ (by decide))).trans h.penalty₂,
    (same _ .sourceHeight).trans h.height, fun z => (same _ (.probability z)).trans (h.probabilities z),
    fun i j => (same _ (.left i j)).trans (h.left i j), fun i j => (same _ (.right i j)).trans (h.right i j)⟩

theorem Ready.transport {e : Bank k l ↪ R} {s t : RegisterState R}
    {p : Fin k × Fin l → ℚ} {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ}
    {penalty : ℚ × ℚ} {ε : ℚ} {N Q : ℕ}
    (h : Ready e s p dx dy penalty ε N Q)
    (same : ∀ r, Protected e r → t.bank r = s.bank r) :
    Ready e t p dx dy penalty ε N Q :=
  ⟨h.source.transport same, (same _ .massHeight).trans h.mass,
    (same _ (.entropy _)).trans h.zero, (same _ (.entropy _)).trans h.one,
    (same _ (.entropy _)).trans h.two, (same _ (.entropy _)).trans h.scale,
    (same _ (.entropy _)).trans h.terms, (same _ (.entropy _)).trans h.logWidth⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup
