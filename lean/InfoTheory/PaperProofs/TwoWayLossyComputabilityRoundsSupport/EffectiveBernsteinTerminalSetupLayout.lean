import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinGridRhsLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalPrecision

/-! # Persistent precision and source slots for the streamed terminal reward -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup

open BernsteinTerminal (MajorantBank terminalSlot sourceSlot core entropy distortionLeft distortionRight)
open ReducerEntropyLayout (constant)

abbrev PrecisionField := BernsteinTerminalPrecision.Field

inductive HeightField where
  | source | size | factor | work
  deriving DecidableEq

instance : Fintype HeightField :=
  ⟨{.source, .size, .factor, .work}, by intro f; cases f <;> simp⟩

instance : Fintype PrecisionField :=
  ⟨{.epsilon, .massHeight, .ratio, .difference, .bits, .terms, .logWidth, .part, .factor,
    .one, .two, .three, .four, .five, .eight, .twelve, .sixtyFour}, by intro f; cases f <;> simp⟩

abbrev Extra := PrecisionField ⊕ HeightField
abbrev Bank (k l : ℕ) := MajorantBank k l ⊕ Extra

variable {k l : ℕ} {R : Type}

/-- The old LP layout is a physical sub-bank of the terminal setup. -/
abbrev majorant (e : Bank k l ↪ R) : MajorantBank k l ↪ R :=
  Function.Embedding.inl.trans e

abbrev getCore (e : Bank k l ↪ R) : BernsteinFieldBank.Register k l ↪ R :=
  (core k l).trans (majorant e)

abbrev sourceHeight (e : Bank k l ↪ R) : R := e (.inr (.inr .source))

abbrev workSlot (e : Bank k l ↪ R) (f : HeightField) : R := e (.inr (.inr f))

abbrev entropyWord (e : Bank k l ↪ R) (j : Fin 6) : R :=
  e (.inl (terminalSlot (.inl (constant j))))

def precisionAddress : PrecisionField → Bank k l
  | .epsilon => .inl (.inl (.persistent .tolerance))
  | .one => .inl (.inl (.persistent .one))
  | .two => .inl (.inl (.persistent .two))
  | .three => .inl (.inl (.persistent .three))
  | .eight => .inl (.inl (.persistent .eight))
  | .terms => .inl (terminalSlot (entropy (constant 4)))
  | .logWidth => .inl (terminalSlot (entropy (constant 5)))
  | f => .inr (.inl f)

/-- Read the existing epsilon and literals and install exact entropy constants 4 and 5 in place. -/
def precision (e : Bank k l ↪ R) : PrecisionField ↪ R :=
  (⟨precisionAddress, by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h⟩ : PrecisionField ↪ Bank k l).trans e

@[simp] theorem precision_at (e : Bank k l ↪ R) (f : PrecisionField) : precision e f = e (precisionAddress f) := rfl

open BernsteinFieldBank (persistent)

/-- The existing LP setup supplies its exact grid denominator and original source data.
The width field is a physically loaded bound on source probability and epsilon heights. -/
structure SourceWords (e : Bank k l ↪ R) (s : RegisterState R) (p : Fin k × Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ) (ε : ℚ) (N Q : ℕ) : Prop where
  zero : s.bank (persistent (getCore e) .zero) = 0
  one : s.bank (persistent (getCore e) .one) = 1
  two : s.bank (persistent (getCore e) .two) = 2
  three : s.bank (persistent (getCore e) .three) = 3
  eight : s.bank (persistent (getCore e) .eight) = 8
  epsilon : s.bank (persistent (getCore e) .tolerance) = ε
  grid : s.bank (persistent (getCore e) .grid) = (N : ℚ)
  penalty₁ : s.bank (persistent (getCore e) .penalty₁) = penalty.1
  penalty₂ : s.bank (persistent (getCore e) .penalty₂) = penalty.2
  height : s.bank (sourceHeight e) = (Q : ℚ)
  probabilities : ∀ pxy, s.bank (majorant e (sourceSlot pxy)) = p pxy
  left : ∀ i j, s.bank (majorant e (terminalSlot (distortionLeft (i, j)))) = dx i j
  right : ∀ i j, s.bank (majorant e (terminalSlot (distortionRight (i, j)))) = dy i j

def massHeight (k l Q N : ℕ) : ℕ :=
  BernsteinTerminalEntropy.massWidth k l (Q + (k + l + 2) * (2 * N + 1)) + Q + 8

/-- These words remain available to every accepted row after its scratch reset. -/
structure Ready (e : Bank k l ↪ R) (s : RegisterState R) (p : Fin k × Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ) (ε : ℚ) (N Q : ℕ) : Prop where
  source : SourceWords e s p dx dy penalty ε N Q
  mass : s.bank (precision e .massHeight) = (massHeight k l Q N : ℚ)
  zero : s.bank (entropyWord e 0) = 0
  one : s.bank (entropyWord e 1) = 1
  two : s.bank (entropyWord e 2) = 2
  scale : s.bank (entropyWord e 3) = 1
  terms : s.bank (entropyWord e 4) = ((binaryPrecision (ε / 64) + 2 : ℕ) : ℚ)
  logWidth : s.bank (entropyWord e 5) =
    ((ReducerRawLog.rawHeight (2 * massHeight k l Q N + 1) (binaryPrecision (ε / 64) + 2) : ℕ) : ℚ)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup
