import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Converse

/-! A triangular bijection gives independent uniform echoes at feedback crossover 1/2. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- The causal input combined with the fixed forward innovation sequence. -/
def forwardInnovationEncoder {m n : ℕ} (enc : FeedbackEncoder m n) (noise : Fin n → Bool) :
    FeedbackEncoder m n := fun t i z => xor (enc t i z) (noise t)

/-- For fixed message and forward-noise word, feedback innovations and echoes
are in bijection, even though the encoder adapts to past echoes. -/
def feedbackEchoEquiv {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m) (noise : Fin n → Bool) :
    (Fin n → Bool) ≃ (Fin n → Bool) := flipEquiv (forwardInnovationEncoder enc noise) i

/-- The inverse reads the feedback innovation from the current echo,
causally chosen input and current forward innovation. -/
theorem feedbackEcho_inverse {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m)
    (noise z : Fin n → Bool) (t : Fin n) :
    (feedbackEchoEquiv enc i noise).symm z t =
      xor (xor (enc t i (prefixOf z t)) (noise t)) (z t) := by
  change decide (xor (enc t i (prefixOf z t)) (noise t) ≠ z t) = _
  generalize enc t i (prefixOf z t) = a
  generalize noise t = b
  generalize z t = c
  cases a <;> cases b <;> cases c <;> decide

/-- Every echo word has exactly one feedback-noise preimage. -/
theorem feedbackEcho_unique {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m)
    (noise z : Fin n → Bool) : ∃! v, feedbackEchoEquiv enc i noise v = z :=
  ⟨(feedbackEchoEquiv enc i noise).symm z, Equiv.apply_symm_apply _ _,
    fun _ h => (feedbackEchoEquiv enc i noise).injective (h.trans (Equiv.apply_symm_apply _ _).symm)⟩

/-- Each echo word has the same conditional probability under independent fair
feedback innovations, for every fixed message and forward-noise word. -/
theorem uniform_echo_given_message_forward_noise {m n : ℕ} (enc : FeedbackEncoder m n) (i : Fin m)
    (noise z : Fin n → Bool) :
    (∑ v : Fin n → Bool, if feedbackEchoEquiv enc i noise v = z then (1 : ℝ) / 2^n else 0) =
      1 / (2 : ℝ)^n := by
  classical
  let e := feedbackEchoEquiv enc i noise
  rw [Finset.sum_eq_single (e.symm z)]
  · simp [e]
  · intro v _ hv
    have hn : e v ≠ z := fun h => hv (e.injective (h.trans (e.apply_symm_apply z).symm))
    simp [e, hn]
  · simp

open Lean Elab Command in
run_cmd do
  for result in #[``feedbackEcho_inverse, ``feedbackEcho_unique, ``uniform_echo_given_message_forward_noise] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
