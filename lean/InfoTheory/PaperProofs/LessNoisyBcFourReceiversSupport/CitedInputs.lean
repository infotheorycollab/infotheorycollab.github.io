import InfoTheory.Problems.LessNoisyBcFourReceivers

/-!
The one published theorem that is assumed: the superposition inner bound with successive decoding.
Sources: P. P. Bergmans, "Random coding theorem for broadcast channels with degraded components",
IEEE Trans. Inf. Theory 19 (1973); C. Nair and Z. V. Wang, "The capacity region of the
three receiver less noisy broadcast channel", IEEE Trans. Inf. Theory 57 (2011), Section II. There the
argument (receiver `j` decodes `U₄, U₃, …` successively) is outlined for three receivers in the proof of
Theorem 2, and the result is stated for interleavable chains in Theorem 3, whose achievability proof is
omitted as standard. The argument uses only the less-noisy order, so the input below is stated for every
four-receiver less-noisy chain, which is wider than the statement of Theorem 3.
It is used only as an explicit hypothesis, never as an axiom.
-/

namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers

/-- **Cited input (superposition coding).** Over a four-receiver less-noisy broadcast channel the
superposition region is achievable. Source: Bergmans (1973) and Nair and Wang (2011), Section II; see the
module docstring for how the published statements relate to this one. -/
def SuperpositionAchievable {X Y₁ Y₂ Y₃ Y₄ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [Fintype Y₃] [Fintype Y₄] (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) : Prop :=
  IsLessNoisyChain4 W → supCoding4Region W ⊆ bc4CapacityRegion W

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
