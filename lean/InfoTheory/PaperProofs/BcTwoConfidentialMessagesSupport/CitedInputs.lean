import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Regions
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Operational

/-! The only published theorem that the results assume. It is a named hypothesis, never an axiom.
`CitedInstance.lean` proves it for the noiseless binary channel with a blind second receiver, and
`Boundary.lean` for every channel with a blind second receiver.

The conclusion is membership in the capacity region, which is a closure. Requiring every pair of the
inner bound to be achievable itself, with `M_t ≥ 2^{nR_t}` and vanishing error, would be false at
boundary points: see `lmsyInnerBound_achievable_false` in `Boundary.lean`. -/

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory

/-- **Cited input.** Liu, Maric, Spasojevic, Yates, "Discrete memoryless interference and broadcast
channels with confidential messages: secrecy rate regions", IEEE Trans. Inf. Theory 54 (2008),
Theorem 4 (read in arXiv:cs/0702099v2): for every finite broadcast channel the inner bound is
contained in the capacity region, the closure of the rate pairs that are achievable in the sense of
their (3)-(5). -/
def LMSYInnerBound : Prop :=
  ∀ (X Y₁ Y₂ : Type) [Fintype X] [Fintype Y₁] [Fintype Y₂] (W : BroadcastChannel X Y₁ Y₂)
    (R : ℝ × ℝ), R ∈ lmsyInner W → R ∈ secrecyCapacity W

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
