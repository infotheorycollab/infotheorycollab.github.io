import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Bounds

namespace InfoTheory.PaperProofs.Dmbc
open scoped Classical
variable {I X Y Z : Type} [Fintype I] [Fintype Z]
  {Xp Yp Zp : I → Type} [∀ i, Fintype (Zp i)]

def DirectCoding (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
    (μ : ProbDist (Bundle Z Zp)) : Prop :=
  ∀ (fb : Bool) (a : ℝ × (I → ℝ)) (R Rs Rp : I → ℝ),
    (∀ i, 0 ≤ R i) → (∀ i, 0 ≤ Rs i) → (∀ i, 0 ≤ Rp i) →
    (∀ i, R i = 0 ∨ R i < Rs i + Rp i) →
    (∀ i, Rp i = 0 ∨ Rp i < baseline μ i + a.2 i) →
    ((fb = true ∧ a ∈ auxSet μ ∧ a.1 + ∑ i, Rs i < common μ) ∨
     (a = 0 ∧ ((∑ i, Rs i) < common μ ∨ Rs = 0))) →
    achievable φ ψ μ fb R

end InfoTheory.PaperProofs.Dmbc
