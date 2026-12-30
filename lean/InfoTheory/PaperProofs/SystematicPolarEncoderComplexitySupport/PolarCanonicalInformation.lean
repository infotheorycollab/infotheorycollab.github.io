import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SystematicProjectionRank
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedSubcode

/-! Bijectivity of the canonical coordinate restriction for upward polar information sets. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The original threshold-selected coordinates form a genuine information
set of the generator column space. -/
theorem polarCanonical_information_bijective {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (upward : ∀ x y : Word m, x ≤ y → p x → p y) :
    Function.Bijective ((coordinateRead p).comp (LinearMap.range (polarGenerator p).mulVecLin).subtype) := by
  let G := polarGenerator p
  let A := (upper m).toBlock p p
  have hA : A * A = 1 :=
    selectedBlock_involutive (upper m) p (upper_involutive m) (upper_zero_outside upward)
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    have h : A *ᵥ a = A *ᵥ b := by
      change coordinateRead p (G *ᵥ a) = coordinateRead p (G *ᵥ b)
      rw [show G *ᵥ a = x.val from ha, show G *ᵥ b = y.val from hb]
      exact hxy
    have hab := congrArg (fun z => A *ᵥ z) h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec, Matrix.one_mulVec] at hab
    exact Subtype.ext (ha.symm.trans ((congrArg (fun z => G *ᵥ z) hab).trans hb))
  · intro u
    let a := A *ᵥ u
    refine ⟨⟨G *ᵥ a, ⟨a, rfl⟩⟩, ?_⟩
    change A *ᵥ (A *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
