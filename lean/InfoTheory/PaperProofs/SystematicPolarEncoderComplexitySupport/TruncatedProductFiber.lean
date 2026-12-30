import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberSystematicProjection
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarFiberSelection

/-! The truncated generator is the product code of its independent outer fibers. -/

open Matrix
open scoped Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- In prefix-suffix coordinates the truncated code consists precisely of
functions whose restriction to each suffix fiber belongs to the outer code. -/
theorem truncatedCode_eq_productFibers {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred (goodPrefix p)] :
    Set.range (fun x => ((upper (s + t)).submatrix (joinWords s t)
        (fun u => (truncatedColumns p u).val)) *ᵥ x) =
      ↑(productFiberCode (T := Word t) (LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin)) := by
  classical
  let A := polarGenerator (goodPrefix p)
  rw [truncatedCode_tensor_full p]
  change Set.range ((A ⊗ₖ (1 : Matrix (Word t) (Word t) (ZMod 2))).mulVec) =
    ↑(productFiberCode (T := Word t) (LinearMap.range A.mulVecLin))
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    intro u
    refine ⟨fun a => y (a,u), ?_⟩
    funext r
    exact (mulVec_kronecker_one A (fun u a => y (a,u)) r u).symm
  · intro hx
    have h (u : Word t) : ∃ a, A *ᵥ a = (fun r => x (r,u)) := hx u
    choose a ha using h
    refine ⟨fun i => a i.2 i.1, ?_⟩
    funext i
    rcases i with ⟨r,u⟩
    rw [mulVec_kronecker_one]
    exact congrFun (ha u) r

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
