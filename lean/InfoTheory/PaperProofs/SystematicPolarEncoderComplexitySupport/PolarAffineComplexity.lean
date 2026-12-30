import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PermutationSystematicEncoder
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarProjectionModel
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarUpperAffineAction
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrunedXorRealization

/-! Exact XOR complexity of systematic polar encoders on the upper-affine orbit. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The canonical parity map has an actual fan-in-two circuit with the pruned
butterfly gate count, including its free input and output restrictions. -/
theorem polarCanonical_xorGateComplexity_le {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (upward : ∀ x y : Word m, x ≤ y → p x → p y) :
    xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator p).mulVecLin) p
      (polarCanonical_information_bijective p upward)) ≤ (PrunedCircuit.compile m p).gates := by
  classical
  let pad (w : Word m) (x : {v // p v} → ZMod 2) := extendInformation x w
  have hpad (w : Word m) : pad w ∈ inputSignals {v // p v} := by
    by_cases hw : p w
    · apply Set.mem_insert_of_mem
      exact ⟨⟨w,hw⟩, funext (fun x => by simp [pad, extendInformation, hw])⟩
    · have hz : pad w = 0 := funext fun x => by simp [pad, extendInformation, hw]
      rw [hz]
      exact Set.mem_insert _ _
  have heval :
      parityCoordinateMap (LinearMap.range (polarGenerator p).mulVecLin) p
        (polarCanonical_information_bijective p upward) =
        fun x (j : {w // ¬p w}) => (PrunedCircuit.compile m p).eval (fun w => pad w x) j.val := by
    funext x j
    unfold parityCoordinateMap
    rw [polarCanonical_projection_eq p upward, PrunedCircuit.eval_compile, maskedUpper,
      ← upper_canonicalProjection _ upward]
    apply congrArg (fun y => (canonicalProjection (upper m) p *ᵥ y) j.val)
    funext i
    by_cases hi : p i <;> simp [pad, extendInformation, hi]
  rw [heval]
  exact xorGateComplexity_pruned_eval_le (PrunedCircuit.compile m p) pad hpad Subtype.val

/-- An upper-affine image is a valid information set and has precisely the
canonical systematic encoding complexity. -/
theorem upperAffine_polar_systematic_complexity {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (upward : ∀ x y : Word m, x ≤ y → p x → p y)
    (shift : ∀ (v : Word m) (i j : Fin m), i < j → v i = false → v j = true →
      p v → p (Function.update (Function.update v i true) j false))
    (A : UpperAffineParameters m) :
    let C := LinearMap.range (polarGenerator p).mulVecLin
    let S := imageCoordinates (upperAffineWordPerm A) p
    ∃ hS : Function.Bijective ((coordinateRead S).comp C.subtype),
      xorGateComplexity (parityCoordinateMap C S hS) =
        xorGateComplexity (parityCoordinateMap C p (polarCanonical_information_bijective p upward)) ∧
      xorGateComplexity (parityCoordinateMap C S hS) ≤ (PrunedCircuit.compile m p).gates := by
  let C := LinearMap.range (polarGenerator p).mulVecLin
  let σ := upperAffineWordPerm A
  let hp := polarCanonical_information_bijective p upward
  have hσ : ∀ x ∈ C, x ∘ σ ∈ C ∧ x ∘ σ.symm ∈ C := polarCode_upperAffine_invariant upward shift A
  let hS := informationSet_image_bijective C σ p hσ hp
  have heq := parityCoordinateMap_xorGateComplexity_image C σ p hσ hp
  exact ⟨hS, heq, heq.trans_le (polarCanonical_xorGateComplexity_le p upward)⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
