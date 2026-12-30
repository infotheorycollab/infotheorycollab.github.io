import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberProjectionRank
import Mathlib.LinearAlgebra.Pi

/-! The rank comparison for actual coordinate-systematic projections on nested codes. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The restriction of a codeword to its chosen coordinates. -/
def coordinateRead {K I : Type*} [Semiring K] (selected : I → Prop) :
    (I → K) →ₗ[K] ({i // selected i} → K) :=
  LinearMap.funLeft K K Subtype.val

/-- The codeword whose systematic coordinates agree with the ambient input. -/
noncomputable def coordinateSystematicProjection {K I : Type*} [Field K]
    (C : Submodule K (I → K)) (selected : I → Prop)
    (hinfo : Function.Bijective ((coordinateRead selected).comp C.subtype)) :
    (I → K) →ₗ[K] (I → K) :=
  C.subtype.comp ((LinearEquiv.ofBijective _ hinfo).symm.toLinearMap.comp (coordinateRead selected))

/-- If the smaller code reads a subset of the larger information set, the
difference of the two actual systematic projections has rank at most the
codimension of the smaller code inside the larger code. -/
theorem nested_systematic_projection_rank_le {K I : Type*} [Field K] [Fintype I]
    (C D : Submodule K (I → K)) [Module.Finite K C] [Module.Finite K D]
    (S T : I → Prop) (hDC : D ≤ C) (hTS : ∀ i, T i → S i)
    (hS : Function.Bijective ((coordinateRead S).comp C.subtype))
    (hT : Function.Bijective ((coordinateRead T).comp D.subtype)) :
    Module.finrank K (LinearMap.range
      (coordinateSystematicProjection C S hS - coordinateSystematicProjection D T hT)) ≤
      Module.finrank K C - Module.finrank K D := by
  let eS := LinearEquiv.ofBijective ((coordinateRead S).comp C.subtype) hS
  let eT := LinearEquiv.ofBijective ((coordinateRead T).comp D.subtype) hT
  let decode := eS.symm.toLinearMap.comp (coordinateRead S)
  let read := (coordinateRead T).comp C.subtype
  let lift := (Submodule.inclusion hDC).comp eT.symm.toLinearMap
  have hsection (u : {i // T i} → K) : read (lift u) = u := by
    exact eT.apply_symm_apply u
  have hread (x : I → K) : coordinateRead T (C.subtype (decode x)) = coordinateRead T x := by
    funext i
    have hs := eS.apply_symm_apply (coordinateRead S x)
    exact congrFun hs ⟨i.val, hTS i.val i.property⟩
  have hblock (x : I → K) : coordinateSystematicProjection D T hT x =
      C.subtype (lift (read (decode x))) := by
    change D.subtype (eT.symm (coordinateRead T x)) =
      D.subtype (eT.symm (coordinateRead T (C.subtype (decode x))))
    rw [hread]
  have h := compatibleProjection_rank_le C.subtype decode read lift
    (coordinateSystematicProjection D T hT) hsection hblock
  exact h.trans_eq (congrArg (fun n => Module.finrank K C - n) eT.finrank_eq.symm)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
