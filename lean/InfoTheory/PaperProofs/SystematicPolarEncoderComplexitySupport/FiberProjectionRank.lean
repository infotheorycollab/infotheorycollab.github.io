import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The rank comparison between two systematic projections on nested code spaces. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- If the smaller projection reads coordinates already determined by the larger
projection, their difference lands in the kernel of the smaller restriction map
on the large code space. -/
theorem compatibleProjection_rank_le {K V C U : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup C] [Module K C] [Module.Finite K C]
    [AddCommGroup U] [Module K U]
    (encode : C →ₗ[K] V) (decode : V →ₗ[K] C) (restrict : C →ₗ[K] U) (sectionMap : U →ₗ[K] C)
    (blockProjection : V →ₗ[K] V) (hsection : ∀ u, restrict (sectionMap u) = u)
    (hblock : ∀ x, blockProjection x = encode (sectionMap (restrict (decode x)))) :
    Module.finrank K (LinearMap.range (encode.comp decode - blockProjection)) ≤
      Module.finrank K C - Module.finrank K U := by
  have hRange : LinearMap.range (encode.comp decode - blockProjection) ≤
      (LinearMap.ker restrict).map encode := by
    rintro _ ⟨x, rfl⟩
    refine ⟨decode x - sectionMap (restrict (decode x)), ?_, ?_⟩
    · change restrict (decode x - sectionMap (restrict (decode x))) = 0
      rw [map_sub, hsection, sub_self]
    · rw [map_sub, LinearMap.sub_apply, LinearMap.comp_apply, hblock]
  have hsurj : Function.Surjective restrict := fun u => ⟨sectionMap u, hsection u⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker restrict
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  calc
    _ ≤ Module.finrank K ((LinearMap.ker restrict).map encode) := Submodule.finrank_mono hRange
    _ ≤ Module.finrank K (LinearMap.ker restrict) := Submodule.finrank_map_le _ _
    _ ≤ _ := by omega

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
