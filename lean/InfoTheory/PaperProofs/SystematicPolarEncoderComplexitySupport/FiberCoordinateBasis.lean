import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberSystematicProjection
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A selected basis of generator rows is a codeword information set. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A bijective square restriction of the generator matrix gives a bijective
coordinate restriction on its column space. -/
theorem matrix_row_basis_informationSet {K R C Q : Type*} [Field K] [Fintype C] [DecidableEq C]
    (A : Matrix R C K) (rows : Q ↪ R) (hrows : Function.Bijective ((A.submatrix rows id).mulVecLin)) :
    Function.Bijective
      ((coordinateRead (fun r => r ∈ Set.range rows)).comp (LinearMap.range A.mulVecLin).subtype) := by
  classical
  let e := Equiv.ofInjective rows rows.injective
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    have h : (A.submatrix rows id).mulVecLin a = (A.submatrix rows id).mulVecLin b := by
      funext i
      change (A *ᵥ a) (rows i) = (A *ᵥ b) (rows i)
      rw [show A *ᵥ a = x.val from ha, show A *ᵥ b = y.val from hb]
      exact congrFun hxy (e i)
    exact Subtype.ext (ha.symm.trans ((congrArg A.mulVecLin (hrows.injective h)).trans hb))
  · intro x
    obtain ⟨u, hu⟩ := hrows.surjective (x ∘ e)
    refine ⟨⟨A.mulVecLin u, ⟨u, rfl⟩⟩, ?_⟩
    funext j
    have h := congrFun hu (e.symm j)
    have hr : rows (e.symm j) = j.val := congrArg Subtype.val (e.apply_symm_apply j)
    change (A *ᵥ u) j.val = x j
    change (A *ᵥ u) (rows (e.symm j)) = x (e (e.symm j)) at h
    simpa only [hr, Equiv.apply_symm_apply] using h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
