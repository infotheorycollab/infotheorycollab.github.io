import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.GeneralKernelSystematicProjection

/-! Transport actual systematic coordinates and projection under a row permutation. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Permuting the rows of a selected generator permutes its entire code. -/
theorem selectedKernel_rowPerm_mem_iff {F I : Type*} [Field F] [Fintype I]
    (A : Matrix I I F) (σ : Equiv.Perm I) (p : I → Prop) [DecidablePred p] (x : I → F) :
    x ∈ selectedKernelCode (A.submatrix σ.symm id) p ↔ x ∘ σ ∈ selectedKernelCode A p := by
  let G := A.submatrix id (Subtype.val : {i // p i} → I)
  have hRows : (A.submatrix σ.symm id).submatrix id (Subtype.val : {i // p i} → I) =
      G.submatrix σ.symm id := by ext i j; rfl
  constructor
  · rintro ⟨v,hv⟩
    change ((A.submatrix σ.symm id).submatrix id (Subtype.val : {i // p i} → I)) *ᵥ v = x at hv
    rw [hRows] at hv
    rw [show G.submatrix σ.symm id *ᵥ v = (G *ᵥ v) ∘ σ.symm by
      exact Matrix.submatrix_mulVec_equiv G v σ.symm (Equiv.refl _)] at hv
    refine ⟨v, ?_⟩
    change G *ᵥ v = x ∘ σ
    funext i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hv (σ i)
  · rintro ⟨v,hv⟩
    change G *ᵥ v = x ∘ σ at hv
    refine ⟨v, ?_⟩
    change ((A.submatrix σ.symm id).submatrix id (Subtype.val : {i // p i} → I)) *ᵥ v = x
    rw [hRows, show G.submatrix σ.symm id *ᵥ v = (G *ᵥ v) ∘ σ.symm by
      exact Matrix.submatrix_mulVec_equiv G v σ.symm (Equiv.refl _)]
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hv (σ.symm i)

/-- Valid information coordinates and the actual systematic projection
    commute with wire relabeling. -/
theorem selectedKernel_rowPerm_projection {F I : Type*} [Field F] [Fintype I]
    (A : Matrix I I F) (σ : Equiv.Perm I) (p : I → Prop) [DecidablePred p]
    (hInfo : Function.Bijective ((coordinateRead p).comp (selectedKernelCode A p).subtype)) :
    let q (i : I) := p (σ.symm i)
    let C := selectedKernelCode (A.submatrix σ.symm id) p
    ∃ hRead : Function.Bijective ((coordinateRead q).comp C.subtype),
      ∀ x, coordinateSystematicProjection C q hRead x =
        coordinateSystematicProjection (selectedKernelCode A p) p hInfo (x ∘ σ) ∘ σ.symm := by
  let q (i : I) := p (σ.symm i)
  let C := selectedKernelCode (A.submatrix σ.symm id) p
  let D := selectedKernelCode A p
  let e : {i // p i} ≃ {i // q i} := {
    toFun i := ⟨σ i.val, by simpa [q] using i.property⟩
    invFun i := ⟨σ.symm i.val, i.property⟩
    left_inv i := Subtype.ext (σ.symm_apply_apply _)
    right_inv i := Subtype.ext (σ.apply_symm_apply _)
  }
  let pre (x : C) : D := ⟨x.val ∘ σ, (selectedKernel_rowPerm_mem_iff A σ p x.val).mp x.property⟩
  let post (x : D) : C := ⟨x.val ∘ σ.symm, (selectedKernel_rowPerm_mem_iff A σ p (x.val ∘ σ.symm)).mpr (by
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using x.property)⟩
  have hRead : Function.Bijective ((coordinateRead q).comp C.subtype) := by
    constructor
    · intro x y hxy
      have h := hInfo.injective (show (coordinateRead p).comp D.subtype (pre x) =
          (coordinateRead p).comp D.subtype (pre y) by
        funext i
        exact congrFun hxy (e i))
      apply Subtype.ext
      funext i
      simpa only [pre, Function.comp_apply, Equiv.apply_symm_apply] using
        congrFun (congrArg Subtype.val h) (σ.symm i)
    · intro u
      obtain ⟨v,hv⟩ := hInfo.surjective (u ∘ e)
      refine ⟨post v, ?_⟩
      funext j
      change v.val (σ.symm j.val) = u j
      have he := congrFun hv (e.symm j)
      rw [Function.comp_apply, e.apply_symm_apply] at he
      exact he
  refine ⟨hRead, ?_⟩
  intro x
  let eC := LinearEquiv.ofBijective ((coordinateRead q).comp C.subtype) hRead
  let eD := LinearEquiv.ofBijective ((coordinateRead p).comp D.subtype) hInfo
  let y := eD.symm (coordinateRead p (x ∘ σ))
  have hy : eC (post y) = coordinateRead q x := by
    funext j
    change y.val (σ.symm j.val) = x j.val
    have hy := congrFun (eD.apply_symm_apply (coordinateRead p (x ∘ σ))) (e.symm j)
    change y.val (σ.symm j.val) = x (σ (σ.symm j.val)) at hy
    rwa [Equiv.apply_symm_apply] at hy
  have hProject : eC.symm (coordinateRead q x) = post y := by
    apply eC.injective
    rw [eC.apply_symm_apply, hy]
  exact congrArg Subtype.val hProject

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
