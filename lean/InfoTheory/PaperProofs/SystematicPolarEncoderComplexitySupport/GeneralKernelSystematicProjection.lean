import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.GeneralKernelBlockCancellation

/-! The upper factor implements the actual systematic projection after lower cancellation. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem kernelSelectedBlock_right_inv {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (U : Matrix I I F) (p : I → Prop) [DecidablePred p] (hUnit : IsUnit U.det)
    (hU : U.toBlock p (fun i => ¬p i) = 0) :
    U.toBlock p p * (U⁻¹).toBlock p p = 1 := by
  have h := Matrix.toBlock_mul_eq_add p p p U U⁻¹
  rw [Matrix.mul_nonsing_inv _ hUnit, Matrix.toBlock_one_self, hU, Matrix.zero_mul, add_zero] at h
  exact h.symm

/-- Reading the chosen coordinates of the upper generator is bijective. -/
theorem selectedKernel_upper_information {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (U : Matrix I I F) (p : I → Prop) [DecidablePred p] (hUnit : IsUnit U.det)
    (hU : U.toBlock p (fun i => ¬p i) = 0) :
    Function.Bijective ((coordinateRead p).comp (selectedKernelCode U p).subtype) := by
  let Q := U.submatrix id (Subtype.val : {i // p i} → I)
  let A := U.toBlock p p
  let B := (U⁻¹).toBlock p p
  have hAB : A * B = 1 := kernelSelectedBlock_right_inv U p hUnit hU
  have hi : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (IsUnit.of_mul_eq_one B hAB)
  constructor
  · intro x y hxy
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    have hRead : A *ᵥ a = A *ᵥ b := by
      funext j
      change (Q *ᵥ a) j.val = (Q *ᵥ b) j.val
      rw [show Q *ᵥ a = x.val from ha, show Q *ᵥ b = y.val from hb]
      exact congrFun hxy j
    exact Subtype.ext (ha.symm.trans ((congrArg Q.mulVec (hi hRead)).trans hb))
  · intro u
    let a := B *ᵥ u
    refine ⟨⟨Q *ᵥ a, ⟨a,rfl⟩⟩, ?_⟩
    change A *ᵥ (B *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

private theorem kernelSelectedColumns_mulVec_mask {F I : Type*} [Field F] [Fintype I]
    (U : Matrix I I F) (p : I → Prop) [DecidablePred p] (v : I → F) :
    (U.submatrix id (Subtype.val : {i // p i} → I)) *ᵥ (fun j => v j.val) =
      U *ᵥ (fun j => if p j then v j else 0) := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

/-- The actual coordinate-systematic projection is the upper factor's
diagonal conjugate, with the same retained coordinates used by the encoder. -/
theorem selectedKernel_upper_systematic_projection {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (U : Matrix I I F) (p : I → Prop) [DecidablePred p] (hUnit : IsUnit U.det)
    (hU : U.toBlock p (fun i => ¬p i) = 0) (x : I → F) :
    coordinateSystematicProjection (selectedKernelCode U p) p
      (selectedKernel_upper_information U p hUnit hU) x =
      (U * Matrix.diagonal (fun i => if p i then 1 else 0) * U⁻¹) *ᵥ x := by
  classical
  let D := selectedKernelCode U p
  let Q := U.submatrix id (Subtype.val : {i // p i} → I)
  let v := U⁻¹ *ᵥ x
  let a : {i // p i} → F := fun i => v i.val
  let y : D := ⟨Q *ᵥ a, ⟨a,rfl⟩⟩
  let e := LinearEquiv.ofBijective ((coordinateRead p).comp D.subtype)
    (selectedKernel_upper_information U p hUnit hU)
  have hv : U *ᵥ v = x := by
    change U *ᵥ (U⁻¹ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hUnit, Matrix.one_mulVec]
  have hMask : y.val = U *ᵥ (fun i => if p i then v i else 0) :=
    kernelSelectedColumns_mulVec_mask U p v
  have hRead : e y = coordinateRead p x := by
    funext i
    change y.val i.val = x i.val
    rw [hMask, ← congrFun hv i.val]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : p j
    · rw [ite_eq_left hj]
    · have hz := congrFun (congrFun hU i) ⟨j,hj⟩
      simp only [Matrix.toBlock_apply, Matrix.zero_apply] at hz
      rw [hz, zero_mul, zero_mul]
  have hBack : e.symm (coordinateRead p x) = y := by
    apply e.injective
    rw [e.apply_symm_apply, hRead]
  change (e.symm (coordinateRead p x)).val = _
  rw [hBack, hMask, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  apply congrArg (fun z => U *ᵥ z)
  funext i
  by_cases hi : p i <;> simp [v, hi, Matrix.mulVec_diagonal]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
