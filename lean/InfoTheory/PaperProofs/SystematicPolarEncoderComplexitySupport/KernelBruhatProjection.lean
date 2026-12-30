import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelBruhatFactors
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelProjectionTransport
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.GeneralKernelTensor

/-! The systematic projection at the permuted upward-closed information set. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Apply a single wire permutation to each digit of a kernel word. -/
def kernelWordPerm {l m : ℕ} (θ : Equiv.Perm (Fin l)) : Equiv.Perm (KernelWord l m) :=
  Equiv.piCongrRight (fun _ => θ)

private theorem kernelTensor_permMatrix {F : Type*} [Field F] {l : ℕ} (m : ℕ)
    (θ : Equiv.Perm (Fin l)) :
    kernelTensor m ((Equiv.Perm.permMatrix F θ.symm)) = (Equiv.Perm.permMatrix F (kernelWordPerm (m := m) θ).symm) := by
  classical
  have he : (Equiv.Perm.permMatrix F θ.symm) = (fun i j => if i = θ j then (1 : F) else 0) := by
    ext i j
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Equiv.eq_symm_apply, eq_comm]
  rw [he, kernelTensor_permutation]
  ext x y
  change (if x = θ ∘ y then (1 : F) else 0) = _
  have hPerm : kernelWordPerm (m := m) θ y = θ ∘ y := rfl
  simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Equiv.eq_symm_apply, hPerm, eq_comm]

private theorem kernelTensor_det_isUnit {F : Type*} [Field F] {l : ℕ} (m : ℕ)
    (A : Matrix (Fin l) (Fin l) F) (ha : IsUnit A.det) : IsUnit (kernelTensor m A).det := by
  classical
  apply Matrix.isUnit_det_of_right_inverse (B := kernelTensor m A⁻¹)
  rw [← kernelTensor_mul, Matrix.mul_nonsing_inv _ ha, kernelTensor_one]

/-- The lower tensor factor disappears from the selected-column code, and
    the systematic projection is the upper tensor conjugate with free
    row relabelings on both sides. -/
theorem kernelBruhat_systematicProjection {F : Type*} [Field F] {l m : ℕ}
    (K : Matrix (Fin l) (Fin l) F) (θ : Equiv.Perm (Fin l)) (U L : Matrix (Fin l) (Fin l) F)
    (hFac : K = Equiv.Perm.permMatrix F θ.symm * U * L)
    (hUp : ∀ i j, j < i → U i j = 0) (hUdet : IsUnit U.det)
    (hLow : ∀ i j, i < j → L i j = 0) (hLdet : IsUnit L.det)
    (p : KernelWord l m → Prop) [DecidablePred p]
    (hp : ∀ x y : KernelWord l m, x ≤ y → p x → p y) :
    let σ := kernelWordPerm (m := m) θ
    let q (i : KernelWord l m) := p (σ.symm i)
    let C := selectedKernelCode (kernelTensor m K) p
    let V := kernelTensor m U
    selectedKernelCode (V * kernelTensor m L) p = selectedKernelCode V p ∧
      ∃ hRead : Function.Bijective ((coordinateRead q).comp C.subtype),
        ∀ x, coordinateSystematicProjection C q hRead x =
          ((Equiv.Perm.permMatrix F σ.symm) * (V * Matrix.diagonal (fun i => if p i then 1 else 0) * V⁻¹) *
            σ.permMatrix F) *ᵥ x := by
  classical
  let σ := kernelWordPerm (m := m) θ
  let q (i : KernelWord l m) := p (σ.symm i)
  let V := kernelTensor m U
  let W := kernelTensor m L
  have hKRows : kernelTensor m K = (V * W).submatrix σ.symm id := by
    rw [hFac, kernelTensor_mul, kernelTensor_mul, kernelTensor_permMatrix, Matrix.mul_assoc]
    exact PEquiv.toMatrix_toPEquiv_mul σ.symm (V * W)
  have hU : V.toBlock p (fun i => ¬p i) = 0 := kernelTensor_upper_selected_zero U hUp p hp
  have hL : W.toBlock (fun i => ¬p i) p = 0 := kernelTensor_lower_selected_zero L hLow p hp
  have hVU : IsUnit V.det := kernelTensor_det_isUnit m U hUdet
  have hWU : IsUnit W.det := kernelTensor_det_isUnit m L hLdet
  have hCancel : selectedKernelCode (V * W) p = selectedKernelCode V p :=
    selectedKernel_lowerFactor_cancels V W p hWU hL
  have hInfo := selectedKernel_upper_information V p hVU hU
  have hReadVW : Function.Bijective ((coordinateRead p).comp (selectedKernelCode (V * W) p).subtype) := by
    rw [hCancel]
    exact hInfo
  refine ⟨hCancel, ?_⟩
  change ∃ hRead : Function.Bijective ((coordinateRead q).comp (selectedKernelCode (kernelTensor m K) p).subtype),
    ∀ x, coordinateSystematicProjection (selectedKernelCode (kernelTensor m K) p) q hRead x = _
  rw [hKRows]
  obtain ⟨hRead,hProj⟩ := selectedKernel_rowPerm_projection (V * W) σ p hReadVW
  refine ⟨hRead, fun x => (hProj x).trans ?_⟩
  have hBase : coordinateSystematicProjection (selectedKernelCode (V * W) p) p hReadVW (x ∘ σ) =
      (V * Matrix.diagonal (fun i => if p i then 1 else 0) * V⁻¹) *ᵥ (x ∘ σ) := by
    generalize hVW : selectedKernelCode (V * W) p = D at hReadVW ⊢
    rw [hCancel] at hVW
    subst D
    exact selectedKernel_upper_systematic_projection V p hVU hU (x ∘ σ)
  rw [hBase]
  simp only [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  rfl

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
