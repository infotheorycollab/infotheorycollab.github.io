import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelBruhatProjection
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPruningMixedCount

/-! The exact printed circuit bound on the Bruhat-systematic projection. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The mixed-prefix functional before normalization by one kernel size. -/
noncomputable def kernelMixedFunctional {l m : ℕ} (p : KernelWord l m → Prop) : ℝ :=
  (l : ℝ) ^ m * ∑ j ∈ Finset.range m, (kernelMixedCount p j : ℝ) / (l : ℝ) ^ j

private theorem kernelMixedFunctional_nonneg {l m : ℕ} (p : KernelWord l m → Prop) :
    0 ≤ kernelMixedFunctional p := by
  unfold kernelMixedFunctional
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

/-- A single Bruhat factorization gives the transported information set,
    projection, and two precise circuit bounds for every upward-closed set. -/
theorem kernelBruhat_prunedSystematic {F : Type*} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (K : Matrix (Fin l) (Fin l) F) (hK : IsUnit K.det) :
    ∃ θ : Equiv.Perm (Fin l), ∃ U L : Matrix (Fin l) (Fin l) F,
      K = (Equiv.Perm.permMatrix F θ.symm) * U * L ∧
      (∀ i j, j < i → U i j = 0) ∧ (∀ i, U i i = 1) ∧ IsUnit U.det ∧
      (∀ i j, i < j → L i j = 0) ∧ IsUnit L.det ∧
      ∀ (m : ℕ) (p : KernelWord l m → Prop) [DecidablePred p],
        (∀ x y : KernelWord l m, x ≤ y → p x → p y) →
        let σ := kernelWordPerm (m := m) θ
        let q (i : KernelWord l m) := p (σ.symm i)
        let C := selectedKernelCode (kernelTensor m K) p
        selectedKernelCode (kernelTensor m U * kernelTensor m L) p = selectedKernelCode (kernelTensor m U) p ∧
          ∃ hRead : Function.Bijective ((coordinateRead q).comp C.subtype),
            let P := coordinateSystematicProjection C q hRead
            let V := kernelMasked U p
            let c := fieldLinearGateComplexity (fun x => U *ᵥ x) +
              fieldLinearGateComplexity (fun x => U⁻¹ *ᵥ x)
            (∀ x, P x = ((Equiv.Perm.permMatrix F σ.symm) * V * σ.permMatrix F) *ᵥ x) ∧
            HasFieldLinearCircuit P (c * kernelPrunedOccurrences l m p) ∧
            HasFieldLinearCircuit (fun (x : {i // q i} → F) (j : {i // ¬q i}) =>
              P (fun i => if h : q i then x ⟨i, h⟩ else 0) j.val) (c * kernelPrunedOccurrences l m p) ∧
            (((c * kernelPrunedOccurrences l m p : ℕ) : ℝ) = (c : ℝ) / l * kernelMixedFunctional p) ∧
            (c : ℝ) / l * kernelMixedFunctional p ≤ ((l : ℝ) - 1) * kernelMixedFunctional p := by
  classical
  obtain ⟨θ, U, L, hFac, hUpper, hDiag, hU, hLower, hL⟩ := kernel_bruhat_PUL K hK
  refine ⟨θ, U, L, hFac, hUpper, hDiag, hU, hLower, hL, ?_⟩
  intro m p _ hp
  obtain ⟨hCancel, hRead, hProjection⟩ := kernelBruhat_systematicProjection
    K θ U L hFac hUpper hU hLower hL p hp
  let σ := kernelWordPerm (m := m) θ
  let q (i : KernelWord l m) := p (σ.symm i)
  let C := selectedKernelCode (kernelTensor m K) p
  let P := coordinateSystematicProjection C q hRead
  let V := kernelMasked U p
  let c := fieldLinearGateComplexity (fun x => U *ᵥ x) + fieldLinearGateComplexity (fun x => U⁻¹ *ᵥ x)
  have hAmbient : HasFieldLinearCircuit P (c * kernelPrunedOccurrences l m p) := by
    have hCircuit := kernelMasked_has_prunedCircuit U hU p
      (fieldLinearGateComplexity_matrix_realized U) (fieldLinearGateComplexity_matrix_realized U⁻¹)
    have hReindex := hCircuit.reindex σ.symm σ.symm
    have he : P = fun x j => (V *ᵥ (x ∘ σ)) (σ.symm j) := by
      funext x j
      rw [show P x = ((Equiv.Perm.permMatrix F σ.symm) * V * σ.permMatrix F) *ᵥ x from hProjection x,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
      rfl
    rw [he]
    exact hReindex
  refine ⟨hCancel, hRead, hProjection, hAmbient,
    hAmbient.restrictSelected q, ?_, ?_⟩
  · have hl₀ : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    rw [Nat.cast_mul, kernelPrunedOccurrences_eq_normalized_density (by omega) p, kernelMixedFunctional]
    field_simp [hl₀]
  · have hc : c ≤ l * (l - 1) := unitUpper_inverse_sum_fieldGateComplexity U hUpper hDiag
    have hl₁ : 1 ≤ l := by omega
    have hl₀ : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hcR : (c : ℝ) ≤ (l : ℝ) * ((l : ℝ) - 1) := by
      calc
        (c : ℝ) ≤ (l : ℝ) * ((l - 1 : ℕ) : ℝ) := by exact_mod_cast hc
        _ = (l : ℝ) * ((l : ℝ) - 1) := by rw [Nat.cast_sub hl₁, Nat.cast_one]
    have hRatio : (c : ℝ) / l ≤ (l : ℝ) - 1 :=
      (div_le_iff₀ hl₀).mpr (by simpa only [mul_comm] using hcR)
    exact mul_le_mul_of_nonneg_right hRatio (kernelMixedFunctional_nonneg p)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
