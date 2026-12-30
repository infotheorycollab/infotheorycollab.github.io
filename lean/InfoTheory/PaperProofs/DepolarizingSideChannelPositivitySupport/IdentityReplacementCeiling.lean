import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.IdentityReplacementBranches
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReeRegularized

/-! The operator ceiling of each mixed identity/replacement branch. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators Kronecker ComplexOrder

private lemma density_le_identity {J : Type*} [Fintype J] [DecidableEq J]
    {ρ : Matrix J J ℂ} (hρ : IsDensityMatrix ρ) : (1 - ρ).PosSemidef := by
  let lam := hρ.1.isHermitian.eigenvalues
  let U : Matrix J J ℂ := hρ.1.isHermitian.eigenvectorUnitary
  have hSum : ∑ j, lam j = 1 := by
    have h := hρ.2.symm.trans hρ.1.isHermitian.trace_eq_sum_eigenvalues
    simpa [lam, Complex.re_sum] using (congrArg Complex.re h).symm
  have hUpper (j : J) : lam j ≤ 1 := by
    rw [← hSum]
    exact Finset.single_le_sum (fun k _ => hρ.1.eigenvalues_nonneg k) (Finset.mem_univ j)
  have hDiag : (Matrix.diagonal (fun j => ((1 - lam j : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 fun j => Complex.zero_le_real.mpr (sub_nonneg.mpr (hUpper j))
  have hSpec : ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ :=
    spectral_decomp_mat hρ.1.isHermitian
  have hU : U * Uᴴ = 1 := hρ.1.isHermitian.eigenvectorUnitary.2.2
  have hD : Matrix.diagonal (fun j => ((1 - lam j : ℝ) : ℂ)) =
      (1 : Matrix J J ℂ) - Matrix.diagonal (fun j => (lam j : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have h := hDiag.mul_mul_conjTranspose_same U
  rwa [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU, ← hSpec] at h

/-- A product branch that retains the marked coordinates is bounded by the
identity times the inverse dimension of the replaced coordinates. -/
theorem tensorLinear_identity_replacement_ceiling
    {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ} (mask : Fin n → Bool)
    {X : Matrix (Fin n → A) (Fin n → A) ℂ} (hX : IsDensityMatrix X) :
    let c := ((Fintype.card A : ℂ)⁻¹) ^ Fintype.card {i : Fin n // ¬mask i = true}
    let Φ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
      fun i => if mask i then LinearMap.id else krausLinear replacementKraus
    (c • 1 - tensorLinear Φ X).PosSemidef := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => mask i = true) (fun _ => A)
  let D := {i : Fin n // ¬mask i = true} → A
  let c := ((Fintype.card A : ℂ)⁻¹) ^ Fintype.card {i : Fin n // ¬mask i = true}
  let Φ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
    fun i => if mask i then LinearMap.id else krausLinear replacementKraus
  let ρ := partialTraceRight (X.submatrix e.symm e.symm)
  change (c • 1 - tensorLinear Φ X).PosSemidef
  have hρ : IsDensityMatrix ρ := by
    refine ⟨partialTraceRight_posSemidef (hX.1.submatrix _), ?_⟩
    rw [show ρ = partialTraceRight (X.submatrix e.symm e.symm) by rfl, partialTraceRight_trace]
    simpa [Matrix.trace, Matrix.diag, Matrix.submatrix_apply] using
      (e.symm.sum_comp (fun i => X i i)).trans hX.2
  have hc : 0 ≤ c := by
    have h : c = ((((Fintype.card A : ℝ)⁻¹) ^ Fintype.card {i : Fin n // ¬mask i = true} : ℝ) : ℂ) := by
      simp [c]
    rw [h]
    exact Complex.zero_le_real.mpr (by positivity)
  have hP := kron_posSemidef (density_le_identity hρ)
    ((Matrix.PosSemidef.one : (1 : Matrix D D ℂ).PosSemidef).smul hc)
  apply (Matrix.posSemidef_submatrix_equiv e.symm).1
  have hSub : (c • 1 - tensorLinear Φ X).submatrix e.symm e.symm =
      c • 1 - (tensorLinear Φ X).submatrix e.symm e.symm := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have hMix : (tensorLinear Φ X).submatrix e.symm e.symm = ρ ⊗ₖ (c • (1 : Matrix D D ℂ)) :=
    tensorLinear_identity_replacement_marginal mask X
  rw [hSub, hMix]
  convert hP using 1
  unfold kron
  rw [← Matrix.one_kronecker_one]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  ring

run_cmd do
  let axioms ← Lean.collectAxioms ``tensorLinear_identity_replacement_ceiling
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "tensorLinear_identity_replacement_ceiling depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
