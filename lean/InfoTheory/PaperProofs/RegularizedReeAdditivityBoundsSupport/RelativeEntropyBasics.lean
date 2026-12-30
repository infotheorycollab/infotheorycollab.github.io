import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PrivacyMult
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Basic Properties of Spectral Umegaki Relative Entropy

Establishes the fundamental algebraic and invariance properties of `qRelEnt` (`D(ρ ‖ σ)`):
- `qRelEnt_nonneg` (Klein's inequality for equal-trace PSD matrices)
- `qRelEnt_eq_trace_log` (`D(ρ ‖ σ) = Re Tr(ρ (log₂ ρ - log₂ σ))` when `supp ρ ⊆ supp σ`)
- `qRelEnt_smul_right` (`D(ρ ‖ c σ) = D(ρ ‖ σ) - Tr(ρ) log₂ c` for `c > 0`)
- `qRelEnt_unitary_conj`, `qRelEnt_submatrix_equiv`, `qRelEnt_conjMat`
- `qRelEnt_kron` (additivity on tensor products)
- `qRelEnt_classical_orthogonal` (reduction to classical divergence on orthogonal projections)
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section RelativeEntropyBasics

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma eigenvectorUnitary_mul_left {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix I I ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)

lemma eigenvectorUnitary_mul_right {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix I I ℂ) * (hA.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)

lemma spectral_decomp_mat {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix I I ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def,
    Matrix.star_eq_conjTranspose] using hA.spectral_theorem

lemma matFunc_eq_of_isHermitian (f : ℝ → ℝ) {M : Matrix I I ℂ} (hM : M.IsHermitian) :
    matFunc f M = (hM.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
      (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ := by
  simp only [matFunc, hM, ↓reduceDIte]

lemma matLog_eq_of_isHermitian {M : Matrix I I ℂ} (hM : M.IsHermitian) :
    matLog M = (hM.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => ((if 0 < hM.eigenvalues i then log2 (hM.eigenvalues i) else 0 : ℝ) : ℂ)) *
      (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ :=
  matFunc_eq_of_isHermitian _ hM

lemma unitary_intertwine_eq {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂]
    {V₁ : Matrix K₁ K₁ ℂ} {V₂ : Matrix K₁ K₂ ℂ}
    {D₁ : Matrix K₁ K₁ ℂ} {D₂ : Matrix K₂ K₂ ℂ}
    (hV₁V₁' : V₁ * V₁ᴴ = 1) (hV₂V₂' : V₂ * V₂ᴴ = 1)
    (hcomm : D₁ * (V₁ᴴ * V₂) = (V₁ᴴ * V₂) * D₂) :
    V₁ * D₁ * V₁ᴴ = V₂ * D₂ * V₂ᴴ := by
  calc V₁ * D₁ * V₁ᴴ
      = V₁ * D₁ * V₁ᴴ * (V₂ * V₂ᴴ) := by rw [hV₂V₂', Matrix.mul_one]
    _ = V₁ * (D₁ * (V₁ᴴ * V₂)) * V₂ᴴ := by simp only [Matrix.mul_assoc]
    _ = V₁ * ((V₁ᴴ * V₂) * D₂) * V₂ᴴ := by rw [hcomm]
    _ = (V₁ * V₁ᴴ) * V₂ * D₂ * V₂ᴴ := by simp only [Matrix.mul_assoc]
    _ = V₂ * D₂ * V₂ᴴ := by rw [hV₁V₁', Matrix.one_mul]

lemma hermitian_trace_im {K : Type*} [Fintype K] [DecidableEq K]
    {M : Matrix K K ℂ} (hM : M.IsHermitian) : M.trace.im = 0 := by
  rw [hM.trace_eq_sum_eigenvalues]
  simp [Complex.im_sum]

lemma mul_support_proj {K : Type*} [Fintype K] [DecidableEq K]
    {R M : Matrix K K ℂ} (hM : M.PosSemidef) (hMH : M.IsHermitian) (hs : suppIncluded R M) :
    R * ((hMH.eigenvectorUnitary : Matrix K K ℂ) *
      Matrix.diagonal (fun k => if 0 < hMH.eigenvalues k then (1 : ℂ) else 0) *
      (hMH.eigenvectorUnitary : Matrix K K ℂ)ᴴ) = R := by
  let V' : Matrix K K ℂ := hMH.eigenvectorUnitary
  let Dpos : Matrix K K ℂ := Matrix.diagonal (fun k => if 0 < hMH.eigenvalues k then (1 : ℂ) else 0)
  let Dker : Matrix K K ℂ := Matrix.diagonal (fun k => if 0 < hMH.eigenvalues k then (0 : ℂ) else 1)
  let P' := V' * Dpos * V'ᴴ
  have hI_sub : (1 : Matrix K K ℂ) - P' = V' * Dker * V'ᴴ := by
    dsimp only [P']
    calc (1 : Matrix K K ℂ) - V' * Dpos * V'ᴴ
        = V' * (1 - Dpos) * V'ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, eigenvectorUnitary_mul_right hMH]
      _ = V' * Dker * V'ᴴ := by
          congr 2; ext a b; by_cases h : a = b
          · subst h; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Dpos, Dker, Matrix.diagonal_apply_eq]
            split_ifs <;> simp
          · simp [Dpos, Dker, h]
  have hzero : R * (1 - P') = 0 := by
    ext a b
    have hcol : (R * (1 - P')).mulVec (Pi.single b 1) a = (R * (1 - P')) a b := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hcol, ← Matrix.mulVec_mulVec]
    have hM0 : M.mulVec ((1 - P').mulVec (Pi.single b 1)) = 0 := by
      rw [Matrix.mulVec_mulVec, hI_sub]
      have hMI : M * (V' * Dker * V'ᴴ) = 0 := by
        let Dev : Matrix K K ℂ := Matrix.diagonal (fun k => (hMH.eigenvalues k : ℂ))
        have hspec : M = V' * Dev * V'ᴴ := spectral_decomp_mat hMH
        have hV'V : V'ᴴ * V' = 1 := eigenvectorUnitary_mul_left hMH
        have hdd : Dev * Dker = 0 := by
          dsimp only [Dev, Dker]
          rw [Matrix.diagonal_mul_diagonal]
          ext x y; by_cases h : x = y
          · subst h; by_cases hp : 0 < hMH.eigenvalues x
            · simp [hp]
            · have h0 : hMH.eigenvalues x = 0 :=
                le_antisymm (not_lt.mp hp) (hM.eigenvalues_nonneg x)
              simp [h0]
          · simp [h]
        calc M * (V' * Dker * V'ᴴ)
            = (V' * Dev * V'ᴴ) * (V' * Dker * V'ᴴ) := by rw [← hspec]
          _ = V' * (Dev * (V'ᴴ * V') * Dker) * V'ᴴ := by simp only [Matrix.mul_assoc]
          _ = V' * (Dev * Dker) * V'ᴴ := by rw [hV'V, Matrix.mul_one]
          _ = 0 := by rw [hdd, Matrix.mul_zero, Matrix.zero_mul]
      rw [hMI, Matrix.zero_mulVec]
    rw [hs _ hM0]; rfl
  exact (sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.mul_one] using hzero)).symm

/-- Support inclusion in spectral coordinates: if `ker σ ⊆ ker ρ`, `λ_i > 0`, and `μ_j = 0`,
then the overlap `W i j = ⟨u_i | v_j⟩` vanishes. -/
lemma overlap_eq_zero_of_suppIncluded {ρ σ : Matrix I I ℂ}
    (hρH : ρ.IsHermitian) (hσH : σ.IsHermitian) (hsupp : suppIncluded ρ σ)
    (i j : I) (hlam : 0 < hρH.eigenvalues i)
    (hμ : hσH.eigenvalues j = 0) :
    ((hρH.eigenvectorUnitary : Matrix I I ℂ)ᴴ *
      (hσH.eigenvectorUnitary : Matrix I I ℂ)) i j = 0 := by
  let U : Matrix I I ℂ := hρH.eigenvectorUnitary
  let V : Matrix I I ℂ := hσH.eigenvectorUnitary
  let vj : I → ℂ := fun k => V k j
  have hσv : σ.mulVec vj = 0 := by
    have hspec := spectral_decomp_mat hσH
    have hV'V : Vᴴ * V = 1 := eigenvectorUnitary_mul_left hσH
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : Vᴴ.mulVec vj = Pi.single j 1 := by
      ext k
      have h := congrFun (congrFun hV'V k) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, vj, Matrix.one_apply,
        Pi.single_apply, eq_comm] using h
    rw [h1]
    ext k
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, hμ]
  have hρv : ρ.mulVec vj = 0 := hsupp vj hσv
  have hspecρ := spectral_decomp_mat hρH
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hρH
  have h2 : (Uᴴ * ρ).mulVec vj = 0 := by
    rw [← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
  have h3 : (Uᴴ * ρ).mulVec vj i = (hρH.eigenvalues i : ℂ) * (Uᴴ * V) i j := by
    have hUρ : Uᴴ * ρ = Matrix.diagonal (fun k => (hρH.eigenvalues k : ℂ)) * Uᴴ := by
      calc Uᴴ * ρ = Uᴴ * (U * Matrix.diagonal (fun k => (hρH.eigenvalues k : ℂ)) * Uᴴ) := by
            rw [← hspecρ]
        _ = (Uᴴ * U) * Matrix.diagonal (fun k => (hρH.eigenvalues k : ℂ)) * Uᴴ := by
            simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (hρH.eigenvalues k : ℂ)) * Uᴴ := by
            rw [hU'U, Matrix.one_mul]
    rw [hUρ]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, vj, Finset.mul_sum,
      mul_assoc]
  have h4 := congrFun h2 i
  rw [h3, Pi.zero_apply] at h4
  have hlamc : (hρH.eigenvalues i : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  exact (mul_eq_zero.mp h4).resolve_left hlamc

/-- Doubly stochastic property of the overlap matrix `‖(Uᴴ V) i j‖²`. -/
lemma overlap_row_sum {U V : Matrix I I ℂ} (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) (i : I) :
    ∑ j : I, ‖(Uᴴ * V) i j‖ ^ 2 = 1 := by
  let W : Matrix I I ℂ := Uᴴ * V
  have hWW : W * Wᴴ = 1 := by
    calc W * Wᴴ = Uᴴ * (V * Vᴴ) * U := by
          simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hU]
  have h1 := congrFun (congrFun hWW i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
  have h2 : ((∑ j : I, ‖W i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h2

lemma overlap_col_sum {U V : Matrix I I ℂ} (hU : U * Uᴴ = 1) (hV : Vᴴ * V = 1) (j : I) :
    ∑ i : I, ‖(Uᴴ * V) i j‖ ^ 2 = 1 := by
  let W : Matrix I I ℂ := Uᴴ * V
  have hWW : Wᴴ * W = 1 := by
    calc Wᴴ * W = Vᴴ * (U * Uᴴ) * V := by
          simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hV]
  have h1 := congrFun (congrFun hWW j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
  have h2 : ((∑ i : I, ‖W i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h2

/-- Basis-independent formula for `qRelEnt`: if `ρ = U * diag(λ) * Uᴴ` and `σ = V * diag(μ) * Vᴴ`
for ANY unitaries `U, V` and nonnegative real spectra `λ, μ` with `suppIncluded ρ σ`, then
`qRelEnt ρ σ = ∑ i, ∑ j, ‖(Uᴴ V) i j‖² * (if 0 < λ i ∧ 0 < μ j then λ i * log₂(λ i / μ j) else 0)`. -/
lemma qRelEnt_eq_trace_log {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt ρ σ = (ρ * (matLog ρ - matLog σ)).trace.re := by
  have hρH := hρ.isHermitian
  have hσH := hσ.isHermitian
  let U : Matrix I I ℂ := hρH.eigenvectorUnitary
  let V : Matrix I I ℂ := hσH.eigenvectorUnitary
  let W : Matrix I I ℂ := Uᴴ * V
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hρH
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hρH
  have hV'V : Vᴴ * V = 1 := eigenvectorUnitary_mul_left hσH
  have hVV' : V * Vᴴ = 1 := eigenvectorUnitary_mul_right hσH
  -- First compute `Tr(ρ * matLog ρ)`
  have htr1 : (ρ * matLog ρ).trace =
      ((∑ i : I, if 0 < hρH.eigenvalues i then hρH.eigenvalues i * log2 (hρH.eigenvalues i) else 0 : ℝ) : ℂ) := by
    have h1 : ρ * matLog ρ = U * Matrix.diagonal (fun i =>
        ((if 0 < hρH.eigenvalues i then hρH.eigenvalues i * log2 (hρH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ := by
      let D₁ := Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))
      let D₂ := Matrix.diagonal (fun i => ((if 0 < hρH.eigenvalues i then log2 (hρH.eigenvalues i) else 0 : ℝ) : ℂ))
      have hspecρ : ρ = U * D₁ * Uᴴ := spectral_decomp_mat hρH
      have hlogρ : matLog ρ = U * D₂ * Uᴴ := matLog_eq_of_isHermitian hρH
      calc ρ * matLog ρ
          = (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ) := by rw [hlogρ, hspecρ]
        _ = U * (D₁ * (Uᴴ * U) * D₂) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D₁ * D₂) * Uᴴ := by rw [hU'U, Matrix.mul_one]
        _ = _ := by
            dsimp only [D₁, D₂]
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; funext i; split_ifs <;> simp [Complex.ofReal_mul]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.ofReal_sum]
  -- Next compute `Tr(ρ * matLog σ)`
  have htr2 : (ρ * matLog σ).trace =
      ((∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
        (if 0 < hσH.eigenvalues j then hρH.eigenvalues i * log2 (hσH.eigenvalues j) else 0) : ℝ) : ℂ) := by
    rw [matLog_eq_of_isHermitian hσH]
    conv_lhs => arg 1; arg 1; rw [spectral_decomp_mat hρH]
    have hcyc : (U * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Uᴴ *
        (V * Matrix.diagonal (fun j => ((if 0 < hσH.eigenvalues j then log2 (hσH.eigenvalues j) else 0 : ℝ) : ℂ)) * Vᴴ)).trace =
        (Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * W *
          Matrix.diagonal (fun j => ((if 0 < hσH.eigenvalues j then log2 (hσH.eigenvalues j) else 0 : ℝ) : ℂ)) * Wᴴ).trace := by
      have hW' : Wᴴ = Vᴴ * U := by simp [W, Matrix.conjTranspose_mul]
      let Dρ := Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))
      let Dσ := Matrix.diagonal (fun j => ((if 0 < hσH.eigenvalues j then log2 (hσH.eigenvalues j) else 0 : ℝ) : ℂ))
      calc (U * Dρ * Uᴴ * (V * Dσ * Vᴴ)).trace
          = (U * (Dρ * Uᴴ * (V * Dσ * Vᴴ))).trace := by simp [Matrix.mul_assoc]
        _ = ((Dρ * Uᴴ * (V * Dσ * Vᴴ)) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Dρ * W * Dσ * Wᴴ).trace := by rw [hW']; simp [W, Matrix.mul_assoc]
    rw [hcyc, Complex.ofReal_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnorm : ((‖W i j‖ ^ 2 : ℝ) : ℂ) = W i j * star (W i j) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    split_ifs
    · simp only [Complex.ofReal_mul, hnorm]; ring
    · simp
  rw [Matrix.mul_sub, Matrix.trace_sub, htr1, htr2, ← Complex.ofReal_sub, Complex.ofReal_re]
  simp only [qRelEnt, hρH, hσH, and_self, ↓reduceDIte]
  have h1 : (∑ i : I, if 0 < hρH.eigenvalues i then hρH.eigenvalues i * log2 (hρH.eigenvalues i) else 0) =
      ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
        (if 0 < hρH.eigenvalues i then hρH.eigenvalues i * log2 (hρH.eigenvalues i) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, overlap_row_sum hU'U hVV' i, one_mul]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlam : 0 < hρH.eigenvalues i
  · by_cases hμ : 0 < hσH.eigenvalues j
    · simp only [hlam, hμ, and_self, ↓reduceIte]
      have hlog : log2 (hρH.eigenvalues i / hσH.eigenvalues j) =
          log2 (hρH.eigenvalues i) - log2 (hσH.eigenvalues j) := by
        simp only [log2, Real.log_div hlam.ne' hμ.ne', sub_div]
      rw [hlog]; ring
    · have hμ0 : hσH.eigenvalues j = 0 := le_antisymm (not_lt.mp hμ) (hσ.eigenvalues_nonneg j)
      have hW0 : W i j = 0 := by
        dsimp only [W, U, V]
        exact overlap_eq_zero_of_suppIncluded hρH hσH hsupp i j hlam hμ0
      rw [hW0]; simp [hμ]
  · have hlam0 : hρH.eigenvalues i = 0 := le_antisymm (not_lt.mp hlam) (hρ.eigenvalues_nonneg i)
    simp [hlam0]

/-- **Klein's inequality**: `D(ρ ‖ σ) ≥ 0` whenever `ρ, σ ≥ 0`, `supp ρ ⊆ supp σ`, and `Tr ρ = Tr σ`. -/
theorem qRelEnt_nonneg {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ)
    (htr : ρ.trace = σ.trace) :
    0 ≤ qRelEnt ρ σ := by
  have hρH := hρ.isHermitian
  have hσH := hσ.isHermitian
  let U : Matrix I I ℂ := hρH.eigenvectorUnitary
  let V : Matrix I I ℂ := hσH.eigenvectorUnitary
  let W : Matrix I I ℂ := Uᴴ * V
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hρH
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hρH
  have hV'V : Vᴴ * V = 1 := eigenvectorUnitary_mul_left hσH
  have hVV' : V * Vᴴ = 1 := eigenvectorUnitary_mul_right hσH
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For `λ > 0, μ > 0`, `λ * ln(λ / μ) ≥ λ - μ` (from `ln(μ / λ) ≤ μ / λ - 1`)
  have hterm : ∀ i j : I,
      (‖W i j‖ ^ 2 * (hρH.eigenvalues i - hσH.eigenvalues j)) / Real.log 2 ≤
      ‖W i j‖ ^ 2 *
        (if 0 < hρH.eigenvalues i ∧ 0 < hσH.eigenvalues j then
          hρH.eigenvalues i * log2 (hρH.eigenvalues i / hσH.eigenvalues j)
        else 0) := by
    intro i j
    by_cases hlam : 0 < hρH.eigenvalues i
    · by_cases hμ : 0 < hσH.eigenvalues j
      · simp only [hlam, hμ, and_self, ↓reduceIte, log2]
        have hln : Real.log (hσH.eigenvalues j / hρH.eigenvalues i) ≤
            hσH.eigenvalues j / hρH.eigenvalues i - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hμ hlam)
        have hln' : hρH.eigenvalues i - hσH.eigenvalues j ≤
            hρH.eigenvalues i * Real.log (hρH.eigenvalues i / hσH.eigenvalues j) := by
          have h1 := mul_le_mul_of_nonneg_left hln hlam.le
          have h2 : hρH.eigenvalues i * (hσH.eigenvalues j / hρH.eigenvalues i - 1) =
              hσH.eigenvalues j - hρH.eigenvalues i := by field_simp [hlam.ne']
          have h3 : Real.log (hσH.eigenvalues j / hρH.eigenvalues i) =
              -Real.log (hρH.eigenvalues i / hσH.eigenvalues j) := by
            rw [Real.log_div hμ.ne' hlam.ne', Real.log_div hlam.ne' hμ.ne']; ring
          rw [h2, h3] at h1
          linarith
        rw [div_le_iff₀ hlog2_pos]
        have hmul := mul_le_mul_of_nonneg_left hln' (sq_nonneg ‖W i j‖)
        calc ‖W i j‖ ^ 2 * (hρH.eigenvalues i - hσH.eigenvalues j)
            ≤ ‖W i j‖ ^ 2 * (hρH.eigenvalues i * Real.log (hρH.eigenvalues i / hσH.eigenvalues j)) := hmul
          _ = ‖W i j‖ ^ 2 * (hρH.eigenvalues i * (Real.log (hρH.eigenvalues i / hσH.eigenvalues j) / Real.log 2)) * Real.log 2 := by
              field_simp [hlog2_pos.ne']
      · have hμ0 : hσH.eigenvalues j = 0 := le_antisymm (not_lt.mp hμ) (hσ.eigenvalues_nonneg j)
        have hW0 : W i j = 0 := by
          dsimp only [W, U, V]
          exact overlap_eq_zero_of_suppIncluded hρH hσH hsupp i j hlam hμ0
        rw [hW0]; simp [hμ]
    · have hlam0 : hρH.eigenvalues i = 0 := le_antisymm (not_lt.mp hlam) (hρ.eigenvalues_nonneg i)
      simp only [hlam0, lt_self_iff_false, false_and, ↓reduceIte, mul_zero, zero_sub, mul_neg]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (hσ.eigenvalues_nonneg j))) hlog2_pos.le
  have hsum_diff : ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * (hρH.eigenvalues i - hσH.eigenvalues j) = 0 := by
    have h1 : ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * hρH.eigenvalues i = ∑ i : I, hρH.eigenvalues i := by
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, overlap_row_sum hU'U hVV' i, one_mul]
    have h2 : ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * hσH.eigenvalues j = ∑ j : I, hσH.eigenvalues j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, overlap_col_sum hUU' hV'V j, one_mul]
    have htr_eq : ∑ i : I, hρH.eigenvalues i = ∑ j : I, hσH.eigenvalues j := by
      have hρt : ((∑ i : I, hρH.eigenvalues i : ℝ) : ℂ) = ρ.trace := by
        rw [Complex.ofReal_sum]; exact hρH.trace_eq_sum_eigenvalues.symm
      have hσt : ((∑ j : I, hσH.eigenvalues j : ℝ) : ℂ) = σ.trace := by
        rw [Complex.ofReal_sum]; exact hσH.trace_eq_sum_eigenvalues.symm
      have hc : ((∑ i : I, hρH.eigenvalues i : ℝ) : ℂ) = ((∑ j : I, hσH.eigenvalues j : ℝ) : ℂ) :=
        hρt.trans (htr.trans hσt.symm)
      exact_mod_cast hc
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, htr_eq, sub_self]
  simp only [qRelEnt, hρH, hσH, and_self, ↓reduceDIte]
  calc (0 : ℝ) = (∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * (hρH.eigenvalues i - hσH.eigenvalues j)) / Real.log 2 := by
        rw [hsum_diff, zero_div]
    _ = ∑ i : I, ∑ j : I, (‖W i j‖ ^ 2 * (hρH.eigenvalues i - hσH.eigenvalues j)) / Real.log 2 := by
        simp [Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

/-- Spectral functional calculus respects unitary conjugation:
`matFunc f (U M Uᴴ) = U * matFunc f M * Uᴴ` (and in particular for `matLog`). -/
lemma matFunc_unitary_conj (f : ℝ → ℝ) {U : Matrix I I ℂ} (hU : Uᴴ * U = 1)
    {M : Matrix I I ℂ} (hM : M.IsHermitian) :
    matFunc f (U * M * Uᴴ) = U * matFunc f M * Uᴴ := by
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUMU : (U * M * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  rw [matFunc_eq_of_isHermitian _ hUMU, matFunc_eq_of_isHermitian _ hM]
  -- Let `V₁ = hUMU.eigenvectorUnitary`, `V₂ = U * hM.eigenvectorUnitary`.
  -- Both diagonalize `U * M * Uᴴ`, so `V₁ᴴ * V₂` commutes with the eigenvalue diagonals!
  let V₁ : Matrix I I ℂ := hUMU.eigenvectorUnitary
  let V₂ : Matrix I I ℂ := U * hM.eigenvectorUnitary
  let d₁ : I → ℝ := hUMU.eigenvalues
  let d₂ : I → ℝ := hM.eigenvalues
  let Q : Matrix I I ℂ := V₁ᴴ * V₂
  have hV₁'V₁ : V₁ᴴ * V₁ = 1 := eigenvectorUnitary_mul_left hUMU
  have hV₁V₁' : V₁ * V₁ᴴ = 1 := eigenvectorUnitary_mul_right hUMU
  have hV₂'V₂ : V₂ᴴ * V₂ = 1 := by
    calc V₂ᴴ * V₂ = (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (Uᴴ * U) *
          (hM.eigenvectorUnitary : Matrix I I ℂ) := by
            simp [V₂, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, eigenvectorUnitary_mul_left hM]
  have hV₂V₂' : V₂ * V₂ᴴ = 1 := mul_eq_one_comm.mp hV₂'V₂
  have hdiag_eq : Matrix.diagonal (fun i => (d₁ i : ℂ)) * Q =
      Q * Matrix.diagonal (fun j => (d₂ j : ℂ)) := by
    have h1 := spectral_decomp_mat hUMU
    have h2 : U * M * Uᴴ = V₂ * Matrix.diagonal (fun j => (d₂ j : ℂ)) * V₂ᴴ := by
      conv_lhs => rw [spectral_decomp_mat hM]
      simp [V₂, d₂, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc Matrix.diagonal (fun i => (d₁ i : ℂ)) * Q
        = V₁ᴴ * (V₁ * Matrix.diagonal (fun i => (d₁ i : ℂ)) * V₁ᴴ) * V₂ := by
          simp [Q, ← Matrix.mul_assoc, hV₁'V₁]
      _ = V₁ᴴ * (U * M * Uᴴ) * V₂ := by rw [← h1]
      _ = V₁ᴴ * (V₂ * Matrix.diagonal (fun j => (d₂ j : ℂ)) * V₂ᴴ) * V₂ := by rw [h2]
      _ = Q * Matrix.diagonal (fun j => (d₂ j : ℂ)) * (V₂ᴴ * V₂) := by
          simp [Q, Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun j => (d₂ j : ℂ)) := by rw [hV₂'V₂, Matrix.mul_one]
  -- Therefore `Q i j = 0` whenever `d₁ i ≠ d₂ j`, so `diag(f ∘ d₁) * Q = Q * diag(f ∘ d₂)`!
  have hf_eq : Matrix.diagonal (fun i => (f (d₁ i) : ℂ)) * Q =
      Q * Matrix.diagonal (fun j => (f (d₂ j) : ℂ)) := by
    ext i j
    have hij := congrFun (congrFun hdiag_eq i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases heq : d₁ i = d₂ j
    · rw [heq, mul_comm]
    · have hne : (d₁ i : ℂ) ≠ (d₂ j : ℂ) := by exact_mod_cast heq
      have hQ0 : Q i j = 0 := by
        have hsub : ((d₁ i : ℂ) - (d₂ j : ℂ)) * Q i j = 0 := by
          rw [sub_mul, hij, mul_comm, sub_self]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      simp [hQ0]
  have hres : V₁ * Matrix.diagonal (fun i => (f (d₁ i) : ℂ)) * V₁ᴴ =
      V₂ * Matrix.diagonal (fun j => (f (d₂ j) : ℂ)) * V₂ᴴ :=
    unitary_intertwine_eq hV₁V₁' hV₂V₂' hf_eq
  simpa [V₁, V₂, d₁, d₂, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hres

/-- Unitary invariance of `qRelEnt`: `D(U ρ Uᴴ ‖ U σ Uᴴ) = D(ρ ‖ σ)`. -/
theorem qRelEnt_unitary_conj {U : Matrix I I ℂ} (hU : Uᴴ * U = 1)
    {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt (U * ρ * Uᴴ) (U * σ * Uᴴ) = qRelEnt ρ σ := by
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hρ' : (U * ρ * Uᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same U
  have hσ' : (U * σ * Uᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same U
  have hsupp' : suppIncluded (U * ρ * Uᴴ) (U * σ * Uᴴ) := by
    intro v hv
    have h1 : σ.mulVec (Uᴴ.mulVec v) = 0 := by
      have h2 : (Uᴴ * (U * σ * Uᴴ)).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have h3 : Uᴴ * (U * σ * Uᴴ) = σ * Uᴴ := by
        calc Uᴴ * (U * σ * Uᴴ) = (Uᴴ * U) * σ * Uᴴ := by simp [Matrix.mul_assoc]
          _ = σ * Uᴴ := by rw [hU, Matrix.one_mul]
      rw [h3, ← Matrix.mulVec_mulVec] at h2
      exact h2
    have h4 : ρ.mulVec (Uᴴ.mulVec v) = 0 := hsupp _ h1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h4, Matrix.mulVec_zero]
  rw [qRelEnt_eq_trace_log hρ' hσ' hsupp', qRelEnt_eq_trace_log hρ hσ hsupp]
  have hlogρ : matLog (U * ρ * Uᴴ) = U * matLog ρ * Uᴴ :=
    matFunc_unitary_conj _ hU hρ.isHermitian
  have hlogσ : matLog (U * σ * Uᴴ) = U * matLog σ * Uᴴ :=
    matFunc_unitary_conj _ hU hσ.isHermitian
  rw [hlogρ, hlogσ]
  have hsub : U * matLog ρ * Uᴴ - U * matLog σ * Uᴴ = U * (matLog ρ - matLog σ) * Uᴴ := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have htr : (U * ρ * Uᴴ * (U * (matLog ρ - matLog σ) * Uᴴ)).trace =
      (ρ * (matLog ρ - matLog σ)).trace := by
    calc (U * ρ * Uᴴ * (U * (matLog ρ - matLog σ) * Uᴴ)).trace
        = (U * ρ * (Uᴴ * U) * (matLog ρ - matLog σ) * Uᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (U * (ρ * (matLog ρ - matLog σ)) * Uᴴ).trace := by
          rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (ρ * (matLog ρ - matLog σ)))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * (ρ * (matLog ρ - matLog σ))).trace := by rw [Matrix.mul_assoc]
      _ = (ρ * (matLog ρ - matLog σ)).trace := by rw [hU, Matrix.one_mul]
  rw [htr]

/-- Scaling the second argument: `D(ρ ‖ c σ) = D(ρ ‖ σ) - (Tr ρ).re * log₂ c` for `c > 0`. -/
theorem qRelEnt_smul_right {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ)
    {c : ℝ} (hc : 0 < c) :
    qRelEnt ρ ((c : ℂ) • σ) = qRelEnt ρ σ - ρ.trace.re * log2 c := by
  have hσc : ((c : ℂ) • σ).PosSemidef := hσ.smul (Complex.zero_le_real.mpr hc.le)
  have hsuppc : suppIncluded ρ ((c : ℂ) • σ) := by
    intro v hv
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have h1 : σ.mulVec v = 0 := by
      rw [Matrix.smul_mulVec] at hv
      exact (smul_eq_zero.mp hv).resolve_left hc_ne
    exact hsupp v h1
  rw [qRelEnt_eq_trace_log hρ hσc hsuppc, qRelEnt_eq_trace_log hρ hσ hsupp]
  -- `matLog (c • σ) = matLog σ + (log₂ c) • P_{supp σ}`
  have hlog_smul : (ρ * matLog ((c : ℂ) • σ)).trace =
      (ρ * matLog σ).trace + ((log2 c : ℝ) : ℂ) * ρ.trace := by
    have hσH := hσ.isHermitian
    have hσcH := hσc.isHermitian
    let V : Matrix I I ℂ := hσH.eigenvectorUnitary
    let Vc : Matrix I I ℂ := hσcH.eigenvectorUnitary
    let Q : Matrix I I ℂ := Vcᴴ * V
    have hV'V : Vᴴ * V = 1 := eigenvectorUnitary_mul_left hσH
    have hVV' : V * Vᴴ = 1 := eigenvectorUnitary_mul_right hσH
    have hVc'Vc : Vcᴴ * Vc = 1 := eigenvectorUnitary_mul_left hσcH
    have hVcVc' : Vc * Vcᴴ = 1 := eigenvectorUnitary_mul_right hσcH
    have hdiag_eq : Matrix.diagonal (fun i => (hσcH.eigenvalues i : ℂ)) * Q =
        Q * Matrix.diagonal (fun j => ((c * hσH.eigenvalues j : ℝ) : ℂ)) := by
      have h1 := spectral_decomp_mat hσcH
      have h2 : (c : ℂ) • σ = V * Matrix.diagonal (fun j => ((c * hσH.eigenvalues j : ℝ) : ℂ)) * Vᴴ := by
        conv_lhs => arg 2; rw [spectral_decomp_mat hσH]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_mul]
      calc Matrix.diagonal (fun i => (hσcH.eigenvalues i : ℂ)) * Q
          = Vcᴴ * (Vc * Matrix.diagonal (fun i => (hσcH.eigenvalues i : ℂ)) * Vcᴴ) * V := by
            simp [Q, ← Matrix.mul_assoc, hVc'Vc]
        _ = Vcᴴ * ((c : ℂ) • σ) * V := by rw [← h1]
        _ = Vcᴴ * (V * Matrix.diagonal (fun j => ((c * hσH.eigenvalues j : ℝ) : ℂ)) * Vᴴ) * V := by rw [h2]
        _ = Q * Matrix.diagonal (fun j => ((c * hσH.eigenvalues j : ℝ) : ℂ)) * (Vᴴ * V) := by
            simp [Q, Matrix.mul_assoc]
        _ = _ := by rw [hV'V, Matrix.mul_one]
    have hf_eq : Matrix.diagonal (fun i => ((if 0 < hσcH.eigenvalues i then log2 (hσcH.eigenvalues i) else 0 : ℝ) : ℂ)) * Q =
        Q * Matrix.diagonal (fun j => ((if 0 < hσH.eigenvalues j then log2 (hσH.eigenvalues j) + log2 c else 0 : ℝ) : ℂ)) := by
      ext i j
      have hij := congrFun (congrFun hdiag_eq i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
      by_cases heq : hσcH.eigenvalues i = c * hσH.eigenvalues j
      · rw [heq]
        by_cases hpos : 0 < hσH.eigenvalues j
        · have hcpos : 0 < c * hσH.eigenvalues j := mul_pos hc hpos
          rw [if_pos hcpos, if_pos hpos]
          have hlog : log2 (c * hσH.eigenvalues j) = log2 (hσH.eigenvalues j) + log2 c := by
            simp only [log2, Real.log_mul hc.ne' hpos.ne', add_div, add_comm]
          rw [hlog, mul_comm]
        · have h0 : hσH.eigenvalues j = 0 := le_antisymm (not_lt.mp hpos) (hσ.eigenvalues_nonneg j)
          simp [h0]
      · have hne : (hσcH.eigenvalues i : ℂ) ≠ ((c * hσH.eigenvalues j : ℝ) : ℂ) := by exact_mod_cast heq
        have hQ0 : Q i j = 0 := by
          have hsub : ((hσcH.eigenvalues i : ℂ) - ((c * hσH.eigenvalues j : ℝ) : ℂ)) * Q i j = 0 := by
            rw [sub_mul, hij, mul_comm, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
        simp [hQ0]
    -- Hence `matLog (c • σ) = matLog σ + (log2 c) • P_supp`
    let Psupp : Matrix I I ℂ := V * Matrix.diagonal (fun j => if 0 < hσH.eigenvalues j then (1 : ℂ) else 0) * Vᴴ
    have hmat : matLog ((c : ℂ) • σ) = matLog σ + ((log2 c : ℝ) : ℂ) • Psupp := by
      rw [matLog_eq_of_isHermitian hσcH, matLog_eq_of_isHermitian hσH]
      have h1 : Vc * Matrix.diagonal (fun i => ((if 0 < hσcH.eigenvalues i then log2 (hσcH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vcᴴ =
          V * Matrix.diagonal (fun j => ((if 0 < hσH.eigenvalues j then log2 (hσH.eigenvalues j) + log2 c else 0 : ℝ) : ℂ)) * Vᴴ :=
        unitary_intertwine_eq hVcVc' hVV' hf_eq
      change Vc * _ * Vcᴴ = _
      rw [h1]
      dsimp only [Psupp, V]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp [Complex.ofReal_add]
      · simp [h]
    -- Show `ρ * Psupp = ρ` using `suppIncluded ρ σ`
    have hρP : ρ * Psupp = ρ := by
      dsimp only [Psupp, V]
      exact mul_support_proj hσ hσH hsupp
    rw [hmat, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, hρP, smul_eq_mul]
  rw [Matrix.mul_sub, Matrix.trace_sub, hlog_smul, Matrix.mul_sub, Matrix.trace_sub]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- Complex conjugation preserves `qRelEnt`: `D(ρ̄ ‖ σ̄) = D(ρ ‖ σ)`. -/
theorem qRelEnt_conjMat {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt (conjMat ρ) (conjMat σ) = qRelEnt ρ σ := by
  have hρ' := conjMat_posSemidef hρ
  have hσ' := conjMat_posSemidef hσ
  have hsupp' : suppIncluded (conjMat ρ) (conjMat σ) := by
    intro v hv
    have h1 : σ.mulVec (fun i => star (v i)) = 0 := by
      ext i
      have hi := congrFun hv i
      have hstar : star ((conjMat σ).mulVec v i) = σ.mulVec (fun k => star (v k)) i := by
        simp [Matrix.mulVec, dotProduct, conjMat, star_sum, star_mul']
      rw [← hstar, hi, Pi.zero_apply, star_zero]
    have h2 := hsupp _ h1
    ext i
    have hi := congrFun h2 i
    have hstar : star (ρ.mulVec (fun k => star (v k)) i) = (conjMat ρ).mulVec v i := by
      simp [Matrix.mulVec, dotProduct, conjMat, star_sum, star_mul']
    rw [← hstar, hi, Pi.zero_apply, star_zero]
  -- `matLog (conjMat M) = conjMat (matLog M)`
  have hlog_conj : ∀ {M : Matrix I I ℂ} (hM : M.PosSemidef),
      matLog (conjMat M) = conjMat (matLog M) := by
    intro M hM
    have hMH := hM.isHermitian
    have hM'H := (conjMat_posSemidef hM).isHermitian
    let V₁ : Matrix I I ℂ := hM'H.eigenvectorUnitary
    let V₂ : Matrix I I ℂ := conjMat hMH.eigenvectorUnitary
    let Q : Matrix I I ℂ := V₁ᴴ * V₂
    have hV₁'V₁ : V₁ᴴ * V₁ = 1 := eigenvectorUnitary_mul_left hM'H
    have hV₁V₁' : V₁ * V₁ᴴ = 1 := eigenvectorUnitary_mul_right hM'H
    have hV₂'V₂ : V₂ᴴ * V₂ = 1 := by
      rw [show V₂ᴴ = conjMat (hMH.eigenvectorUnitary : Matrix I I ℂ)ᴴ from (conjMat_conjTranspose _).symm,
          ← conjMat_mul, eigenvectorUnitary_mul_left hMH]
      ext i j; by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]
    have hV₂V₂' : V₂ * V₂ᴴ = 1 := mul_eq_one_comm.mp hV₂'V₂
    have hdiag_eq : Matrix.diagonal (fun i => (hM'H.eigenvalues i : ℂ)) * Q =
        Q * Matrix.diagonal (fun j => (hMH.eigenvalues j : ℂ)) := by
      have h1 := spectral_decomp_mat hM'H
      have h2 : conjMat M = V₂ * Matrix.diagonal (fun j => (hMH.eigenvalues j : ℂ)) * V₂ᴴ := by
        conv_lhs => arg 1; rw [spectral_decomp_mat hMH]
        rw [conjMat_mul, conjMat_mul, conjMat_conjTranspose]
        congr 2; ext i j; by_cases h : i = j <;> simp [conjMat, h]
      calc Matrix.diagonal (fun i => (hM'H.eigenvalues i : ℂ)) * Q
          = V₁ᴴ * (V₁ * Matrix.diagonal (fun i => (hM'H.eigenvalues i : ℂ)) * V₁ᴴ) * V₂ := by
            simp [Q, ← Matrix.mul_assoc, hV₁'V₁]
        _ = V₁ᴴ * conjMat M * V₂ := by rw [← h1]
        _ = V₁ᴴ * (V₂ * Matrix.diagonal (fun j => (hMH.eigenvalues j : ℂ)) * V₂ᴴ) * V₂ := by rw [h2]
        _ = Q * Matrix.diagonal (fun j => (hMH.eigenvalues j : ℂ)) * (V₂ᴴ * V₂) := by
            simp [Q, Matrix.mul_assoc]
        _ = _ := by rw [hV₂'V₂, Matrix.mul_one]
    have hf_eq : Matrix.diagonal (fun i => ((if 0 < hM'H.eigenvalues i then log2 (hM'H.eigenvalues i) else 0 : ℝ) : ℂ)) * Q =
        Q * Matrix.diagonal (fun j => ((if 0 < hMH.eigenvalues j then log2 (hMH.eigenvalues j) else 0 : ℝ) : ℂ)) := by
      ext i j
      have hij := congrFun (congrFun hdiag_eq i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
      by_cases heq : hM'H.eigenvalues i = hMH.eigenvalues j
      · rw [heq, mul_comm]
      · have hne : (hM'H.eigenvalues i : ℂ) ≠ (hMH.eigenvalues j : ℂ) := by exact_mod_cast heq
        have hQ0 : Q i j = 0 := by
          have hsub : ((hM'H.eigenvalues i : ℂ) - (hMH.eigenvalues j : ℂ)) * Q i j = 0 := by
            rw [sub_mul, hij, mul_comm, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
        simp [hQ0]
    rw [matLog_eq_of_isHermitian hM'H, matLog_eq_of_isHermitian hMH]
    have h1 := unitary_intertwine_eq hV₁V₁' hV₂V₂' hf_eq
    change V₁ * _ * V₁ᴴ = _
    rw [h1]
    dsimp only [V₂]
    rw [conjMat_mul, conjMat_mul, conjMat_conjTranspose]
    congr 2; ext i j; by_cases h : i = j <;> simp [conjMat, h]
  rw [qRelEnt_eq_trace_log hρ' hσ' hsupp', qRelEnt_eq_trace_log hρ hσ hsupp,
      hlog_conj hρ, hlog_conj hσ]
  have hsub : conjMat (matLog ρ) - conjMat (matLog σ) = conjMat (matLog ρ - matLog σ) := by
    ext i j; simp [conjMat]
  rw [hsub, ← conjMat_mul]
  simp only [Matrix.trace, Matrix.diag, conjMat, Matrix.map_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_re]

/-- Reindexing by a bijection preserves `qRelEnt`. -/
theorem qRelEnt_submatrix_equiv (e : J ≃ I) {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt (ρ.submatrix e e) (σ.submatrix e e) = qRelEnt ρ σ := by
  have hρ' : (ρ.submatrix e e).PosSemidef := hρ.submatrix e
  have hσ' : (σ.submatrix e e).PosSemidef := hσ.submatrix e
  have hsupp' : suppIncluded (ρ.submatrix e e) (σ.submatrix e e) := by
    intro v hv
    have h1 : σ.mulVec (v ∘ e.symm) = 0 := by
      ext i
      have hi := congrFun hv (e.symm i)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Function.comp_apply, Pi.zero_apply] at hi ⊢
      rw [← hi]
      exact (e.sum_comp (fun k => σ i k * v (e.symm k))).symm |> fun h => by
        simpa [Equiv.symm_apply_apply] using h
    have h2 := hsupp _ h1
    ext j
    have hj := congrFun h2 (e j)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Pi.zero_apply] at hj ⊢
    rw [← hj]
    exact e.sum_comp (fun k => ρ (e j) k * v (e.symm k)) |> fun h => by
      simpa [Equiv.symm_apply_apply] using h
  have hlog_sub : ∀ {M : Matrix I I ℂ} (hM : M.PosSemidef),
      matLog (M.submatrix e e) = (matLog M).submatrix e e := by
    intro M hM
    have hMH := hM.isHermitian
    have hM'H := (hM.submatrix e).isHermitian
    let V₁ : Matrix J J ℂ := hM'H.eigenvectorUnitary
    let V₂ : Matrix J I ℂ := (hMH.eigenvectorUnitary : Matrix I I ℂ).submatrix e id
    let Q : Matrix J I ℂ := V₁ᴴ * V₂
    have hV₁'V₁ : V₁ᴴ * V₁ = 1 := eigenvectorUnitary_mul_left hM'H
    have hV₁V₁' : V₁ * V₁ᴴ = 1 := eigenvectorUnitary_mul_right hM'H
    have hV₂'V₂ : V₂ᴴ * V₂ = 1 := by
      ext i₁ i₂
      have h := congrFun (congrFun (eigenvectorUnitary_mul_left hMH) i₁) i₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V₂,
        Matrix.submatrix_apply, id_eq] at h ⊢
      rw [← h]
      exact e.sum_comp (fun k => star ((hMH.eigenvectorUnitary : Matrix I I ℂ) k i₁) *
        (hMH.eigenvectorUnitary : Matrix I I ℂ) k i₂)
    have hV₂V₂' : V₂ * V₂ᴴ = 1 := by
      ext j₁ j₂
      have h := congrFun (congrFun (eigenvectorUnitary_mul_right hMH) (e j₁)) (e j₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V₂,
        Matrix.submatrix_apply, id_eq] at h ⊢
      simpa [e.injective.eq_iff] using h
    have hdiag_eq : Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * Q =
        Q * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
      have h1 := spectral_decomp_mat hM'H
      have h2 : M.submatrix e e = V₂ * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * V₂ᴴ := by
        ext j₁ j₂
        have h := congrFun (congrFun (spectral_decomp_mat hMH) (e j₁)) (e j₂)
        simpa [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, V₂] using h
      calc Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * Q
          = V₁ᴴ * (V₁ * Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * V₁ᴴ) * V₂ := by
            simp [Q, ← Matrix.mul_assoc, hV₁'V₁]
        _ = V₁ᴴ * M.submatrix e e * V₂ := by rw [← h1]
        _ = V₁ᴴ * (V₂ * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * V₂ᴴ) * V₂ := by rw [h2]
        _ = Q * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (V₂ᴴ * V₂) := by
            simp [Q, Matrix.mul_assoc]
        _ = _ := by rw [hV₂'V₂, Matrix.mul_one]
    have hf_eq : Matrix.diagonal (fun j => ((if 0 < hM'H.eigenvalues j then log2 (hM'H.eigenvalues j) else 0 : ℝ) : ℂ)) * Q =
        Q * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) := by
      ext j i
      have hij := congrFun (congrFun hdiag_eq j) i
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
      by_cases heq : hM'H.eigenvalues j = hMH.eigenvalues i
      · rw [heq, mul_comm]
      · have hne : (hM'H.eigenvalues j : ℂ) ≠ (hMH.eigenvalues i : ℂ) := by exact_mod_cast heq
        have hQ0 : Q j i = 0 := by
          have hsub : ((hM'H.eigenvalues j : ℂ) - (hMH.eigenvalues i : ℂ)) * Q j i = 0 := by
            rw [sub_mul, hij, mul_comm, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
        simp [hQ0]
    rw [matLog_eq_of_isHermitian hM'H, matLog_eq_of_isHermitian hMH]
    have h1 := unitary_intertwine_eq hV₁V₁' hV₂V₂' hf_eq
    change V₁ * _ * V₁ᴴ = _
    rw [h1]
    ext j₁ j₂
    simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, V₂]
  rw [qRelEnt_eq_trace_log hρ' hσ' hsupp', qRelEnt_eq_trace_log hρ hσ hsupp,
      hlog_sub hρ, hlog_sub hσ]
  have htr : (ρ.submatrix e e * ((matLog ρ).submatrix e e - (matLog σ).submatrix e e)).trace =
      (ρ * (matLog ρ - matLog σ)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.submatrix_apply]
    trans (∑ j : J, ∑ i : I, ρ (e j) i * (matLog ρ i (e j) - matLog σ i (e j)))
    · refine Finset.sum_congr rfl fun j _ =>
        e.sum_comp (fun i => ρ (e j) i * (matLog ρ i (e j) - matLog σ i (e j)))
    · exact e.sum_comp (fun x => ∑ i : I, ρ x i * (matLog ρ i x - matLog σ i x))
  rw [htr]

/-- Tensor-product additivity of `qRelEnt`:
`D(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = (Tr ρ₂).re * D(ρ₁ ‖ σ₁) + (Tr ρ₁).re * D(ρ₂ ‖ σ₂)`. -/
theorem qRelEnt_kron {ρ₁ σ₁ : Matrix I I ℂ} {ρ₂ σ₂ : Matrix J J ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hsupp₁ : suppIncluded ρ₁ σ₁)
    (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef) (hsupp₂ : suppIncluded ρ₂ σ₂) :
    qRelEnt (kron ρ₁ ρ₂) (kron σ₁ σ₂) =
      ρ₂.trace.re * qRelEnt ρ₁ σ₁ + ρ₁.trace.re * qRelEnt ρ₂ σ₂ := by
  have hρ : (kron ρ₁ ρ₂).PosSemidef := kron_posSemidef hρ₁ hρ₂
  have hσ : (kron σ₁ σ₂).PosSemidef := kron_posSemidef hσ₁ hσ₂
  have hsupp : suppIncluded (kron ρ₁ ρ₂) (kron σ₁ σ₂) := by
    intro v hv
    -- Show `(σ₁ ⊗ σ₂) v = 0 → (ρ₁ ⊗ ρ₂) v = 0` via spectral basis of `σ₁` and `σ₂`
    have hV₁'V₁ := eigenvectorUnitary_mul_left hσ₁.isHermitian
    have hV₂'V₂ := eigenvectorUnitary_mul_left hσ₂.isHermitian
    let V₁ : Matrix I I ℂ := hσ₁.isHermitian.eigenvectorUnitary
    let V₂ : Matrix J J ℂ := hσ₂.isHermitian.eigenvectorUnitary
    let V := kron V₁ V₂
    have hV'V : Vᴴ * V = 1 := kron_unitary hV₁'V₁ hV₂'V₂
    have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV'V
    let w : I × J → ℂ := Vᴴ.mulVec v
    have hdiag : ∀ i j, hσ₁.isHermitian.eigenvalues i * hσ₂.isHermitian.eigenvalues j = 0 ∨ w (i, j) = 0 := by
      intro i j
      have h1 : (Vᴴ * kron σ₁ σ₂).mulVec v (i, j) = 0 := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Pi.zero_apply]
      have h2 : Vᴴ * kron σ₁ σ₂ =
          Matrix.diagonal (fun p : I × J => ((hσ₁.isHermitian.eigenvalues p.1 * hσ₂.isHermitian.eigenvalues p.2 : ℝ) : ℂ)) * Vᴴ := by
        have hspec : kron σ₁ σ₂ = V * Matrix.diagonal (fun p : I × J =>
            ((hσ₁.isHermitian.eigenvalues p.1 * hσ₂.isHermitian.eigenvalues p.2 : ℝ) : ℂ)) * Vᴴ := by
          conv_lhs => rw [spectral_decomp_mat hσ₁.isHermitian, spectral_decomp_mat hσ₂.isHermitian]
          rw [← kron_mul, ← kron_mul, ← kron_conjTranspose]
          congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
          by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
            simp [kron, hi, hj, Prod.mk.injEq, Complex.ofReal_mul]
        rw [hspec]
        let Dσ := Matrix.diagonal (fun p : I × J => ((hσ₁.isHermitian.eigenvalues p.1 * hσ₂.isHermitian.eigenvalues p.2 : ℝ) : ℂ))
        calc Vᴴ * (V * Dσ * Vᴴ) = (Vᴴ * V) * Dσ * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = Dσ * Vᴴ := by rw [hV'V, Matrix.one_mul]
      rw [h2, ← Matrix.mulVec_mulVec] at h1
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
      rcases mul_eq_zero.mp h1 with h0 | hw0
      · left; exact_mod_cast h0
      · right; exact hw0
    -- Write `v = V * w = ∑_{i,j} w(i,j) • (v₁_i ⊗ v₂_j)` and check `ρ₁ ⊗ ρ₂` kills every term
    have hv_eq : v = ∑ p : I × J, w p • prodVec (fun a => V₁ a p.1) (fun b => V₂ b p.2) := by
      have h1 : v = V.mulVec w := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, hVV', Matrix.one_mulVec]
      rw [h1]; ext ⟨a, b⟩
      simp [Matrix.mulVec, dotProduct, V, kron, prodVec, Finset.sum_apply, mul_comm, mul_left_comm]
    rw [hv_eq, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
    rw [Matrix.mulVec_smul]
    rcases hdiag i j with h0 | hw0
    · rcases mul_eq_zero.mp h0 with h1 | h2
      · have hσ₁0 : σ₁.mulVec (fun a => V₁ a i) = 0 := by
          rw [spectral_decomp_mat hσ₁.isHermitian, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hv1 : V₁ᴴ.mulVec (fun a => V₁ a i) = Pi.single i 1 := by
            ext k
            have h := congrFun (congrFun hV₁'V₁ k) i
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
            simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, V₁]
            rw [eq_comm]; exact h.symm
          rw [hv1]; ext k; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, h1]
        have hρ₁0 := hsupp₁ _ hσ₁0
        have hprod0 : (kron ρ₁ ρ₂).mulVec (prodVec (fun a => V₁ a i) (fun b => V₂ b j)) = 0 := by
          ext ⟨a, b⟩
          have ha := congrFun hρ₁0 a
          simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, prodVec,
            Fintype.sum_prod_type, Pi.zero_apply] at ha ⊢
          have hfact : (∑ x : I, ∑ y : J, ρ₁ a x * ρ₂ b y * (V₁ x i * V₂ y j)) =
              (∑ x : I, ρ₁ a x * V₁ x i) * (∑ y : J, ρ₂ b y * V₂ y j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hfact, ha, zero_mul]
        rw [hprod0, smul_zero]
      · have hσ₂0 : σ₂.mulVec (fun b => V₂ b j) = 0 := by
          rw [spectral_decomp_mat hσ₂.isHermitian, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hv2 : V₂ᴴ.mulVec (fun b => V₂ b j) = Pi.single j 1 := by
            ext k
            have h := congrFun (congrFun hV₂'V₂ k) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
            simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, V₂]
            rw [eq_comm]; exact h.symm
          rw [hv2]; ext k; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, h2]
        have hρ₂0 := hsupp₂ _ hσ₂0
        have hprod0 : (kron ρ₁ ρ₂).mulVec (prodVec (fun a => V₁ a i) (fun b => V₂ b j)) = 0 := by
          ext ⟨a, b⟩
          have hb := congrFun hρ₂0 b
          simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, prodVec,
            Fintype.sum_prod_type, Pi.zero_apply] at hb ⊢
          have hfact : (∑ x : I, ∑ y : J, ρ₁ a x * ρ₂ b y * (V₁ x i * V₂ y j)) =
              (∑ x : I, ρ₁ a x * V₁ x i) * (∑ y : J, ρ₂ b y * V₂ y j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hfact, hb, mul_zero]
        rw [hprod0, smul_zero]
    · rw [hw0, zero_smul]
  -- Helper: `(kron ρ₁ ρ₂ * matLog (kron M₁ M₂)).trace = ρ₂.trace * (ρ₁ * matLog M₁).trace + ρ₁.trace * (ρ₂ * matLog M₂).trace`
  -- whenever `suppIncluded ρ₁ M₁` and `suppIncluded ρ₂ M₂`
  have htr_kron_log : ∀ {M₁ : Matrix I I ℂ} {M₂ : Matrix J J ℂ}
      (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef),
      suppIncluded ρ₁ M₁ → suppIncluded ρ₂ M₂ →
      (kron ρ₁ ρ₂ * matLog (kron M₁ M₂)).trace =
        ρ₂.trace * (ρ₁ * matLog M₁).trace + ρ₁.trace * (ρ₂ * matLog M₂).trace := by
    intro M₁ M₂ hM₁ hM₂ hs₁ hs₂
    have hM := kron_posSemidef hM₁ hM₂
    have hMH := hM.isHermitian
    have hM₁H := hM₁.isHermitian
    have hM₂H := hM₂.isHermitian
    let V₁ : Matrix (I × J) (I × J) ℂ := hMH.eigenvectorUnitary
    let V₂ : Matrix (I × J) (I × J) ℂ := kron hM₁H.eigenvectorUnitary hM₂H.eigenvectorUnitary
    let Q : Matrix (I × J) (I × J) ℂ := V₁ᴴ * V₂
    have hV₁'V₁ : V₁ᴴ * V₁ = 1 := eigenvectorUnitary_mul_left hMH
    have hV₁V₁' : V₁ * V₁ᴴ = 1 := eigenvectorUnitary_mul_right hMH
    have hV₂'V₂ : V₂ᴴ * V₂ = 1 :=
      kron_unitary (eigenvectorUnitary_mul_left hM₁H) (eigenvectorUnitary_mul_left hM₂H)
    have hV₂V₂' : V₂ * V₂ᴴ = 1 := mul_eq_one_comm.mp hV₂'V₂
    have hdiag_eq : Matrix.diagonal (fun p => (hMH.eigenvalues p : ℂ)) * Q =
        Q * Matrix.diagonal (fun q : I × J => ((hM₁H.eigenvalues q.1 * hM₂H.eigenvalues q.2 : ℝ) : ℂ)) := by
      have h1 := spectral_decomp_mat hMH
      have h2 : kron M₁ M₂ = V₂ * Matrix.diagonal (fun q : I × J =>
          ((hM₁H.eigenvalues q.1 * hM₂H.eigenvalues q.2 : ℝ) : ℂ)) * V₂ᴴ := by
        conv_lhs => rw [spectral_decomp_mat hM₁H, spectral_decomp_mat hM₂H]
        rw [← kron_mul, ← kron_mul, ← kron_conjTranspose]
        congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
          simp [kron, hi, hj, Prod.mk.injEq, Complex.ofReal_mul]
      let Dprod := Matrix.diagonal (fun q : I × J => ((hM₁H.eigenvalues q.1 * hM₂H.eigenvalues q.2 : ℝ) : ℂ))
      calc Matrix.diagonal (fun p => (hMH.eigenvalues p : ℂ)) * Q
          = V₁ᴴ * (V₁ * Matrix.diagonal (fun p => (hMH.eigenvalues p : ℂ)) * V₁ᴴ) * V₂ := by
            simp [Q, ← Matrix.mul_assoc, hV₁'V₁]
        _ = V₁ᴴ * kron M₁ M₂ * V₂ := by rw [← h1]
        _ = V₁ᴴ * (V₂ * Dprod * V₂ᴴ) * V₂ := by rw [h2]
        _ = Q * Dprod * (V₂ᴴ * V₂) := by dsimp only [Q]; simp only [Matrix.mul_assoc]
        _ = Q * Dprod := by rw [hV₂'V₂, Matrix.mul_one]
    have hf_eq : Matrix.diagonal (fun p => ((if 0 < hMH.eigenvalues p then log2 (hMH.eigenvalues p) else 0 : ℝ) : ℂ)) * Q =
        Q * Matrix.diagonal (fun q : I × J =>
          ((if 0 < hM₁H.eigenvalues q.1 ∧ 0 < hM₂H.eigenvalues q.2 then
            log2 (hM₁H.eigenvalues q.1) + log2 (hM₂H.eigenvalues q.2) else 0 : ℝ) : ℂ)) := by
      ext p q
      have hij := congrFun (congrFun hdiag_eq p) q
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
      by_cases heq : hMH.eigenvalues p = hM₁H.eigenvalues q.1 * hM₂H.eigenvalues q.2
      · rw [heq]
        have hpos_iff : 0 < hM₁H.eigenvalues q.1 * hM₂H.eigenvalues q.2 ↔
            0 < hM₁H.eigenvalues q.1 ∧ 0 < hM₂H.eigenvalues q.2 := by
          constructor
          · intro h
            have h1 := hM₁.eigenvalues_nonneg q.1
            have h2 := hM₂.eigenvalues_nonneg q.2
            exact ⟨lt_of_le_of_ne h1 (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h),
                   lt_of_le_of_ne h2 (fun h0 => by rw [← h0, mul_zero] at h; exact lt_irrefl _ h)⟩
          · rintro ⟨h1, h2⟩; exact mul_pos h1 h2
        by_cases hpos : 0 < hM₁H.eigenvalues q.1 ∧ 0 < hM₂H.eigenvalues q.2
        · rw [if_pos (hpos_iff.mpr hpos), if_pos hpos]
          have hlog : log2 (hM₁H.eigenvalues q.1 * hM₂H.eigenvalues q.2) =
              log2 (hM₁H.eigenvalues q.1) + log2 (hM₂H.eigenvalues q.2) := by
            simp only [log2, Real.log_mul hpos.1.ne' hpos.2.ne', add_div]
          rw [hlog, mul_comm]
        · rw [if_neg (mt hpos_iff.mp hpos), if_neg hpos]; simp
      · have hne : (hMH.eigenvalues p : ℂ) ≠ ((hM₁H.eigenvalues q.1 * hM₂H.eigenvalues q.2 : ℝ) : ℂ) := by
          exact_mod_cast heq
        have hQ0 : Q p q = 0 := by
          have hsub : ((hMH.eigenvalues p : ℂ) - ((hM₁H.eigenvalues q.1 * hM₂H.eigenvalues q.2 : ℝ) : ℂ)) * Q p q = 0 := by
            rw [sub_mul, hij, mul_comm, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
        simp [hQ0]
    let P₁ : Matrix I I ℂ := (hM₁H.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => if 0 < hM₁H.eigenvalues i then (1 : ℂ) else 0) *
      (hM₁H.eigenvectorUnitary : Matrix I I ℂ)ᴴ
    let P₂ : Matrix J J ℂ := (hM₂H.eigenvectorUnitary : Matrix J J ℂ) *
      Matrix.diagonal (fun j => if 0 < hM₂H.eigenvalues j then (1 : ℂ) else 0) *
      (hM₂H.eigenvectorUnitary : Matrix J J ℂ)ᴴ
    have hlog_eq : matLog (kron M₁ M₂) = kron (matLog M₁) P₂ + kron P₁ (matLog M₂) := by
      rw [matLog_eq_of_isHermitian hMH, matLog_eq_of_isHermitian hM₁H, matLog_eq_of_isHermitian hM₂H]
      have h1 := unitary_intertwine_eq hV₁V₁' hV₂V₂' hf_eq
      change V₁ * _ * V₁ᴴ = _
      rw [h1]
      dsimp only [V₂, P₁, P₂]
      rw [← kron_mul, ← kron_mul, ← kron_conjTranspose, ← kron_mul, ← kron_mul, ← kron_conjTranspose,
        ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi; subst hj
        simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, kron, Matrix.kroneckerMap_apply]
        by_cases h1' : 0 < hM₁H.eigenvalues i₁ <;> by_cases h2' : 0 < hM₂H.eigenvalues j₁ <;>
          simp [h1', h2', Complex.ofReal_add]
      · simp [kron, hi, hj, Prod.mk.injEq]
      · simp [kron, hi, hj, Prod.mk.injEq]
      · simp [kron, hi, hj, Prod.mk.injEq]
    have hρ₁P₁ : ρ₁ * P₁ = ρ₁ := by dsimp only [P₁]; exact mul_support_proj hM₁ hM₁H hs₁
    have hρ₂P₂ : ρ₂ * P₂ = ρ₂ := by dsimp only [P₂]; exact mul_support_proj hM₂ hM₂H hs₂
    rw [hlog_eq, Matrix.mul_add, Matrix.trace_add, kron_mul, kron_mul, kron_trace, kron_trace,
        hρ₁P₁, hρ₂P₂]
    ring
  rw [qRelEnt_eq_trace_log hρ hσ hsupp, qRelEnt_eq_trace_log hρ₁ hσ₁ hsupp₁,
      qRelEnt_eq_trace_log hρ₂ hσ₂ hsupp₂]
  rw [Matrix.mul_sub, Matrix.trace_sub,
      htr_kron_log hρ₁ hρ₂ (fun _ h => h) (fun _ h => h),
      htr_kron_log hσ₁ hσ₂ hsupp₁ hsupp₂]
  have h1 := hermitian_trace_im hρ₁.isHermitian
  have h2 := hermitian_trace_im hρ₂.isHermitian
  have hre : ∀ (z w : ℂ), z.im = 0 → (z * w).re = z.re * w.re := fun z w hz => by
    simp [Complex.mul_re, hz]
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Complex.add_re]
  rw [hre ρ₂.trace _ h2, hre ρ₁.trace _ h1, hre ρ₂.trace _ h2, hre ρ₁.trace _ h1]
  ring

/-- Classical divergence reduction for mutually orthogonal projections:
if `P_k` are mutually orthogonal nonzero projections, `ρ = ∑ k, (p k / Tr P_k) • P_k`, and
`σ = ∑ k, (q k / Tr P_k) • P_k` with `p k ≥ 0`, `q k > 0` whenever `p k > 0`, then
`qRelEnt ρ σ = ∑ k, if 0 < p k then p k * log2 (p k / q k) else 0`. -/
theorem qRelEnt_classical_orthogonal {K : Type*} [Fintype K] [DecidableEq K]
    (P : K → Matrix I I ℂ)
    (hH : ∀ k, (P k).IsHermitian)
    (hidem : ∀ k, P k * P k = P k)
    (horth : ∀ k₁ k₂, k₁ ≠ k₂ → P k₁ * P k₂ = 0)
    (htr : ∀ k, 0 < (P k).trace.re)
    (p q : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (hsupp_pq : ∀ k, 0 < p k → 0 < q k) :
    let ρ := ∑ k : K, (((p k / (P k).trace.re : ℝ) : ℂ) • P k)
    let σ := ∑ k : K, (((q k / (P k).trace.re : ℝ) : ℂ) • P k)
    qRelEnt ρ σ = ∑ k : K, if 0 < p k then p k * log2 (p k / q k) else 0 := by
  intro ρ σ
  have hP_pos : ∀ k, (P k).PosSemidef := fun k => by
    rw [← hidem k]
    simpa [(hH k).eq] using Matrix.posSemidef_conjTranspose_mul_self (P k)
  have hP_tr_real : ∀ k, (P k).trace = ((P k).trace.re : ℂ) := fun k => by
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact hermitian_trace_im (hH k)
  have hρ_pos : ρ.PosSemidef :=
    posSemidef_sum Finset.univ _ fun k _ =>
      (hP_pos k).smul (Complex.zero_le_real.mpr (div_nonneg (hp k) (htr k).le))
  have hσ_pos : σ.PosSemidef :=
    posSemidef_sum Finset.univ _ fun k _ =>
      (hP_pos k).smul (Complex.zero_le_real.mpr (div_nonneg (hq k) (htr k).le))
  -- Compute `matLog (∑ k, c_k • P_k)` directly via `matFunc`!
  have hmatLog_sum : ∀ (c : K → ℝ) (hc : ∀ k, 0 ≤ c k),
      let M := ∑ k : K, (c k : ℂ) • P k
      M * matLog M = ∑ k : K, ((if 0 < c k then c k * log2 (c k) else 0 : ℝ) : ℂ) • P k ∧
      (∀ k, P k * matLog M = ((if 0 < c k then log2 (c k) else 0 : ℝ) : ℂ) • P k) := by
    intro c hc M
    have hM_pos : M.PosSemidef :=
      posSemidef_sum Finset.univ _ fun k _ => (hP_pos k).smul (Complex.zero_le_real.mpr (hc k))
    have hMH := hM_pos.isHermitian
    let U : Matrix I I ℂ := hMH.eigenvectorUnitary
    have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hMH
    have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hMH
    -- For each `k`, `P k * M = c k • P k`, so `P k * U * diag(ev) = c k • (P k * U)`
    have hPM : ∀ k, P k * M = (c k : ℂ) • P k := fun k => by
      dsimp only [M]
      rw [Matrix.mul_sum, Finset.sum_eq_single k]
      · rw [Matrix.mul_smul, hidem k]
      · intro k' _ hk'; rw [Matrix.mul_smul, horth k k' (Ne.symm hk'), smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hP_log : ∀ k, P k * matLog M = ((if 0 < c k then log2 (c k) else 0 : ℝ) : ℂ) • P k := by
      intro k
      have hPU : (P k * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) =
          (c k : ℂ) • (P k * U) := by
        calc (P k * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ))
            = P k * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * U := by
              simp [Matrix.mul_assoc, hU'U]
          _ = P k * M * U := by rw [← spectral_decomp_mat hMH]
          _ = (c k : ℂ) • (P k * U) := by rw [hPM k, Matrix.smul_mul]
      have hPU_f : (P k * U) * Matrix.diagonal (fun i =>
            ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) =
          ((if 0 < c k then log2 (c k) else 0 : ℝ) : ℂ) • (P k * U) := by
        ext a i
        have hai := congrFun (congrFun hPU a) i
        simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hai ⊢
        by_cases heq : hMH.eigenvalues i = c k
        · rw [heq, mul_comm]
        · have hne : (hMH.eigenvalues i : ℂ) ≠ (c k : ℂ) := by exact_mod_cast heq
          have h0 : (P k * U) a i = 0 := by
            have hsub : ((hMH.eigenvalues i : ℂ) - (c k : ℂ)) * (P k * U) a i = 0 := by
              rw [sub_mul, mul_comm (hMH.eigenvalues i : ℂ), hai, sub_self]
            exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
          simp [h0]
      rw [matLog_eq_of_isHermitian hMH]
      have hstep : ∀ (A B C : Matrix I I ℂ) (a : ℂ),
          (A * B) * C = a • (A * B) → B * Bᴴ = 1 → A * (B * C * Bᴴ) = a • A := fun A B C a h1 h2 => by
        calc A * (B * C * Bᴴ) = ((A * B) * C) * Bᴴ := by simp only [Matrix.mul_assoc]
          _ = (a • (A * B)) * Bᴴ := by rw [h1]
          _ = a • (A * (B * Bᴴ)) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
          _ = a • A := by rw [h2, Matrix.mul_one]
      exact hstep (P k) U _ _ hPU_f hUU'
    refine ⟨?_, hP_log⟩
    dsimp only [M]
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, hP_log k, smul_smul]
    congr 1; split_ifs <;> simp [Complex.ofReal_mul]
  have hsupp : suppIncluded ρ σ := by
    intro v hv
    have hP_kill : ∀ k, 0 < q k → (P k).mulVec v = 0 := by
      intro k hqk
      have h1 : (P k * σ).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have h2 : P k * σ = ((q k / (P k).trace.re : ℝ) : ℂ) • P k := by
        dsimp only [σ]
        rw [Matrix.mul_sum, Finset.sum_eq_single k]
        · rw [Matrix.mul_smul, hidem k]
        · intro k' _ hk'; rw [Matrix.mul_smul, horth k k' (Ne.symm hk'), smul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h2, Matrix.smul_mulVec] at h1
      have hc : ((q k / (P k).trace.re : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos hqk (htr k)).ne'
      exact (smul_eq_zero.mp h1).resolve_left hc
    dsimp only [ρ]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.smul_mulVec]
    by_cases hpk : 0 < p k
    · rw [hP_kill k (hsupp_pq k hpk), smul_zero]
    · have hp0 : p k = 0 := le_antisymm (not_lt.mp hpk) (hp k)
      simp [hp0]
  rw [qRelEnt_eq_trace_log hρ_pos hσ_pos hsupp, Matrix.mul_sub, Matrix.trace_sub]
  have h1 := (hmatLog_sum (fun k => p k / (P k).trace.re) (fun k => div_nonneg (hp k) (htr k).le)).1
  have h2 := (hmatLog_sum (fun k => q k / (P k).trace.re) (fun k => div_nonneg (hq k) (htr k).le)).2
  have hρ_logσ : ρ * matLog σ =
      ∑ k : K, (((p k / (P k).trace.re : ℝ) *
        (if 0 < q k / (P k).trace.re then log2 (q k / (P k).trace.re) else 0) : ℝ) : ℂ) • P k := by
    dsimp only [ρ]
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, h2 k, smul_smul, Complex.ofReal_mul]
  rw [h1, hρ_logσ, Matrix.trace_sum, Matrix.trace_sum, Complex.sub_re, Complex.re_sum,
      Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_smul, hP_tr_real k, smul_eq_mul, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  have htk := htr k
  by_cases hpk : 0 < p k
  · have hqk : 0 < q k := hsupp_pq k hpk
    have hpd : 0 < p k / (P k).trace.re := div_pos hpk htk
    have hqd : 0 < q k / (P k).trace.re := div_pos hqk htk
    rw [if_pos hpk, if_pos hpd, if_pos hqd]
    have hlog_div : log2 (p k / (P k).trace.re) - log2 (q k / (P k).trace.re) = log2 (p k / q k) := by
      simp only [log2, Real.log_div hpk.ne' htk.ne', Real.log_div hqk.ne' htk.ne',
        Real.log_div hpk.ne' hqk.ne']
      ring
    calc p k / (P k).trace.re * log2 (p k / (P k).trace.re) * (P k).trace.re -
          p k / (P k).trace.re * log2 (q k / (P k).trace.re) * (P k).trace.re
        = p k * (log2 (p k / (P k).trace.re) - log2 (q k / (P k).trace.re)) := by
          field_simp [htk.ne']
      _ = p k * log2 (p k / q k) := by rw [hlog_div]
  · have hp0 : p k = 0 := le_antisymm (not_lt.mp hpk) (hp k)
    simp [hp0]

end RelativeEntropyBasics

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
