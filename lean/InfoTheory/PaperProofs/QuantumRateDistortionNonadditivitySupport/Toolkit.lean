import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Entropy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate linear algebra used in the purification-matrix converses

Vectors are plain functions `ι → ℂ`.  We record Cauchy–Schwarz, Bessel's inequality for finite
orthonormal families, Parseval for unitary matrices, and the singular-vector data of a rectangular
matrix `M` obtained from the spectral theorem for `M Mᴴ`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate BigOperators InnerProductSpace

variable {ι κ J : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Hilbert-space inner product `⟨u, v⟩ = ∑ conj(uᵢ) vᵢ`. -/
def ip (u v : ι → ℂ) : ℂ := star u ⬝ᵥ v

/-- Squared Euclidean norm. -/
def nsq (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

theorem ip_apply (u v : ι → ℂ) : ip u v = ∑ i, star (u i) * v i := rfl

theorem nsq_nonneg (u : ι → ℂ) : 0 ≤ nsq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_eq_mul_star (a : ℂ) : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * star a := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem ip_self (u : ι → ℂ) : ip u u = (nsq u : ℂ) := by
  simp only [ip_apply, nsq, Complex.ofReal_sum, normSq_eq_mul_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_mulVec_left {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m ι ℂ) (x : ι → ℂ) (y : m → ℂ) :
    ip (A *ᵥ x) y = ip x (Aᴴ *ᵥ y) := by
  unfold ip
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem ip_mulVec_mulVec {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m ι ℂ) (x y : ι → ℂ) :
    ip (A *ᵥ x) (A *ᵥ y) = ip x ((Aᴴ * A) *ᵥ y) := by
  rw [ip_mulVec_left, Matrix.mulVec_mulVec]

theorem nsq_mulVec {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m ι ℂ) (x : ι → ℂ) :
    ((nsq (A *ᵥ x) : ℝ) : ℂ) = ip x ((Aᴴ * A) *ᵥ x) := by
  rw [← ip_self, ip_mulVec_mulVec]

private def toE (u : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 u

private theorem inner_toE (u v : ι → ℂ) : ⟪toE u, toE v⟫_ℂ = ip u v := by
  unfold toE ip
  rw [EuclideanSpace.inner_toLp_toLp]
  exact dotProduct_comm _ _

private theorem norm_toE_sq (u : ι → ℂ) : ‖toE u‖ ^ 2 = nsq u := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Cauchy–Schwarz. -/
theorem norm_ip_sq_le (u v : ι → ℂ) : ‖ip u v‖ ^ 2 ≤ nsq u * nsq v := by
  rw [← inner_toE, ← norm_toE_sq, ← norm_toE_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem norm_ip_le (u v : ι → ℂ) : ‖ip u v‖ ≤ Real.sqrt (nsq u) * Real.sqrt (nsq v) := by
  rw [← Real.sqrt_mul (nsq_nonneg u)]
  exact Real.le_sqrt_of_sq_le (norm_ip_sq_le u v)

/-- Bessel's inequality for a finite orthonormal family. -/
theorem bessel [DecidableEq J] (T : Finset J) (e : J → ι → ℂ)
    (he : ∀ j ∈ T, ∀ k ∈ T, ip (e j) (e k) = if j = k then 1 else 0) (z : ι → ℂ) :
    ∑ j ∈ T, ‖ip (e j) z‖ ^ 2 ≤ nsq z := by
  let v : T → EuclideanSpace ℂ ι := fun j => toE (e j)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro j k
    simp only [v, inner_toE, he j j.2 k k.2, Subtype.ext_iff]
  have h := hv.sum_inner_products_le (toE z) (s := Finset.univ)
  rw [norm_toE_sq] at h
  simp only [v, inner_toE] at h
  rw [← Finset.sum_coe_sort T]
  exact h

/-- Parseval for a unitary matrix. -/
theorem parseval (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (z : ι → ℂ) :
    nsq (Uᴴ *ᵥ z) = nsq z := by
  apply Complex.ofReal_injective
  rw [nsq_mulVec, conjTranspose_conjTranspose, hU, one_mulVec, ip_self]

/-! ### Singular-vector data of a rectangular matrix -/

section SVD

variable (M : Matrix ι κ ℂ)

theorem herm_MMH : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M

/-- Eigenvalues of `M Mᴴ` (squared singular values of `M`). -/
def sv : ι → ℝ := (herm_MMH M).eigenvalues

/-- The unitary matrix whose columns are orthonormal eigenvectors of `M Mᴴ`. -/
def Umat : Matrix ι ι ℂ := ((herm_MMH M).eigenvectorUnitary : Matrix ι ι ℂ)

/-- Left singular vectors `uᵢ` (columns of `Umat`). -/
def lvec (i : ι) : ι → ℂ := fun r => Umat M r i

/-- `W = Mᴴ U`; its columns `wᵢ = Mᴴ uᵢ` have squared norms `sv i`. -/
def Wmat : Matrix κ ι ℂ := Mᴴ * Umat M

def wvec (i : ι) : κ → ℂ := fun c => Wmat M c i

theorem Umat_unit₁ : (Umat M)ᴴ * Umat M = 1 := ((herm_MMH M).eigenvectorUnitary).2.1
theorem Umat_unit₂ : Umat M * (Umat M)ᴴ = 1 := ((herm_MMH M).eigenvectorUnitary).2.2

theorem sv_nonneg (i : ι) : 0 ≤ sv M i :=
  (posSemidef_self_mul_conjTranspose M).eigenvalues_nonneg i

theorem MMH_eq : M * Mᴴ = Umat M * diagonal (fun i => (sv M i : ℂ)) * (Umat M)ᴴ := by
  have h := (herm_MMH M).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem WHW_eq : (Wmat M)ᴴ * Wmat M = diagonal (fun i => (sv M i : ℂ)) := by
  unfold Wmat
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc (Umat M)ᴴ * M * (Mᴴ * Umat M) = (Umat M)ᴴ * (M * Mᴴ) * Umat M := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [MMH_eq]
        simp only [← Matrix.mul_assoc, Umat_unit₁, Matrix.one_mul]
        rw [Matrix.mul_assoc, Umat_unit₁, Matrix.mul_one]

theorem M_eq : M = Umat M * (Wmat M)ᴴ := by
  unfold Wmat
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, Umat_unit₂,
    Matrix.one_mul]

theorem lvec_orth (i j : ι) : ip (lvec M i) (lvec M j) = if i = j then 1 else 0 := by
  have := congrFun (congrFun (Umat_unit₁ M) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply, ip_apply, lvec] using this

theorem lvec_complete (r s : ι) : ∑ i, lvec M i r * star (lvec M i s) = if r = s then 1 else 0 := by
  have := congrFun (congrFun (Umat_unit₂ M) r) s
  simpa [Matrix.mul_apply, Matrix.one_apply, lvec] using this

theorem M_expand (r : ι) (c : κ) : M r c = ∑ i, lvec M i r * star (wvec M i c) := by
  conv_lhs => rw [M_eq M]
  simp [Matrix.mul_apply, lvec, wvec]

theorem wvec_orth (i j : ι) : ip (wvec M i) (wvec M j) = if i = j then (sv M i : ℂ) else 0 := by
  have := congrFun (congrFun (WHW_eq M) i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at this
  rw [ip_apply]
  simpa [wvec] using this

theorem nsq_wvec (i : ι) : nsq (wvec M i) = sv M i := by
  apply Complex.ofReal_injective
  rw [← ip_self, wvec_orth]; simp

theorem ip_lvec_eq (i : ι) (φ : ι → ℂ) : ip (lvec M i) φ = ((Umat M)ᴴ *ᵥ φ) i := by
  simp [ip_apply, lvec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

/-- Quadratic form of `M Mᴴ` in the eigenbasis: `‖Mᴴ φ‖² = ∑ λᵢ |⟨uᵢ, φ⟩|²`. -/
theorem nsq_MH_apply (φ : ι → ℂ) :
    nsq (Mᴴ *ᵥ φ) = ∑ i, sv M i * ‖ip (lvec M i) φ‖ ^ 2 := by
  have h1 : Mᴴ *ᵥ φ = Wmat M *ᵥ ((Umat M)ᴴ *ᵥ φ) := by
    unfold Wmat
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Umat_unit₂, Matrix.mul_one]
  apply Complex.ofReal_injective
  rw [h1, nsq_mulVec, WHW_eq]
  simp only [ip_lvec_eq, Complex.ofReal_sum, Complex.ofReal_mul, normSq_eq_mul_star]
  rw [ip_apply]
  simp only [Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem S_MMH : S (M * Mᴴ) = ∑ i, negPLogP (sv M i) := S_eq_sum_eigenvalues (herm_MMH M)

theorem sum_sv : ∑ i, sv M i = ∑ r, ∑ c, ‖M r c‖ ^ 2 := by
  have h := (herm_MMH M).trace_eq_sum_eigenvalues
  have h2 : ((∑ i, sv M i : ℝ) : ℂ) = (M * Mᴴ).trace := by
    rw [h]; push_cast; rfl
  apply Complex.ofReal_injective
  rw [h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, normSq_eq_mul_star]

end SVD

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
