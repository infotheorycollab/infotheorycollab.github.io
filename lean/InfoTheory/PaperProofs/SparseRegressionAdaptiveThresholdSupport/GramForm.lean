import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Net
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Model
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The normalized Gram matrix, its blocks, and the bilinear form of the design. -/

open Real Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- `G = Xᵀ X / n`. -/
def gramMatrix (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / (n : ℝ)) • (Xᵀ * X)

/-- The block `G_{I,J}`. -/
def gramBlock (X : Matrix (Fin n) (Fin p) ℝ) (I J : Finset (Fin p)) : Matrix I J ℝ :=
  (gramMatrix X).submatrix (fun i => i.1) (fun j => j.1)

/-- Euclidean norm of a coefficient vector. -/
def vecNorm (v : Fin p → ℝ) : ℝ := ‖(WithLp.toLp 2 v : Obs p)‖

theorem vecNorm_sq (v : Fin p → ℝ) : vecNorm v ^ 2 = ∑ j, v j ^ 2 := by
  unfold vecNorm; rw [EuclideanSpace.real_norm_sq_eq]

theorem vecNorm_nonneg (v : Fin p → ℝ) : 0 ≤ vecNorm v := norm_nonneg _

theorem vecNorm_indicator (A : Finset (Fin p)) : vecNorm (regressionIndicator A) = √(A.card : ℝ) := by
  rw [← sqrt_sq (vecNorm_nonneg _), vecNorm_sq]
  congr 1
  simp [regressionIndicator]

/-- Extension by zero from a block of coordinates. -/
def extendZero (J : Finset (Fin p)) (u : J → ℝ) : Fin p → ℝ :=
  fun j => if h : j ∈ J then u ⟨j, h⟩ else 0

theorem sum_extendZero (J : Finset (Fin p)) (u : J → ℝ) (f : Fin p → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
    ∑ j, f j (extendZero J u j) = ∑ j : J, f j.1 (u j) := by
  classical
  rw [← sum_subset (subset_univ J) (fun j _ hj => by simp [extendZero, hj, hf]),
    ← sum_coe_sort J (fun j => f j (extendZero J u j))]
  refine sum_congr rfl fun j _ => ?_
  simp [extendZero, j.2]

theorem extendZero_restrict {J : Finset (Fin p)} {u : Fin p → ℝ} (hu : ∀ j ∉ J, u j = 0) :
    extendZero J (fun j => u j.1) = u := by
  funext j
  by_cases h : j ∈ J
  · simp [extendZero, h]
  · simp [extendZero, h, hu j h]

theorem mulVec_extendZero (X : Matrix (Fin n) (Fin p) ℝ) (J : Finset (Fin p)) (u : J → ℝ) :
    X.mulVec (extendZero J u) = (X.submatrix id (fun j : J => j.1)).mulVec u := by
  funext i
  exact sum_extendZero J u (fun j x => X i j * x) (fun j => mul_zero _)

theorem vecNorm_extendZero (J : Finset (Fin p)) (u : J → ℝ) :
    vecNorm (extendZero J u) = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ J)‖ := by
  rw [← sqrt_sq (vecNorm_nonneg _), vecNorm_sq, EuclideanSpace.norm_eq]
  congr 1
  rw [sum_extendZero J u (fun _ x => x^2) (fun _ => by norm_num)]
  simp

theorem inner_design (X : Matrix (Fin n) (Fin p) ℝ) (u v : Fin p → ℝ) :
    ⟪designApply X u, designApply X v⟫ = (X.mulVec u) ⬝ᵥ (X.mulVec v) := by
  simp [designApply, PiLp.inner_apply, dotProduct, mul_comm]

/-- The block `G_{I,J}` represents the design inner product of vectors supported on `I`, `J`. -/
theorem gramBlock_form (X : Matrix (Fin n) (Fin p) ℝ) (I J : Finset (Fin p)) (u : I → ℝ) (v : J → ℝ) :
    u ⬝ᵥ (gramBlock X I J).mulVec v =
      ⟪designApply X (extendZero I u), designApply X (extendZero J v)⟫ / n := by
  have hb : gramBlock X I J = (1 / (n : ℝ)) •
      ((X.submatrix id (fun j : I => j.1))ᵀ * X.submatrix id (fun j : J => j.1)) := by
    ext i j
    simp [gramBlock, gramMatrix, Matrix.mul_apply]
  rw [hb, inner_design, mulVec_extendZero, mulVec_extendZero, smul_mulVec, dotProduct_smul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
  ring

/-- A matrix block norm bounds its bilinear form. -/
theorem abs_dotProduct_mulVec_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) :
    |u ⬝ᵥ A.mulVec v| ≤ ‖A‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ I)‖ *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ J)‖ := by
  have h1 : u ⬝ᵥ A.mulVec v = ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ I), WithLp.toLp 2 (A.mulVec v)⟫ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h2 := l2_opNorm_mulVec A (WithLp.toLp 2 v : EuclideanSpace ℝ J)
  calc _ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ I)‖ * (‖A‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ J)‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- A bound on the bilinear form bounds the block norm. -/
theorem opNorm_le_of_form {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (u : I → ℝ) (v : J → ℝ), |u ⬝ᵥ A.mulVec v| ≤
      C * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ I)‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ J)‖) :
    ‖A‖ ≤ C := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  change ‖(WithLp.toLp 2 (A.mulVec (WithLp.ofLp v)) : EuclideanSpace ℝ I)‖ ≤ C * ‖v‖
  set w : EuclideanSpace ℝ I := WithLp.toLp 2 (A.mulVec (WithLp.ofLp v)) with hw
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr h0
  have h1 := h (WithLp.ofLp w) (WithLp.ofLp v)
  have h2 : (WithLp.ofLp w) ⬝ᵥ A.mulVec (WithLp.ofLp v) = ‖w‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hw, dotProduct, sq]
  rw [h2, abs_of_nonneg (sq_nonneg _)] at h1
  change ‖w‖^2 ≤ C * ‖w‖ * ‖v‖ at h1
  nlinarith

/-- Quadratic control of a symmetric block on a quarter-net controls the operator norm. -/
theorem opNorm_le_of_net {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ)
    (hA : Aᵀ = A) {N : Finset (EuclideanSpace ℝ J)} (hN : ∀ v ∈ N, ‖v‖ = 1)
    (hcov : ∀ u : EuclideanSpace ℝ J, ‖u‖ = 1 → ∃ v ∈ N, ‖u - v‖ ≤ 1/4) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ v ∈ N, |(WithLp.ofLp v) ⬝ᵥ A.mulVec (WithLp.ofLp v)| ≤ τ) : ‖A‖ ≤ 2 * τ := by
  let B₀ : EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ J →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => (WithLp.ofLp u) ⬝ᵥ A.mulVec (WithLp.ofLp v))
      (fun u u' v => by simp [add_dotProduct])
      (fun c u v => by simp [smul_dotProduct])
      (fun u v v' => by simp [mulVec_add, dotProduct_add])
      (fun c u v => by simp [mulVec_smul, dotProduct_smul])
  let B := B₀.mkContinuous₂ ‖A‖ (fun u v => by
    rw [Real.norm_eq_abs]
    exact abs_dotProduct_mulVec_le A (WithLp.ofLp u) (WithLp.ofLp v))
  have hBapp (u v : EuclideanSpace ℝ J) : B u v = (WithLp.ofLp u) ⬝ᵥ A.mulVec (WithLp.ofLp v) := rfl
  have hsymm (u v : EuclideanSpace ℝ J) : B u v = B v u := by
    rw [hBapp, hBapp, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have hb := bilinear_le_of_net B hsymm hcov hN hτ (fun v hv => by rw [hBapp]; exact h v hv)
  refine opNorm_le_of_form A (by positivity) fun u v => ?_
  exact hb (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem gramBlock_symm (X : Matrix (Fin n) (Fin p) ℝ) (J : Finset (Fin p)) :
    (gramBlock X J J - 1)ᵀ = gramBlock X J J - 1 := by
  rw [transpose_sub, transpose_one]
  congr 1
  unfold gramBlock gramMatrix
  rw [transpose_submatrix, transpose_smul, transpose_mul, transpose_transpose]

/-- Control of a principal block controls the design form on vectors supported there. -/
theorem gram_form_le {X : Matrix (Fin n) (Fin p) ℝ} {J : Finset (Fin p)} {δ : ℝ}
    (h : ‖gramBlock X J J - 1‖ ≤ δ) {u v : Fin p → ℝ} (hu : ∀ j ∉ J, u j = 0) (hv : ∀ j ∉ J, v j = 0) :
    |⟪designApply X u, designApply X v⟫ / n - u ⬝ᵥ v| ≤ δ * vecNorm u * vecNorm v := by
  have e1 := extendZero_restrict hu
  have e2 := extendZero_restrict hv
  have h1 := abs_dotProduct_mulVec_le (gramBlock X J J - 1) (fun j => u j.1) (fun j => v j.1)
  rw [sub_mulVec, one_mulVec, dotProduct_sub, gramBlock_form, e1, e2, ← vecNorm_extendZero,
    ← vecNorm_extendZero, e1, e2] at h1
  have h3 : (fun j : J => u j.1) ⬝ᵥ (fun j : J => v j.1) = u ⬝ᵥ v := by
    unfold dotProduct
    conv_rhs => rw [← e2]
    exact (sum_extendZero J (fun j => v j.1) (fun j x => u j * x) (fun j => mul_zero _)).symm
  rw [h3] at h1
  refine h1.trans ?_
  gcongr
  · exact vecNorm_nonneg _
  · exact vecNorm_nonneg _

/-- Off-diagonal blocks inherit the bound of the principal block on the union. -/
theorem offDiagonal_le {X : Matrix (Fin n) (Fin p) ℝ} {I J U : Finset (Fin p)} (hd : Disjoint I J)
    (hI : I ⊆ U) (hJ : J ⊆ U) {δ : ℝ} (h : ‖gramBlock X U U - 1‖ ≤ δ) : ‖gramBlock X I J‖ ≤ δ := by
  refine opNorm_le_of_form _ ((norm_nonneg _).trans h) fun u v => ?_
  have hu : ∀ j ∉ U, extendZero I u j = 0 := fun j hj => by
    simp [extendZero, show j ∉ I from fun h => hj (hI h)]
  have hv : ∀ j ∉ U, extendZero J v j = 0 := fun j hj => by
    simp [extendZero, show j ∉ J from fun h => hj (hJ h)]
  have h1 := gram_form_le h hu hv
  have h0 : extendZero I u ⬝ᵥ extendZero J v = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ I
    · simp [extendZero, show j ∉ J from fun h => (disjoint_left.mp hd) hj h]
    · simp [extendZero, hj]
  rw [h0, sub_zero, ← gramBlock_form, vecNorm_extendZero, vecNorm_extendZero] at h1
  exact h1

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
