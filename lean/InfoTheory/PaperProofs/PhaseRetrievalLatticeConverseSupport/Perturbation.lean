import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.DyadicAmplitude
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealConverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Complete perturbation analysis for Lemma 5 (parts (a), (b), (c), and exact denominator
    clearing + Hadamard determinant bound in part (d)). -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Real orthogonal projector onto `ker(Aᵀ)`: `P = I_m - A (Aᵀ A)⁻¹ Aᵀ`. -/
noncomputable def realNullProjector {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  1 - A * (Aᵀ * A)⁻¹ * Aᵀ

/-- Real orthogonal projector onto `col(A)`: `P_U = A (Aᵀ A)⁻¹ Aᵀ`. -/
noncomputable def realColProjector {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

/-- Moore-Penrose pseudoinverse for full-column-rank real matrix: `A† = (Aᵀ A)⁻¹ Aᵀ`. -/
noncomputable def realPinv {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  (Aᵀ * A)⁻¹ * Aᵀ

theorem realNullProjector_add_colProjector {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    realNullProjector A + realColProjector A = 1 := by
  unfold realNullProjector realColProjector
  abel

theorem realNullProjector_mul {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) : realNullProjector A * A = 0 := by
  unfold realNullProjector
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (A * (Aᵀ * A)⁻¹) Aᵀ A,
    Matrix.mul_assoc A _ _, nonsing_inv_mul _ hA, Matrix.mul_one, sub_self]

theorem realPinv_mul {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) : realPinv A * A = 1 := by
  unfold realPinv
  rw [Matrix.mul_assoc, nonsing_inv_mul _ hA]

theorem realNullProjector_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    (realNullProjector A)ᵀ = realNullProjector A := by
  unfold realNullProjector
  rw [transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem realColProjector_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    (realColProjector A)ᵀ = realColProjector A := by
  unfold realColProjector
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem realColProjector_eq_mul_pinv {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    realColProjector A = A * realPinv A := by
  unfold realColProjector realPinv
  rw [Matrix.mul_assoc]

theorem realNullProjector_sq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) : realNullProjector A * realNullProjector A = realNullProjector A := by
  conv_lhs => rhs; unfold realNullProjector
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    realNullProjector_mul A hA, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

theorem realColProjector_sq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) : realColProjector A * realColProjector A = realColProjector A := by
  unfold realColProjector
  calc
    A * (Aᵀ * A)⁻¹ * Aᵀ * (A * (Aᵀ * A)⁻¹ * Aᵀ)
      = A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * (Aᵀ * A)⁻¹ * Aᵀ := by simp only [Matrix.mul_assoc]
    _ = A * (Aᵀ * A)⁻¹ * Aᵀ := by rw [nonsing_inv_mul _ hA, Matrix.mul_one]

/-- Euclidean norm squared equals `realEnergy`. -/
theorem norm_toLp_sq_eq_realEnergy {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = realEnergy v := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold realEnergy
  congr 1; ext i; simp [Real.norm_eq_abs]

/-- Helper: operator norm bound via Euclidean energy on vectors. -/
theorem l2_opNorm_le_of_energy {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin n → ℝ, realEnergy (M *ᵥ v) ≤ C ^ 2 * realEnergy v) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  let f := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  have h1 : ‖f x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow]
    have hx : ‖x‖ ^ 2 = realEnergy x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; unfold realEnergy; congr 1; ext i; simp [Real.norm_eq_abs]
    have hMx : ‖f x‖ ^ 2 = realEnergy (M *ᵥ x.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]; unfold realEnergy; congr 1; ext i
      simp [f, Matrix.toEuclideanLin, Real.norm_eq_abs]
    rw [hx, hMx]
    exact h x.ofLp
  change ‖f x‖ ≤ C * ‖x‖
  nlinarith [norm_nonneg (f x), norm_nonneg x, mul_nonneg hC (norm_nonneg x)]

/-- Applying operator norm to `realEnergy`: `realEnergy (M *ᵥ v) ≤ ‖M‖² * realEnergy v`. -/
theorem realEnergy_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    realEnergy (M *ᵥ v) ≤ ‖M‖ ^ 2 * realEnergy v := by
  let f := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  have h := ContinuousLinearMap.le_opNorm f (WithLp.toLp 2 v)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at hsq
  have hf : ‖f‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  have hfx : ‖f (WithLp.toLp 2 v)‖ ^ 2 = realEnergy (M *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]; unfold realEnergy; congr 1; ext i
    simp [f, Matrix.toEuclideanLin, Real.norm_eq_abs]
  rw [hf, hfx, norm_toLp_sq_eq_realEnergy] at hsq
  exact hsq

/-- Lemma 5(a), part 1: Frobenius-to-operator bound `‖Ã - A‖_op ≤ m δ` when `d ≤ m`. -/
theorem perturbed_matrix_opNorm_le {m d : ℕ} (hdm : d ≤ m)
    (A Atilde : Matrix (Fin m) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hobs : ∀ i j, |Atilde i j - A i j| ≤ δ) :
    ‖Atilde - A‖ ≤ (m : ℝ) * δ := by
  refine l2_opNorm_le_of_energy (Atilde - A) (by positivity) fun v => ?_
  have hcs : ∀ i : Fin m, ((Atilde - A) *ᵥ v) i ^ 2 ≤ (d : ℝ) * δ ^ 2 * realEnergy v := by
    intro i
    have h1 : ((Atilde - A) *ᵥ v) i ^ 2 ≤
        (∑ j : Fin d, ((Atilde - A) i j) ^ 2) * (∑ j : Fin d, (v j) ^ 2) := by
      simpa [mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) (fun j => (Atilde - A) i j) v
    have h2 : ∑ j : Fin d, ((Atilde - A) i j) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
      calc
        ∑ j : Fin d, ((Atilde - A) i j) ^ 2
          ≤ ∑ _j : Fin d, δ ^ 2 := by
            refine sum_le_sum fun j _ => ?_
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hobs i j) 2
        _ = (d : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    realEnergy ((Atilde - A) *ᵥ v)
      ≤ ∑ _i : Fin m, (d : ℝ) * δ ^ 2 * realEnergy v := sum_le_sum fun i _ => hcs i
    _ = (m : ℝ) * (d : ℝ) * δ ^ 2 * realEnergy v := by simp [nsmul_eq_mul]; ring
    _ ≤ ((m : ℝ) * δ) ^ 2 * realEnergy v := by
        have hdm' : (d : ℝ) ≤ m := by exact_mod_cast hdm
        have he : 0 ≤ realEnergy v := sum_nonneg fun _ _ => sq_nonneg _
        have hmd : (m : ℝ) * (d : ℝ) ≤ (m : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hdm' (Nat.cast_nonneg m)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmd (sq_nonneg δ)) he

/-- Lemma 5(a), part 2: Weyl's lower bound on minimum singular value `σ_min(Ã) ≥ (1/2) m⁻³`. -/
theorem perturbed_sigma_min_ge {m d : ℕ} (hm : 4 ≤ m) (hdm : d ≤ m)
    (A Atilde : Matrix (Fin m) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ_small : δ ≤ ((m : ℝ) ^ 30)⁻¹)
    (hobs : ∀ i j, |Atilde i j - A i j| ≤ δ)
    (hσ : ∀ w : Fin d → ℝ, ((m : ℝ) ^ 3)⁻¹ * Real.sqrt (realEnergy w) ≤
      Real.sqrt (realEnergy (A *ᵥ w))) :
    ∀ w : Fin d → ℝ, (2⁻¹ * ((m : ℝ) ^ 3)⁻¹) * Real.sqrt (realEnergy w) ≤
      Real.sqrt (realEnergy (Atilde *ᵥ w)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hop : ‖Atilde - A‖ ≤ (m : ℝ) * δ := perturbed_matrix_opNorm_le hdm A Atilde hδ hobs
  have hmd_le : (m : ℝ) * δ ≤ 2⁻¹ * ((m : ℝ) ^ 3)⁻¹ := by
    have h1 : (m : ℝ) * δ ≤ (m : ℝ) * ((m : ℝ) ^ 30)⁻¹ :=
      mul_le_mul_of_nonneg_left hδ_small hm_pos.le
    have h2 : (m : ℝ) * ((m : ℝ) ^ 30)⁻¹ ≤ 2⁻¹ * ((m : ℝ) ^ 3)⁻¹ := by
      have h4 : (2 : ℝ) ≤ (m : ℝ) ^ 26 := by
        calc (2 : ℝ) ≤ 4 := by norm_num
          _ ≤ (m : ℝ) := hm4
          _ = (m : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (m : ℝ) ^ 26 := pow_le_pow_right₀ (by linarith) (by omega)
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      field_simp [hm_pos.ne']
      linarith
    exact h1.trans h2
  intro w
  have htri : Real.sqrt (realEnergy (A *ᵥ w)) ≤
      Real.sqrt (realEnergy (Atilde *ᵥ w)) + Real.sqrt (realEnergy ((Atilde - A) *ᵥ w)) := by
    have heq : A *ᵥ w = Atilde *ᵥ w - (Atilde - A) *ᵥ w := by
      rw [sub_mulVec]; abel
    have hnorm := norm_sub_le (WithLp.toLp 2 (Atilde *ᵥ w)) (WithLp.toLp 2 ((Atilde - A) *ᵥ w))
    have hnorm_eq : ∀ u : Fin m → ℝ, ‖WithLp.toLp 2 u‖ = Real.sqrt (realEnergy u) := fun u => by
      rw [← norm_toLp_sq_eq_realEnergy, Real.sqrt_sq (norm_nonneg _)]
    have hsub : WithLp.toLp 2 (A *ᵥ w) =
        WithLp.toLp 2 (Atilde *ᵥ w) - WithLp.toLp 2 ((Atilde - A) *ᵥ w) := by
      rw [heq]; rfl
    rw [← hnorm_eq (A *ᵥ w), ← hnorm_eq (Atilde *ᵥ w), ← hnorm_eq ((Atilde - A) *ᵥ w), hsub]
    exact hnorm
  have herr : Real.sqrt (realEnergy ((Atilde - A) *ᵥ w)) ≤
      (m : ℝ) * δ * Real.sqrt (realEnergy w) := by
    have h1 := realEnergy_mulVec_le (Atilde - A) w
    have h2 : Real.sqrt (realEnergy ((Atilde - A) *ᵥ w)) ≤
        ‖Atilde - A‖ * Real.sqrt (realEnergy w) := by
      calc
        Real.sqrt (realEnergy ((Atilde - A) *ᵥ w))
          ≤ Real.sqrt (‖Atilde - A‖ ^ 2 * realEnergy w) := Real.sqrt_le_sqrt h1
        _ = ‖Atilde - A‖ * Real.sqrt (realEnergy w) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact h2.trans (mul_le_mul_of_nonneg_right hop (Real.sqrt_nonneg _))
  have hσw := hσ w
  have h3 : (m : ℝ) * δ * Real.sqrt (realEnergy w) ≤
      (2⁻¹ * ((m : ℝ) ^ 3)⁻¹) * Real.sqrt (realEnergy w) :=
    mul_le_mul_of_nonneg_right hmd_le (Real.sqrt_nonneg _)
  linarith

/-- Orthogonal projectors `realNullProjector` and `realColProjector` have operator norm `≤ 1`. -/
theorem realNullProjector_opNorm_le_one {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) : ‖realNullProjector A‖ ≤ 1 := by
  refine l2_opNorm_le_of_energy (realNullProjector A) zero_le_one fun v => ?_
  rw [one_pow, one_mul]
  let P := realNullProjector A
  have hPyth : realEnergy v = realEnergy (P *ᵥ v) + realEnergy ((1 - P) *ᵥ v) := by
    have hcross : dotProduct (P *ᵥ v) ((1 - P) *ᵥ v) = 0 := by
      calc
        dotProduct (P *ᵥ v) ((1 - P) *ᵥ v)
          = dotProduct v (Pᵀ *ᵥ ((1 - P) *ᵥ v)) := by
              rw [← vecMul_transpose, ← dotProduct_mulVec]
        _ = dotProduct v ((P * (1 - P)) *ᵥ v) := by
              rw [realNullProjector_transpose, mulVec_mulVec]
        _ = 0 := by
              rw [Matrix.mul_sub, Matrix.mul_one, realNullProjector_sq A hA, sub_self,
                zero_mulVec, dotProduct_zero]
    have hsum : v = P *ᵥ v + (1 - P) *ᵥ v := by
      rw [← add_mulVec, add_sub_cancel, one_mulVec]
    have hdot : ∀ u : Fin m → ℝ, realEnergy u = dotProduct u u := fun u => by
      unfold realEnergy dotProduct; congr 1; ext i; ring
    rw [hdot v, hdot (P *ᵥ v), hdot ((1 - P) *ᵥ v)]
    conv_lhs => rw [hsum]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hcross,
      dotProduct_comm ((1 - P) *ᵥ v) (P *ᵥ v), hcross]
    ring
  have hnonneg : 0 ≤ realEnergy ((1 - P) *ᵥ v) := sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Bound on `‖A†‖_op` from a lower bound on `σ_min(A)`. -/
theorem realPinv_opNorm_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) {σ : ℝ} (hσ : 0 < σ)
    (hmin : ∀ w : Fin d → ℝ, σ * Real.sqrt (realEnergy w) ≤ Real.sqrt (realEnergy (A *ᵥ w))) :
    ‖realPinv A‖ ≤ σ⁻¹ := by
  refine l2_opNorm_le_of_energy (realPinv A) (inv_nonneg.mpr hσ.le) fun v => ?_
  let w := realPinv A *ᵥ v
  have hAw : A *ᵥ w = realColProjector A *ᵥ v := by
    dsimp [w]
    rw [mulVec_mulVec, ← realColProjector_eq_mul_pinv]
  have hcol : realEnergy (realColProjector A *ᵥ v) ≤ realEnergy v := by
    have h1 : realColProjector A = 1 - realNullProjector A := by
      have h := realNullProjector_add_colProjector A
      exact eq_sub_of_add_eq' h
    have hPyth : realEnergy v =
        realEnergy (realNullProjector A *ᵥ v) + realEnergy (realColProjector A *ᵥ v) := by
      have hcross : dotProduct (realNullProjector A *ᵥ v) (realColProjector A *ᵥ v) = 0 := by
        calc
          dotProduct (realNullProjector A *ᵥ v) (realColProjector A *ᵥ v)
            = dotProduct v ((realNullProjector A)ᵀ *ᵥ ((1 - realNullProjector A) *ᵥ v)) := by
                rw [h1, ← vecMul_transpose, ← dotProduct_mulVec]
          _ = dotProduct v ((realNullProjector A * (1 - realNullProjector A)) *ᵥ v) := by
                rw [realNullProjector_transpose, mulVec_mulVec]
          _ = 0 := by
                rw [Matrix.mul_sub, Matrix.mul_one, realNullProjector_sq A hA, sub_self,
                  zero_mulVec, dotProduct_zero]
      have hsum : v = realNullProjector A *ᵥ v + realColProjector A *ᵥ v := by
        rw [← add_mulVec, realNullProjector_add_colProjector, one_mulVec]
      have hdot : ∀ u : Fin m → ℝ, realEnergy u = dotProduct u u := fun u => by
        unfold realEnergy dotProduct; congr 1; ext i; ring
      rw [hdot v, hdot _, hdot _]
      conv_lhs => rw [hsum]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hcross,
        dotProduct_comm (realColProjector A *ᵥ v) _, hcross]
      ring
    linarith [show 0 ≤ realEnergy (realNullProjector A *ᵥ v) from sum_nonneg fun _ _ => sq_nonneg _]
  have hminw := hmin w
  rw [hAw] at hminw
  have hsq := pow_le_pow_left₀ (by positivity) hminw 2
  have hw_nn : 0 ≤ realEnergy w := sum_nonneg fun _ _ => sq_nonneg _
  have hcol_nn : 0 ≤ realEnergy (realColProjector A *ᵥ v) := sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow, Real.sq_sqrt hw_nn, Real.sq_sqrt hcol_nn] at hsq
  have hle : σ ^ 2 * realEnergy w ≤ realEnergy v := hsq.trans hcol
  rw [inv_pow]
  have hpos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  calc
    realEnergy w = (σ ^ 2)⁻¹ * (σ ^ 2 * realEnergy w) := by field_simp [hpos.ne']
    _ ≤ (σ ^ 2)⁻¹ * realEnergy v := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)

/-- Operator norm of transpose equals operator norm for real matrices. -/
theorem l2_opNorm_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  have hle : ∀ {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ), ‖Bᵀ‖ ≤ ‖B‖ := by
    intro p q B
    refine l2_opNorm_le_of_energy Bᵀ (norm_nonneg B) fun v => ?_
    let u := Bᵀ *ᵥ v
    have hdot : realEnergy u = dotProduct (B *ᵥ u) v := by
      have h1 : realEnergy u = dotProduct u u := by
        unfold realEnergy dotProduct; congr 1; ext i; ring
      rw [h1]
      dsimp [u]
      rw [dotProduct_mulVec, vecMul_transpose]
    have hcs : dotProduct (B *ᵥ u) v ≤
        Real.sqrt (realEnergy (B *ᵥ u)) * Real.sqrt (realEnergy v) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin p)) (B *ᵥ u) v
      have h2 : dotProduct (B *ᵥ u) v ≤ |dotProduct (B *ᵥ u) v| := le_abs_self _
      have h3 : |dotProduct (B *ᵥ u) v| ≤
          Real.sqrt (realEnergy (B *ᵥ u)) * Real.sqrt (realEnergy v) := by
        have hBu_nn : 0 ≤ realEnergy (B *ᵥ u) := sum_nonneg fun _ _ => sq_nonneg _
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hBu_nn]
        exact Real.sqrt_le_sqrt h1
      exact h2.trans h3
    have hBu : Real.sqrt (realEnergy (B *ᵥ u)) ≤ ‖B‖ * Real.sqrt (realEnergy u) := by
      calc
        Real.sqrt (realEnergy (B *ᵥ u))
          ≤ Real.sqrt (‖B‖ ^ 2 * realEnergy u) := Real.sqrt_le_sqrt (realEnergy_mulVec_le B u)
        _ = ‖B‖ * Real.sqrt (realEnergy u) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hsq : realEnergy u ≤ ‖B‖ * Real.sqrt (realEnergy u) * Real.sqrt (realEnergy v) :=
      hdot.le.trans (hcs.trans (mul_le_mul_of_nonneg_right hBu (Real.sqrt_nonneg _)))
    by_cases hu : realEnergy u = 0
    · rw [hu]; exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    · have hnonneg_u : 0 ≤ realEnergy u := sum_nonneg fun _ _ => sq_nonneg _
      have hnonneg_v : 0 ≤ realEnergy v := sum_nonneg fun _ _ => sq_nonneg _
      have hupos : 0 < Real.sqrt (realEnergy u) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne hnonneg_u (Ne.symm hu))
      have hdiv : Real.sqrt (realEnergy u) ≤ ‖B‖ * Real.sqrt (realEnergy v) := by
        apply le_of_mul_le_mul_right _ hupos
        rw [Real.mul_self_sqrt hnonneg_u]
        linarith
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
      rw [Real.sq_sqrt hnonneg_u, mul_pow, Real.sq_sqrt hnonneg_v] at hpow
      exact hpow
  exact le_antisymm (hle M) (by simpa using hle Mᵀ)

/-- Lemma 5(b): `‖P̃ - P‖_op ≤ 3 m⁴ δ` and `‖P̃ D̃ - P D‖_op ≤ 4 m⁵ δ ≤ 1 / N`. -/
theorem perturbed_projector_opNorm_le {m d : ℕ} (hm : 4 ≤ m) (hdm : d ≤ m)
    (A Atilde : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) (hAtilde : IsUnit (Atildeᵀ * Atilde).det)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ_small : δ ≤ ((m : ℝ) ^ 30)⁻¹)
    (hobs : ∀ i j, |Atilde i j - A i j| ≤ δ)
    (hσ : ∀ w : Fin d → ℝ, ((m : ℝ) ^ 3)⁻¹ * Real.sqrt (realEnergy w) ≤
      Real.sqrt (realEnergy (A *ᵥ w))) :
    ‖realNullProjector Atilde - realNullProjector A‖ ≤ 3 * (m : ℝ) ^ 4 * δ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let P := realNullProjector A
  let Ptilde := realNullProjector Atilde
  let PU := realColProjector A
  let PUtilde := realColProjector Atilde
  have hid : Ptilde - P = Ptilde * PU - PUtilde * P := by
    have h1 : Ptilde + PUtilde = 1 := realNullProjector_add_colProjector Atilde
    have h2 : P + PU = 1 := realNullProjector_add_colProjector A
    calc
      Ptilde - P = Ptilde * (P + PU) - (Ptilde + PUtilde) * P := by
        rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
      _ = Ptilde * PU - PUtilde * P := by
        rw [Matrix.mul_add, Matrix.add_mul]; abel
  have hAtilde_min := perturbed_sigma_min_ge hm hdm A Atilde hδ hδ_small hobs hσ
  have hPinv : ‖realPinv A‖ ≤ (m : ℝ) ^ 3 := by
    simpa using realPinv_opNorm_le A hA (by positivity : (0 : ℝ) < ((m : ℝ) ^ 3)⁻¹) hσ
  have hPinvTilde : ‖realPinv Atilde‖ ≤ 2 * (m : ℝ) ^ 3 := by
    have h := realPinv_opNorm_le Atilde hAtilde
      (by positivity : (0 : ℝ) < 2⁻¹ * ((m : ℝ) ^ 3)⁻¹) hAtilde_min
    simpa [mul_inv, inv_inv, mul_comm] using h
  have hdiffA : ‖Atilde - A‖ ≤ (m : ℝ) * δ := perturbed_matrix_opNorm_le hdm A Atilde hδ hobs
  have hterm1 : ‖Ptilde * PU‖ ≤ (m : ℝ) ^ 4 * δ := by
    have heq : Ptilde * PU = Ptilde * (A - Atilde) * realPinv A := by
      dsimp [Ptilde, PU]
      rw [realColProjector_eq_mul_pinv, Matrix.mul_sub, realNullProjector_mul Atilde hAtilde,
        sub_zero, Matrix.mul_assoc]
    rw [heq]
    calc
      ‖Ptilde * (A - Atilde) * realPinv A‖
        ≤ ‖Ptilde * (A - Atilde)‖ * ‖realPinv A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Ptilde‖ * ‖A - Atilde‖) * ‖realPinv A‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ((m : ℝ) * δ)) * (m : ℝ) ^ 3 := by
          have h1 : ‖A - Atilde‖ ≤ (m : ℝ) * δ := by rwa [norm_sub_rev]
          exact mul_le_mul (mul_le_mul (realNullProjector_opNorm_le_one Atilde hAtilde) h1
            (norm_nonneg _) zero_le_one) hPinv (norm_nonneg _) (by positivity)
      _ = (m : ℝ) ^ 4 * δ := by ring
  have hterm2 : ‖PUtilde * P‖ ≤ 2 * (m : ℝ) ^ 4 * δ := by
    have htr : ‖PUtilde * P‖ = ‖P * PUtilde‖ := by
      rw [← l2_opNorm_transpose (PUtilde * P), transpose_mul,
        realNullProjector_transpose, realColProjector_transpose]
    rw [htr]
    have heq : P * PUtilde = P * (Atilde - A) * realPinv Atilde := by
      dsimp [P, PUtilde]
      rw [realColProjector_eq_mul_pinv, Matrix.mul_sub, realNullProjector_mul A hA,
        sub_zero, Matrix.mul_assoc]
    rw [heq]
    calc
      ‖P * (Atilde - A) * realPinv Atilde‖
        ≤ ‖P * (Atilde - A)‖ * ‖realPinv Atilde‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P‖ * ‖Atilde - A‖) * ‖realPinv Atilde‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ((m : ℝ) * δ)) * (2 * (m : ℝ) ^ 3) :=
          mul_le_mul (mul_le_mul (realNullProjector_opNorm_le_one A hA) hdiffA
            (norm_nonneg _) zero_le_one) hPinvTilde (norm_nonneg _) (by positivity)
      _ = 2 * (m : ℝ) ^ 4 * δ := by ring
  change ‖Ptilde - P‖ ≤ _
  rw [hid]
  calc
    ‖Ptilde * PU - PUtilde * P‖
      ≤ ‖Ptilde * PU‖ + ‖PUtilde * P‖ := norm_sub_le _ _
    _ ≤ (m : ℝ) ^ 4 * δ + 2 * (m : ℝ) ^ 4 * δ := add_le_add hterm1 hterm2
    _ = 3 * (m : ℝ) ^ 4 * δ := by ring

/-- Lemma 5(b), second inequality: `‖P̃ D̃ - P D‖_op ≤ 4 m⁵ δ ≤ 1 / N`. -/
theorem perturbed_PD_opNorm_le {m d : ℕ} (hm : 4 ≤ m) (hdm : d ≤ m)
    (A Atilde : Matrix (Fin m) (Fin d) ℝ) (D Dtilde : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsUnit (Aᵀ * A).det) (hAtilde : IsUnit (Atildeᵀ * Atilde).det)
    {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 < N) (hδN : δ ≤ (N * (m : ℝ) ^ 30)⁻¹)
    (hobsA : ∀ i j, |Atilde i j - A i j| ≤ δ)
    (hσ : ∀ w : Fin d → ℝ, ((m : ℝ) ^ 3)⁻¹ * Real.sqrt (realEnergy w) ≤
      Real.sqrt (realEnergy (A *ᵥ w)))
    (hD : ‖D‖ ≤ (m : ℝ)) (hDdiff : ‖Dtilde - D‖ ≤ 2 * (m : ℝ) ^ 2 * δ)
    (hN1 : 1 ≤ N) :
    ‖realNullProjector Atilde * Dtilde - realNullProjector A * D‖ ≤ 4 * (m : ℝ) ^ 5 * δ ∧
    4 * (m : ℝ) ^ 5 * δ ≤ N⁻¹ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hδ_small : δ ≤ ((m : ℝ) ^ 30)⁻¹ := by
    refine hδN.trans ?_
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hm_pos 30]
  have hPdiff := perturbed_projector_opNorm_le hm hdm A Atilde hA hAtilde hδ hδ_small hobsA hσ
  have h1 : ‖realNullProjector Atilde * Dtilde - realNullProjector A * D‖ ≤ 4 * (m : ℝ) ^ 5 * δ := by
    have hsplit : realNullProjector Atilde * Dtilde - realNullProjector A * D =
        realNullProjector Atilde * (Dtilde - D) + (realNullProjector Atilde - realNullProjector A) * D := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    calc
      ‖realNullProjector Atilde * (Dtilde - D) +
          (realNullProjector Atilde - realNullProjector A) * D‖
        ≤ ‖realNullProjector Atilde * (Dtilde - D)‖ +
            ‖(realNullProjector Atilde - realNullProjector A) * D‖ := norm_add_le _ _
      _ ≤ ‖realNullProjector Atilde‖ * ‖Dtilde - D‖ +
            ‖realNullProjector Atilde - realNullProjector A‖ * ‖D‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 * (2 * (m : ℝ) ^ 2 * δ) + (3 * (m : ℝ) ^ 4 * δ) * (m : ℝ) :=
          add_le_add
            (mul_le_mul (realNullProjector_opNorm_le_one Atilde hAtilde) hDdiff
              (norm_nonneg _) zero_le_one)
            (mul_le_mul hPdiff hD (norm_nonneg _) (by positivity))
      _ ≤ 4 * (m : ℝ) ^ 5 * δ := by
          have hm3 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by
            calc (2 : ℝ) ≤ 4 ^ 3 := by norm_num
              _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hm4 3
          have hle : 2 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 5 := by
            calc 2 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hm3 (by positivity)
              _ = (m : ℝ) ^ 5 := by ring
          nlinarith
  refine ⟨h1, ?_⟩
  calc
    4 * (m : ℝ) ^ 5 * δ ≤ 4 * (m : ℝ) ^ 5 * (N * (m : ℝ) ^ 30)⁻¹ :=
      mul_le_mul_of_nonneg_left hδN (by positivity)
    _ ≤ N⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_comm (4 * (m : ℝ) ^ 5) N⁻¹, mul_assoc]
      refine mul_le_of_le_one_right (inv_nonneg.mpr hN.le) ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      have hm25 : (4 : ℝ) ≤ (m : ℝ) ^ 25 := by
        calc (4 : ℝ) ≤ (m : ℝ) := hm4
          _ = (m : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (m : ℝ) ^ 25 := pow_le_pow_right₀ (by linarith) (by omega)
      calc 4 * (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 25 * (m : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right hm25 (by positivity)
        _ = (m : ℝ) ^ 30 := by ring

/-- Lemma 5(c): least-squares reconstruction error `‖x̂ - σ x‖₂ ≤ 10 m⁶ δ`. -/
theorem perturbed_least_squares_error {m d : ℕ} (hm : 4 ≤ m) (hdm : d ≤ m)
    (A Atilde : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) (z ztilde : Fin m → ℝ)
    (hAtilde : IsUnit (Atildeᵀ * Atilde).det)
    {δ σd : ℝ} (hδ : 0 ≤ δ) (hδ_small : δ ≤ ((m : ℝ) ^ 30)⁻¹)
    (hobsA : ∀ i j, |Atilde i j - A i j| ≤ δ)
    (hσ : ∀ w : Fin d → ℝ, ((m : ℝ) ^ 3)⁻¹ * Real.sqrt (realEnergy w) ≤
      Real.sqrt (realEnergy (A *ᵥ w)))
    (hx : Real.sqrt (realEnergy x) ≤ 2 * Real.sqrt d)
    (hz_eq : A *ᵥ x = Real.sqrt d • z)
    (hz_norm : Real.sqrt (realEnergy z) ≤ (m : ℝ) ^ (3 / 2 : ℝ))
    (hz_diff : Real.sqrt (realEnergy (ztilde - z)) ≤ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * δ)
    (hσd : |σd - Real.sqrt d| ≤ δ) :
    Real.sqrt (realEnergy (σd • (realPinv Atilde *ᵥ ztilde) - x)) ≤ 10 * (m : ℝ) ^ 6 * δ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hdm' : (d : ℝ) ≤ m := by exact_mod_cast hdm
  have hAtilde_min := perturbed_sigma_min_ge hm hdm A Atilde hδ hδ_small hobsA hσ
  have hPinvTilde : ‖realPinv Atilde‖ ≤ 2 * (m : ℝ) ^ 3 := by
    have h := realPinv_opNorm_le Atilde hAtilde
      (by positivity : (0 : ℝ) < 2⁻¹ * ((m : ℝ) ^ 3)⁻¹) hAtilde_min
    simpa [mul_inv, inv_inv, mul_comm] using h
  have hdiffA : ‖Atilde - A‖ ≤ (m : ℝ) * δ := perturbed_matrix_opNorm_le hdm A Atilde hδ hobsA
  let r : Fin m → ℝ := (σd - Real.sqrt d) • ztilde + Real.sqrt d • (ztilde - z) - (Atilde - A) *ᵥ x
  have hident : σd • (realPinv Atilde *ᵥ ztilde) - x = realPinv Atilde *ᵥ r := by
    have hx_eq : x = realPinv Atilde *ᵥ (Atilde *ᵥ x) := by
      rw [mulVec_mulVec, realPinv_mul Atilde hAtilde, one_mulVec]
    have hAx : Atilde *ᵥ x = Real.sqrt d • z + (Atilde - A) *ᵥ x := by
      rw [sub_mulVec, hz_eq]; abel
    conv_lhs => rw [hx_eq]
    rw [← mulVec_smul, ← mulVec_sub]
    congr 1
    dsimp [r]
    rw [hAx, sub_smul, smul_sub]
    abel
  have hnorm_eq : ∀ {n : ℕ} (u : Fin n → ℝ), ‖WithLp.toLp 2 u‖ = Real.sqrt (realEnergy u) :=
    fun u => by rw [← norm_toLp_sq_eq_realEnergy, Real.sqrt_sq (norm_nonneg _)]
  have hztilde_norm : Real.sqrt (realEnergy ztilde) ≤ 2 * (m : ℝ) ^ (3 / 2 : ℝ) := by
    have htri : Real.sqrt (realEnergy ztilde) ≤
        Real.sqrt (realEnergy z) + Real.sqrt (realEnergy (ztilde - z)) := by
      rw [← hnorm_eq ztilde, ← hnorm_eq z, ← hnorm_eq (ztilde - z)]
      have heq : WithLp.toLp 2 ztilde = WithLp.toLp 2 z + WithLp.toLp 2 (ztilde - z) := by
        ext i; simp
      rw [heq]
      exact norm_add_le (WithLp.toLp 2 z) (WithLp.toLp 2 (ztilde - z))
    have hsmall : 2 * (m : ℝ) ^ (5 / 2 : ℝ) * δ ≤ (m : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 : 2 * (m : ℝ) ^ (5 / 2 : ℝ) * δ ≤ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * ((m : ℝ) ^ 30)⁻¹ :=
        mul_le_mul_of_nonneg_left hδ_small (by positivity)
      have h2 : (m : ℝ) ^ (5 / 2 : ℝ) = (m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) := by
        rw [← Real.rpow_add_one hm_pos.ne']; norm_num
      have h3 : 2 * (m : ℝ) * ((m : ℝ) ^ 30)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        have : (2 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        calc 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 := this
          _ ≤ (m : ℝ) ^ 30 := pow_le_pow_right₀ (by linarith) (by omega)
      calc
        2 * (m : ℝ) ^ (5 / 2 : ℝ) * δ
          ≤ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * ((m : ℝ) ^ 30)⁻¹ := h1
        _ = (m : ℝ) ^ (3 / 2 : ℝ) * (2 * (m : ℝ) * ((m : ℝ) ^ 30)⁻¹) := by rw [h2]; ring
        _ ≤ (m : ℝ) ^ (3 / 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (m : ℝ) ^ (3 / 2 : ℝ) := mul_one _
    linarith
  have hr_norm : Real.sqrt (realEnergy r) ≤ 5 * (m : ℝ) ^ 3 * δ := by
    have htri : Real.sqrt (realEnergy r) ≤
        |σd - Real.sqrt d| * Real.sqrt (realEnergy ztilde) +
        Real.sqrt d * Real.sqrt (realEnergy (ztilde - z)) +
        ‖Atilde - A‖ * Real.sqrt (realEnergy x) := by
      have ht1 : Real.sqrt (realEnergy r) ≤
          Real.sqrt (realEnergy ((σd - Real.sqrt d) • ztilde + Real.sqrt d • (ztilde - z))) +
          Real.sqrt (realEnergy ((Atilde - A) *ᵥ x)) := by
        rw [← hnorm_eq r, ← hnorm_eq _, ← hnorm_eq _]
        change ‖WithLp.toLp 2 ((σd - Real.sqrt d) • ztilde + Real.sqrt d • (ztilde - z)) -
          WithLp.toLp 2 ((Atilde - A) *ᵥ x)‖ ≤ _
        exact norm_sub_le _ _
      have ht2 : Real.sqrt (realEnergy ((σd - Real.sqrt d) • ztilde + Real.sqrt d • (ztilde - z))) ≤
          Real.sqrt (realEnergy ((σd - Real.sqrt d) • ztilde)) +
          Real.sqrt (realEnergy (Real.sqrt d • (ztilde - z))) := by
        rw [← hnorm_eq _, ← hnorm_eq _, ← hnorm_eq _]
        change ‖WithLp.toLp 2 ((σd - Real.sqrt d) • ztilde) +
          WithLp.toLp 2 (Real.sqrt d • (ztilde - z))‖ ≤ _
        exact norm_add_le _ _
      have hs1 : Real.sqrt (realEnergy ((σd - Real.sqrt d) • ztilde)) =
          |σd - Real.sqrt d| * Real.sqrt (realEnergy ztilde) := by
        rw [← hnorm_eq _, ← hnorm_eq _]
        change ‖(σd - Real.sqrt d) • WithLp.toLp 2 ztilde‖ = _
        rw [norm_smul, Real.norm_eq_abs]
      have hs2 : Real.sqrt (realEnergy (Real.sqrt d • (ztilde - z))) =
          Real.sqrt d * Real.sqrt (realEnergy (ztilde - z)) := by
        rw [← hnorm_eq _, ← hnorm_eq _]
        change ‖Real.sqrt d • WithLp.toLp 2 (ztilde - z)‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hs3 : Real.sqrt (realEnergy ((Atilde - A) *ᵥ x)) ≤
          ‖Atilde - A‖ * Real.sqrt (realEnergy x) := by
        calc
          Real.sqrt (realEnergy ((Atilde - A) *ᵥ x))
            ≤ Real.sqrt (‖Atilde - A‖ ^ 2 * realEnergy x) :=
              Real.sqrt_le_sqrt (realEnergy_mulVec_le (Atilde - A) x)
          _ = ‖Atilde - A‖ * Real.sqrt (realEnergy x) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      linarith
    have hsqrt_dm : Real.sqrt d ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (Nat.cast_nonneg d) hdm' (by norm_num)
    have ht1 : |σd - Real.sqrt d| * Real.sqrt (realEnergy ztilde) ≤ (m : ℝ) ^ 3 * δ := by
      have h1 : |σd - Real.sqrt d| * Real.sqrt (realEnergy ztilde) ≤
          δ * (2 * (m : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul hσd hztilde_norm (Real.sqrt_nonneg _) hδ
      have h2 : 2 * (m : ℝ) ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ 3 := by
        have hm32 : (2 : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) := by
          calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ (4 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ ≤ (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hm4 (by norm_num)
        calc 2 * (m : ℝ) ^ (3 / 2 : ℝ)
            ≤ (m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hm32 (by positivity)
          _ = (m : ℝ) ^ 3 := by
              rw [← Real.rpow_add hm_pos]; norm_num
      nlinarith
    have ht2 : Real.sqrt d * Real.sqrt (realEnergy (ztilde - z)) ≤ 2 * (m : ℝ) ^ 3 * δ := by
      have h1 : Real.sqrt d * Real.sqrt (realEnergy (ztilde - z)) ≤
          (m : ℝ) ^ (1 / 2 : ℝ) * (2 * (m : ℝ) ^ (5 / 2 : ℝ) * δ) :=
        mul_le_mul hsqrt_dm hz_diff (Real.sqrt_nonneg _) (by positivity)
      have h2 : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (5 / 2 : ℝ) = (m : ℝ) ^ 3 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      nlinarith
    have ht3 : ‖Atilde - A‖ * Real.sqrt (realEnergy x) ≤ 2 * (m : ℝ) ^ 3 * δ := by
      have h1 : ‖Atilde - A‖ * Real.sqrt (realEnergy x) ≤
          ((m : ℝ) * δ) * (2 * (m : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hdiffA (hx.trans (mul_le_mul_of_nonneg_left hsqrt_dm (by norm_num)))
          (Real.sqrt_nonneg _) (by positivity)
      have h2 : (m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ 3 := by
        have h12 : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        calc (m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left h12 hm_pos.le
          _ = (m : ℝ) ^ 3 := by rw [Real.rpow_two]; ring
      nlinarith
    linarith
  rw [hident]
  calc
    Real.sqrt (realEnergy (realPinv Atilde *ᵥ r))
      ≤ Real.sqrt (‖realPinv Atilde‖ ^ 2 * realEnergy r) :=
        Real.sqrt_le_sqrt (realEnergy_mulVec_le (realPinv Atilde) r)
    _ = ‖realPinv Atilde‖ * Real.sqrt (realEnergy r) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ (2 * (m : ℝ) ^ 3) * (5 * (m : ℝ) ^ 3 * δ) :=
        mul_le_mul hPinvTilde hr_norm (Real.sqrt_nonneg _) (by positivity)
    _ = 10 * (m : ℝ) ^ 6 * δ := by ring

/-- Lemma 5(d) algebraic core: clearing the denominator `Q_0` scales all lattice vectors
    uniformly, preserving all `F`-approximate shortest vectors. -/
theorem cleared_basis_preserves_approx_svp {m : ℕ} {Q₀ F : ℝ} (hQ : 0 < Q₀)
    (M : Matrix (Fin (2 * m)) (Fin m) ℝ) (u : Fin m → ℤ)
    (happrox : ∀ v : Fin m → ℤ, v ≠ 0 →
      Real.sqrt (realEnergy ((Q₀ • M) *ᵥ fun i => (u i : ℝ))) ≤
        F * Real.sqrt (realEnergy ((Q₀ • M) *ᵥ fun i => (v i : ℝ)))) :
    ∀ v : Fin m → ℤ, v ≠ 0 →
      Real.sqrt (realEnergy (M *ᵥ fun i => (u i : ℝ))) ≤
        F * Real.sqrt (realEnergy (M *ᵥ fun i => (v i : ℝ))) := by
  intro v hv
  have h := happrox v hv
  have hscale : ∀ w : Fin m → ℝ,
      Real.sqrt (realEnergy ((Q₀ • M) *ᵥ w)) = Q₀ * Real.sqrt (realEnergy (M *ᵥ w)) := fun w => by
    rw [smul_mulVec]
    have h1 : realEnergy (Q₀ • (M *ᵥ w)) = Q₀ ^ 2 * realEnergy (M *ᵥ w) := by
      unfold realEnergy
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le]
  rw [hscale, hscale] at h
  have h' : Q₀ * Real.sqrt (realEnergy (M *ᵥ fun i => (u i : ℝ))) ≤
      Q₀ * (F * Real.sqrt (realEnergy (M *ᵥ fun i => (v i : ℝ)))) := by linarith
  exact le_of_mul_le_mul_left h' hQ

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
