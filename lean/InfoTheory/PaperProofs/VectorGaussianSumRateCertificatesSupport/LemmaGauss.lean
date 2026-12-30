import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.MatrixHelpers
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.CitedInputs
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Lemma 1 (`lem:gauss`): Existence of Gaussian minimizer, `R_sum ≤ R_BT`, and KKT necessity

Matches Lemma 1 of `paper/vector-gaussian-sum-rate-certificates/main.tex`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

section CoercivityAndSlater

variable {d₁ d₂ : ℕ}

lemma continuous_sum_finset' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    have hfun : (fun a => ∑ i ∈ insert x s, f i a) = fun a => f x a + ∑ i ∈ s, f i a := by
      ext a; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Minimum eigenvalue lower bound for a PD matrix: `∃ c > 0, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)`. -/
lemma posDef_exists_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hne : (Finset.univ : Finset n).Nonempty
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hA.isHermitian.eigenvalues hne
    set c := hA.isHermitian.eigenvalues i₀
    have hc : 0 < c := hA.eigenvalues_pos i₀
    refine ⟨c, hc, fun x => ?_⟩
    set U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
    set y := Uᵀ *ᵥ x
    have hUU : U * Uᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    have hy_sq : y ⬝ᵥ y = x ⬝ᵥ x := by
      calc y ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := rfl
        _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose, dotProduct_comm]
        _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
    set lam := hA.isHermitian.eigenvalues
    have hA_spec : A = U * Matrix.diagonal lam * Uᵀ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA.isHermitian.spectral_theorem
    have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ i, lam i * (y i * y i) := by
      rw [hA_spec]
      calc x ⬝ᵥ ((U * Matrix.diagonal lam * Uᵀ) *ᵥ x)
          = x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) := by
            simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = ∑ i, lam i * (y i * y i) := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun i _ => by ring
    rw [hquad, ← hy_sq, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (mul_self_nonneg (y i))
  · refine ⟨1, one_pos, fun x => ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : x ⬝ᵥ x = 0 := by simp [dotProduct, hne]
    have h1 : x ⬝ᵥ (A *ᵥ x) = 0 := by simp [dotProduct, hne]
    rw [h0, h1, mul_zero]

/-- Product inequality: for `a_i ≥ 0`, `1 + ∑ a_i ≤ ∏ (1 + a_i)`. -/
lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hsum : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Determinant lower bound: for `M ≽ 0`, `1 + M.trace ≤ (1 + M).det`. -/
lemma one_add_trace_le_det_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    1 + M.trace ≤ (1 + M).det := by
  set U : Matrix n n ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  set lam := hM.isHermitian.eigenvalues
  have hUU : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hM_spec : M = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian.spectral_theorem
  have h1M : 1 + M = U * Matrix.diagonal (fun i => 1 + lam i) * Uᵀ := by
    have hdiag : (1 : Matrix n n ℝ) + Matrix.diagonal lam = Matrix.diagonal (fun i => 1 + lam i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc 1 + M = U * 1 * Uᵀ + U * Matrix.diagonal lam * Uᵀ := by rw [Matrix.mul_one, hUU, hM_spec]
      _ = U * (1 + Matrix.diagonal lam) * Uᵀ := by simp [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => 1 + lam i) * Uᵀ := by rw [hdiag]
  have hdetU : U.det * Uᵀ.det = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hdet : (1 + M).det = ∏ i, (1 + lam i) := by
    rw [h1M, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ i, (1 + lam i)) * Uᵀ.det = (U.det * Uᵀ.det) * ∏ i, (1 + lam i) := by ring
      _ = ∏ i, (1 + lam i) := by rw [hdetU, one_mul]
  have htr : M.trace = ∑ i, lam i := hM.isHermitian.trace_eq_sum_eigenvalues
  rw [hdet, htr]
  exact one_add_sum_le_prod_one_add Finset.univ lam (fun i _ => hM.eigenvalues_nonneg i)

/-- Coercivity and nonnegativity of `gaussianObj S B`:
`0 ≤ Real.log (1 + c * B.trace) ≤ gaussianObj S B` for `c = λ_min(S) > 0`. -/
lemma gaussianObj_coercive {S B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hS : S.PosDef) (hB : B.PosSemidef) :
    ∃ c : ℝ, 0 < c ∧ Real.log (1 + c * B.trace) ≤ gaussianObj S B := by
  obtain ⟨c, hc, hlb⟩ := posDef_exists_lower_bound hS
  refine ⟨c, hc, ?_⟩
  set T := posSemidefSqrt hS.posSemidef
  have hTpd : T.PosDef := posDefSqrt_posDef hS
  have hTt : Tᵀ = T := posDef_isSymm hTpd
  have hTsq : T * T = S := posSemidefSqrt_sq hS.posSemidef
  set M := T * B * T
  have hMpsd : M.PosSemidef := by simpa [M, hTt] using posSemidef_congr hB T
  have h1M_det : (1 + M).det = S.det * (S⁻¹ + B).det := by
    have hfac : T * (S⁻¹ + B) * T = 1 + M := by
      have hTST : T * S⁻¹ * T = 1 := by
        calc T * S⁻¹ * T = T⁻¹ * (T * T) * S⁻¹ * T := by
              rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hTpd, Matrix.one_mul]
          _ = T⁻¹ * (S * S⁻¹) * T := by rw [hTsq, Matrix.mul_assoc T⁻¹ S S⁻¹]
          _ = T⁻¹ * T := by rw [posDef_mul_inv_cancel hS, Matrix.mul_one]
          _ = 1 := posDef_inv_mul_cancel hTpd
      simp only [Matrix.mul_add, Matrix.add_mul, hTST, M]
    rw [← hfac, Matrix.det_mul, Matrix.det_mul]
    calc T.det * (S⁻¹ + B).det * T.det = (T.det * T.det) * (S⁻¹ + B).det := by ring
      _ = (T * T).det * (S⁻¹ + B).det := by rw [Matrix.det_mul]
      _ = S.det * (S⁻¹ + B).det := by rw [hTsq]
  have htr_ge : c * B.trace ≤ M.trace := by
    have hMtr : M.trace = (S * B).trace := by
      calc M.trace = (T * (B * T)).trace := by simp only [M, Matrix.mul_assoc]
        _ = (B * T * T).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (B * S).trace := by rw [Matrix.mul_assoc, hTsq]
        _ = (S * B).trace := Matrix.trace_mul_comm B S
    have hSc : (S - c • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hS.isHermitian.sub (posDef_smul_one hc).isHermitian, fun x => ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith [hlb x]
    have hnn := trace_mul_nonneg hSc hB
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul] at hnn
    linarith
  have h1c_pos : 0 < 1 + c * B.trace := by
    have := hB.trace_nonneg; positivity
  have hP : (S⁻¹ + B).PosDef := posDef_add_posSemidef (posDef_inv hS) hB
  unfold gaussianObj
  rw [← Real.log_mul hS.det_pos.ne' hP.det_pos.ne', ← h1M_det]
  exact Real.log_le_log h1c_pos (le_trans (by linarith) (one_add_trace_le_det_one_add hMpsd))

lemma gaussianObj_nonneg {S B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hS : S.PosDef) (hB : B.PosSemidef) : 0 ≤ gaussianObj S B := by
  obtain ⟨c, hc, hle⟩ := gaussianObj_coercive hS hB
  have h1 : 1 ≤ 1 + c * B.trace := by have := hB.trace_nonneg; nlinarith
  exact le_trans (by simpa using Real.log_le_log one_pos h1) hle

/-- Slater point: there exists `β > 0` such that `B₀ = β • 1` is strictly feasible
(`B₀ ≻ 0` and `(D_k - ((S⁻¹ + B₀)⁻¹)_{kk}) ≻ 0`). -/
lemma exists_slater_point
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef) :
    ∃ β : ℝ, 0 < β ∧
      IsGaussianFeasible S D₁ D₂ (β • 1) ∧
      (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).PosDef ∧
      (D₁ - (S⁻¹ + β • 1)⁻¹.toBlocks₁₁).PosDef ∧
      (D₂ - (S⁻¹ + β • 1)⁻¹.toBlocks₂₂).PosDef := by
  obtain ⟨c₁, hc₁, hlb₁⟩ := posDef_exists_lower_bound hD₁
  obtain ⟨c₂, hc₂, hlb₂⟩ := posDef_exists_lower_bound hD₂
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  set β := 2 / c
  have hβ : 0 < β := div_pos two_pos hc
  have hβinv_lt_c : β⁻¹ < c := by
    have : β⁻¹ = c / 2 := by simp [β]
    linarith
  have hBpd : (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).PosDef := posDef_smul_one hβ
  have hP : (S⁻¹ + β • 1).PosDef := posDef_add_posDef (posDef_inv hS) hBpd
  -- (S⁻¹ + β • 1)⁻¹ ≺ (β • 1)⁻¹ = β⁻¹ • 1
  have hE_lt : (β⁻¹ • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) - (S⁻¹ + β • 1)⁻¹).PosDef := by
    have hinv_eq : (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ))⁻¹ = β⁻¹ • 1 := by
      have hmul : (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)) * (β⁻¹ • 1) = 1 := by
        simp [smul_smul, inv_mul_cancel₀ hβ.ne']
      calc (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ))⁻¹
          = (β • 1)⁻¹ * ((β • 1) * (β⁻¹ • 1)) := by rw [hmul, Matrix.mul_one]
        _ = ((β • 1)⁻¹ * (β • 1)) * (β⁻¹ • 1) := by rw [Matrix.mul_assoc]
        _ = β⁻¹ • 1 := by rw [posDef_inv_mul_cancel hBpd, Matrix.one_mul]
    rw [← hinv_eq]
    have hdiff : (S⁻¹ + β • 1) - β • 1 = S⁻¹ := by abel
    exact posDef_inv_lt_inv_of_lt hBpd hP (by rw [hdiff]; exact posDef_inv hS)
  have hD1_gt : (D₁ - (S⁻¹ + β • 1)⁻¹.toBlocks₁₁).PosDef := by
    have h1 : (D₁ - β⁻¹ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hD₁.isHermitian.sub (posDef_smul_one (inv_pos.mpr hβ)).isHermitian, fun x hx => ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hxx : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        calc 0 < x i * x i := mul_self_pos.mpr hi
          _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
          _ = x ⬝ᵥ x := rfl
      have hle1 : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (D₁ *ᵥ x) :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hxx.le) (hlb₁ x)
      nlinarith
    have h2 : (β⁻¹ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) - (S⁻¹ + β • 1)⁻¹.toBlocks₁₁).PosDef := by
      have := posDef_toBlocks₁₁ hE_lt
      convert this using 1
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    have hsum := posDef_add_posDef h1 h2
    convert hsum using 1; abel
  have hD2_gt : (D₂ - (S⁻¹ + β • 1)⁻¹.toBlocks₂₂).PosDef := by
    have h1 : (D₂ - β⁻¹ • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hD₂.isHermitian.sub (posDef_smul_one (inv_pos.mpr hβ)).isHermitian, fun x hx => ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hxx : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        calc 0 < x i * x i := mul_self_pos.mpr hi
          _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
          _ = x ⬝ᵥ x := rfl
      have hle2 : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (D₂ *ᵥ x) :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hxx.le) (hlb₂ x)
      nlinarith
    have h2 : (β⁻¹ • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - (S⁻¹ + β • 1)⁻¹.toBlocks₂₂).PosDef := by
      have := posDef_toBlocks₂₂ hE_lt
      convert this using 1
      ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    have hsum := posDef_add_posDef h1 h2
    convert hsum using 1; abel
  refine ⟨β, hβ, ⟨isBlockDiag_one.smul β, hBpd.posSemidef, hD1_gt.posSemidef, hD2_gt.posSemidef⟩,
    hBpd, hD1_gt, hD2_gt⟩

/-- Continuity of a matrix entry projection. -/
private lemma continuous_matrix_entry {m n : Type*} (i : m) (j : n) :
    Continuous (fun A : Matrix m n ℝ => A i j) :=
  (continuous_apply j).comp (continuous_apply i)

/-- Symmetric part of a square matrix. -/
private noncomputable def symPart {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

private lemma symPart_of_symm {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hAt : Aᵀ = A) : symPart A = A := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  have h := congrFun (congrFun hAt i) j
  simp only [Matrix.transpose_apply] at h
  linarith

private lemma symPart_add {n : Type*} [Fintype n] [DecidableEq n] (A C : Matrix n n ℝ) :
    symPart (A + C) = symPart A + symPart C := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private lemma symPart_smul {n : Type*} [Fintype n] [DecidableEq n] (t : ℝ) (A : Matrix n n ℝ) :
    symPart (t • A) = t • symPart A := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private lemma trace_mul_single {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i j : n) :
    (A * Matrix.single i j (1 : ℝ)).trace = A j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro r _ hrj
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hrj.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Continuity of matrix inverse on PD matrices. -/
lemma continuousOn_inv_posDef {n : Type*} [Fintype n] [DecidableEq n] :
    ContinuousOn (fun A : Matrix n n ℝ => A⁻¹) {A | A.PosDef} := by
  intro A hA
  have hdet : A.det ≠ 0 := hA.det_pos.ne'
  have hcont : ContinuousAt (fun X : Matrix n n ℝ => Ring.inverse X.det • X.adjugate) A := by
    refine ContinuousAt.smul (f := fun X : Matrix n n ℝ => Ring.inverse X.det)
      (g := fun X : Matrix n n ℝ => X.adjugate) ?_ ?_
    · have h1 : ContinuousAt (fun X : Matrix n n ℝ => X.det⁻¹) A :=
        (continuous_id.matrix_det.continuousAt).inv₀ hdet
      simpa only [Ring.inverse_eq_inv'] using h1
    · exact continuous_id.matrix_adjugate.continuousAt
  have heq : (fun X : Matrix n n ℝ => X⁻¹) = (fun X : Matrix n n ℝ => Ring.inverse X.det • X.adjugate) := by
    ext X i j; simp [Matrix.inv_def]
  rw [heq]
  exact hcont.continuousWithinAt

/-- Closedness of `{A | A.PosSemidef}` in `Matrix n n ℝ`. -/
lemma isClosed_posSemidef {n : Type*} [Fintype n] [DecidableEq n] :
    IsClosed {A : Matrix n n ℝ | A.PosSemidef} := by
  have heq : {A : Matrix n n ℝ | A.PosSemidef} =
      (⋂ i : n, ⋂ j : n, {A : Matrix n n ℝ | A j i = A i j}) ∩
      ⋂ x : n → ℝ, {A : Matrix n n ℝ | 0 ≤ x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    rw [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec, Set.mem_inter_iff]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j => congrFun (congrFun h1 i) j, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Matrix.ext fun i j => h1 i j, h2⟩
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_matrix_entry j i) (continuous_matrix_entry i j))
    (isClosed_iInter fun x => ?_)
  refine isClosed_le continuous_const ?_
  have hcont : Continuous (fun A : Matrix n n ℝ => ∑ i : n, x i * ∑ j : n, A i j * x j) :=
    continuous_sum_finset' _ fun i _ =>
      (continuous_const (y := x i)).mul (continuous_sum_finset' _ fun j _ =>
        (continuous_matrix_entry i j).mul (continuous_const (y := x j)))
  simpa only [dotProduct, Matrix.mulVec] using hcont

/-- Openness of `{A | ((A + Aᵀ)/2).PosDef}` in `Matrix n n ℝ`. -/
lemma isOpen_symPart_posDef {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen {A : Matrix n n ℝ | ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef} := by
  by_cases hne : Nonempty n
  · rw [isOpen_iff_mem_nhds]
    intro A hA
    obtain ⟨c, hc, hlb⟩ := posDef_exists_lower_bound hA
    set N : ℝ := (Fintype.card n : ℝ)
    have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    set U : Set (Matrix n n ℝ) :=
      ⋂ i : n, ⋂ j : n, {B : Matrix n n ℝ | |B i j - A i j| < c / (2 * N)}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt (((continuous_matrix_entry i j).sub continuous_const).abs) continuous_const
    have hA_U : A ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
      intro _ _; positivity
    refine Filter.mem_of_superset (hU_open.mem_nhds hA_U) (fun B hB => ?_)
    rw [Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.transpose_add, Matrix.transpose_transpose, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]; ring
    · have hxx : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        calc 0 < x i * x i := mul_self_pos.mpr hi
          _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
          _ = x ⬝ᵥ x := rfl
      have hentry : ∀ i j, |((1 / 2 : ℝ) • ((B + Bᵀ) - (A + Aᵀ))) i j| < c / (2 * N) := by
        intro i j
        have h1 : |B i j - A i j| < c / (2 * N) :=
          Set.mem_iInter.mp (Set.mem_iInter.mp hB i) j
        have h2 : |B j i - A j i| < c / (2 * N) :=
          Set.mem_iInter.mp (Set.mem_iInter.mp hB j) i
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
          smul_eq_mul]
        have : (1 / 2 : ℝ) * (B i j + B j i - (A i j + A j i)) =
            (1 / 2 : ℝ) * (B i j - A i j) + (1 / 2 : ℝ) * (B j i - A j i) := by ring
        rw [this]
        have hab := abs_add_le ((1 / 2 : ℝ) * (B i j - A i j)) ((1 / 2 : ℝ) * (B j i - A j i))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hab
        linarith
      have hdiff_le : |x ⬝ᵥ (((1 / 2 : ℝ) • (B + Bᵀ) - (1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x)| ≤
          (c / 2) * (x ⬝ᵥ x) := by
        set E := (1 / 2 : ℝ) • ((B + Bᵀ) - (A + Aᵀ))
        have hE_eq : (1 / 2 : ℝ) • (B + Bᵀ) - (1 / 2 : ℝ) • (A + Aᵀ) = E := by
          simp only [E, smul_sub]
        rw [hE_eq]
        have hsum : x ⬝ᵥ (E *ᵥ x) = ∑ i, ∑ j, E i j * (x i * x j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        calc |∑ i, ∑ j, E i j * (x i * x j)|
            ≤ ∑ i, |∑ j, E i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |E i j * (x i * x j)| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, (c / (2 * N)) * (|x i| * |x j|) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right (hentry i j).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = (c / (2 * N)) * (∑ i, |x i|) ^ 2 := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
          _ ≤ (c / (2 * N)) * (N * (x ⬝ᵥ x)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              -- Cauchy-Schwarz: (∑ |x i|)² ≤ N * ∑ x i²
              have hcs : (∑ i : n, |x i|) ^ 2 ≤ N * (x ⬝ᵥ x) := by
                have h0 : 0 ≤ ∑ i : n, ∑ j : n, (|x i| - |x j|) ^ 2 :=
                  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
                have hexp : ∑ i : n, ∑ j : n, (|x i| - |x j|) ^ 2 =
                    2 * (N * (x ⬝ᵥ x) - (∑ i : n, |x i|) ^ 2) := by
                  have h1 : ∀ i j : n, (|x i| - |x j|) ^ 2 =
                      x i * x i + x j * x j - 2 * (|x i| * |x j|) := fun i j => by
                    have hsi : |x i| ^ 2 = x i * x i := by rw [sq_abs, sq]
                    have hsj : |x j| ^ 2 = x j * x j := by rw [sq_abs, sq]
                    nlinarith
                  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
                  simp only [dotProduct, N, sq]
                  ring
                linarith
              exact hcs
          _ = (c / 2) * (x ⬝ᵥ x) := by field_simp [hN.ne']
      have hquad_sub : x ⬝ᵥ (((1 / 2 : ℝ) • (B + Bᵀ)) *ᵥ x) -
          x ⬝ᵥ (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x) =
          x ⬝ᵥ (((1 / 2 : ℝ) • (B + Bᵀ) - (1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x) := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      have hge := neg_abs_le (x ⬝ᵥ (((1 / 2 : ℝ) • (B + Bᵀ) - (1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x))
      simp only [star_trivial]
      nlinarith [hlb x, hxx, hc, hdiff_le, hge, hquad_sub]
  · -- Empty index type: every matrix is vacuously PosDef
    rw [not_nonempty_iff] at hne
    have : {A : Matrix n n ℝ | ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef} = Set.univ := by
      ext A; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => (hx (Subsingleton.elim x 0)).elim⟩
      ext i j; exact hne.elim i
    rw [this]; exact isOpen_univ

end CoercivityAndSlater

section Lemma1Main

variable {d₁ d₂ : ℕ}

/-- Lemma 1 (`lem:gauss`), part 1: Attainment of the minimum in the Gaussian program (1). -/
theorem gaussianProgram_exists_globalMinimizer
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef) :
    ∃ B, IsGlobalMinimizer S D₁ D₂ B := by
  obtain ⟨β, hβ, hB0_feas, _, _, _⟩ := exists_slater_point hS hD₁ hD₂
  set B₀ : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ := β • 1
  set M₀ := gaussianObj S B₀
  set K : Set (Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :=
    {B | IsGaussianFeasible S D₁ D₂ B ∧ gaussianObj S B ≤ M₀}
  have hK_ne : K.Nonempty := ⟨B₀, hB0_feas, le_rfl⟩
  -- Continuity of gaussianObj on PSD matrices
  have hobj_cont : ContinuousOn (gaussianObj S) {B | B.PosSemidef} := by
    intro B hB
    unfold gaussianObj
    refine ContinuousWithinAt.add continuousWithinAt_const ?_
    have hP : (S⁻¹ + B).PosDef := posDef_add_posSemidef (posDef_inv hS) hB
    have hdet_cont : Continuous (fun X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ => (S⁻¹ + X).det) :=
      (continuous_const.add continuous_id).matrix_det
    exact ((Real.continuousAt_log hP.det_pos.ne').comp
      (f := fun X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ => (S⁻¹ + X).det)
      hdet_cont.continuousAt).continuousWithinAt
  -- K is closed
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ | IsBlockDiag B} := by
      have heq : {B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ | IsBlockDiag B} =
          (⋂ i : Fin d₁, ⋂ j : Fin d₂, {B | B (Sum.inl i) (Sum.inr j) = 0}) ∩
          (⋂ i : Fin d₂, ⋂ j : Fin d₁, {B | B (Sum.inr i) (Sum.inl j) = 0}) := by
        ext B
        simp only [IsBlockDiag, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun i j => congrFun (congrFun h1 i) j, fun i j => congrFun (congrFun h2 i) j⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Matrix.ext fun i j => h1 i j, Matrix.ext fun i j => h2 i j⟩
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_eq (continuous_matrix_entry (Sum.inl i) (Sum.inr j)) continuous_const)
        (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_eq (continuous_matrix_entry (Sum.inr i) (Sum.inl j)) continuous_const)
    have hinv_cont : ContinuousOn (fun B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ => (S⁻¹ + B)⁻¹)
        {B | B.PosSemidef} := by
      refine continuousOn_inv_posDef.comp (continuous_const.add continuous_id).continuousOn ?_
      intro B hB; exact posDef_add_posSemidef (posDef_inv hS) hB
    have hD1_closed : IsClosed {B | B.PosSemidef ∧ (D₁ - (S⁻¹ + B)⁻¹.toBlocks₁₁).PosSemidef} := by
      have hcont1 : ContinuousOn (fun B => D₁ - (S⁻¹ + B)⁻¹.toBlocks₁₁) {B | B.PosSemidef} :=
        continuousOn_const.sub (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
          (continuous_matrix_entry (Sum.inl i) (Sum.inl j)).continuousOn.comp hinv_cont
            (fun _ _ => Set.mem_univ _))
      exact hcont1.preimage_isClosed_of_isClosed isClosed_posSemidef isClosed_posSemidef
    have hD2_closed : IsClosed {B | B.PosSemidef ∧ (D₂ - (S⁻¹ + B)⁻¹.toBlocks₂₂).PosSemidef} := by
      have hcont2 : ContinuousOn (fun B => D₂ - (S⁻¹ + B)⁻¹.toBlocks₂₂) {B | B.PosSemidef} :=
        continuousOn_const.sub (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
          (continuous_matrix_entry (Sum.inr i) (Sum.inr j)).continuousOn.comp hinv_cont
            (fun _ _ => Set.mem_univ _))
      exact hcont2.preimage_isClosed_of_isClosed isClosed_posSemidef isClosed_posSemidef
    have hsub_closed : IsClosed {B | B.PosSemidef ∧ gaussianObj S B ≤ M₀} :=
      hobj_cont.preimage_isClosed_of_isClosed isClosed_posSemidef isClosed_Iic
    have hK_eq : K = {B | IsBlockDiag B} ∩
        {B | B.PosSemidef ∧ (D₁ - (S⁻¹ + B)⁻¹.toBlocks₁₁).PosSemidef} ∩
        {B | B.PosSemidef ∧ (D₂ - (S⁻¹ + B)⁻¹.toBlocks₂₂).PosSemidef} ∩
        {B | B.PosSemidef ∧ gaussianObj S B ≤ M₀} := by
      ext B; simp only [K, IsGaussianFeasible, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hK_eq]
    exact ((h1.inter hD1_closed).inter hD2_closed).inter hsub_closed
  -- K is contained in a compact box (via coercivity)
  have hK_comp : IsCompact K := by
    obtain ⟨c, hc, hlb⟩ := posDef_exists_lower_bound hS
    set R := Real.exp M₀ / c
    set Box : Set (Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R
    have hBox_comp : IsCompact Box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hBox_comp.of_isClosed_subset hK_closed fun B ⟨⟨_, hBpsd, _, _⟩, hBle⟩ => ?_
    have htr_le : B.trace ≤ R := by
      -- Re-use coercivity with the same c
      set T := posSemidefSqrt hS.posSemidef
      have hTpd : T.PosDef := posDefSqrt_posDef hS
      have hTt : Tᵀ = T := posDef_isSymm hTpd
      have hTsq : T * T = S := posSemidefSqrt_sq hS.posSemidef
      set M := T * B * T
      have hMpsd : M.PosSemidef := by simpa [M, hTt] using posSemidef_congr hBpsd T
      have h1M_det : (1 + M).det = S.det * (S⁻¹ + B).det := by
        have hfac : T * (S⁻¹ + B) * T = 1 + M := by
          have hTST : T * S⁻¹ * T = 1 := by
            calc T * S⁻¹ * T = T⁻¹ * (T * T) * S⁻¹ * T := by
                  rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hTpd, Matrix.one_mul]
              _ = T⁻¹ * (S * S⁻¹) * T := by rw [hTsq, Matrix.mul_assoc T⁻¹ S S⁻¹]
              _ = T⁻¹ * T := by rw [posDef_mul_inv_cancel hS, Matrix.mul_one]
              _ = 1 := posDef_inv_mul_cancel hTpd
          simp only [Matrix.mul_add, Matrix.add_mul, hTST, M]
        rw [← hfac, Matrix.det_mul, Matrix.det_mul]
        calc T.det * (S⁻¹ + B).det * T.det = (T.det * T.det) * (S⁻¹ + B).det := by ring
          _ = (T * T).det * (S⁻¹ + B).det := by rw [Matrix.det_mul]
          _ = S.det * (S⁻¹ + B).det := by rw [hTsq]
      have htr_ge : c * B.trace ≤ M.trace := by
        have hMtr : M.trace = (S * B).trace := by
          calc M.trace = (T * (B * T)).trace := by simp only [M, Matrix.mul_assoc]
            _ = (B * T * T).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
            _ = (B * S).trace := by rw [Matrix.mul_assoc, hTsq]
            _ = (S * B).trace := Matrix.trace_mul_comm B S
        have hSc : (S - c • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨hS.isHermitian.sub (posDef_smul_one hc).isHermitian, fun x => ?_⟩
          simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
          linarith [hlb x]
        have hnn := trace_mul_nonneg hSc hBpsd
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul] at hnn
        linarith
      have hP : (S⁻¹ + B).PosDef := posDef_add_posSemidef (posDef_inv hS) hBpsd
      have h1c_pos : 0 < 1 + c * B.trace := by have := hBpsd.trace_nonneg; positivity
      have hlog : Real.log (1 + c * B.trace) ≤ M₀ := by
        refine le_trans ?_ hBle
        unfold gaussianObj
        rw [← Real.log_mul hS.det_pos.ne' hP.det_pos.ne', ← h1M_det]
        exact Real.log_le_log h1c_pos (le_trans (by linarith) (one_add_trace_le_det_one_add hMpsd))
      have hexp := (Real.log_le_iff_le_exp h1c_pos).mp hlog
      rw [le_div_iff₀ hc]; linarith
    intro i _ j _
    have hdiag_le : ∀ k, B k k ≤ B.trace := fun k =>
      Finset.single_le_sum (fun m _ => hBpsd.diag_nonneg (i := m)) (Finset.mem_univ k)
    have hbij : |B i j| ≤ B.trace := by
      have hsym : B j i = B i j := congrFun (congrFun (posSemidef_isSymm hBpsd) i) j
      set ei : Fin d₁ ⊕ Fin d₂ → ℝ := Pi.single i 1
      set ej : Fin d₁ ⊕ Fin d₂ → ℝ := Pi.single j 1
      have hp1 : 0 ≤ (ei + ej) ⬝ᵥ (B *ᵥ (ei + ej)) := by
        simpa only [star_trivial] using hBpsd.dotProduct_mulVec_nonneg (ei + ej)
      have hp2 : 0 ≤ (ei - ej) ⬝ᵥ (B *ᵥ (ei - ej)) := by
        simpa only [star_trivial] using hBpsd.dotProduct_mulVec_nonneg (ei - ej)
      have hsingle : ∀ a b : Fin d₁ ⊕ Fin d₂, (Pi.single a (1 : ℝ)) ⬝ᵥ (B *ᵥ Pi.single b 1) = B a b := by
        intro a b
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have he1 : (ei + ej) ⬝ᵥ (B *ᵥ (ei + ej)) = B i i + 2 * B i j + B j j := by
        simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, ei, ej, hsingle, hsym]; ring
      have he2 : (ei - ej) ⬝ᵥ (B *ᵥ (ei - ej)) = B i i - 2 * B i j + B j j := by
        simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, ei, ej, hsingle, hsym]; ring
      rw [he1] at hp1; rw [he2] at hp2
      rw [abs_le]
      constructor <;> linarith [hdiag_le i, hdiag_le j]
    exact abs_le.mp (le_trans hbij htr_le)
  obtain ⟨Bstar, hBstar_K, hBstar_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (hobj_cont.mono (fun B hB => hB.1.2.1))
  refine ⟨Bstar, hBstar_K.1, fun B' hB' => ?_⟩
  by_cases hle : gaussianObj S B' ≤ M₀
  · exact hBstar_min ⟨hB', hle⟩
  · linarith [hBstar_K.2]

/-- Lemma 1 (`lem:gauss`), part 2: The infimum over nonsingular feasible `B ≻ 0` equals
`RBT`, and under `BergerTungAchievable`, `Rsum ≤ RBT`. -/
theorem RBT_strict_eq_RBT
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef) :
    RBT_strict S D₁ D₂ = RBT S D₁ D₂ := by
  have hBdd : BddBelow (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B}) := by
    refine ⟨0, ?_⟩
    rintro v ⟨B, hB, rfl⟩
    exact gaussianObj_nonneg hS hB.2.1
  obtain ⟨β, hβ, hB0_feas, hB0_pd, _, _⟩ := exists_slater_point hS hD₁ hD₂
  have hne_strict : (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B ∧ B.PosDef}).Nonempty :=
    ⟨gaussianObj S (β • 1), β • 1, ⟨hB0_feas, hB0_pd⟩, rfl⟩
  have hsub : gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B ∧ B.PosDef} ⊆
      gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B} :=
    Set.image_mono (fun _ h => h.1)
  have hge : RBT S D₁ D₂ ≤ RBT_strict S D₁ D₂ := by
    unfold RBT RBT_strict
    linarith [csInf_le_csInf hBdd hne_strict hsub]
  have hle : RBT_strict S D₁ D₂ ≤ RBT S D₁ D₂ := by
    unfold RBT RBT_strict
    have hinf_le : sInf (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B ∧ B.PosDef}) ≤
        sInf (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B}) := by
      obtain ⟨Bstar, hBstar_feas, hBstar_min⟩ := gaussianProgram_exists_globalMinimizer hS hD₁ hD₂
      have hRBT_eq : sInf (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B}) =
          gaussianObj S Bstar := by
        apply le_antisymm
        · exact csInf_le hBdd ⟨Bstar, hBstar_feas, rfl⟩
        · refine le_csInf ⟨gaussianObj S Bstar, Bstar, hBstar_feas, rfl⟩ ?_
          rintro v ⟨B', hB', rfl⟩; exact hBstar_min B' hB'
      rw [hRBT_eq]
      -- For every η > 0, Bstar + η • 1 is feasible and PosDef, and f(Bstar + η • 1) → f(Bstar)
      have hBdd_strict : BddBelow (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B ∧ B.PosDef}) :=
        hBdd.mono hsub
      have hfeas_η : ∀ η : ℝ, 0 < η →
          IsGaussianFeasible S D₁ D₂ (Bstar + η • 1) ∧ (Bstar + η • 1).PosDef := by
        intro η hη
        have hpd : (Bstar + η • 1).PosDef := posSemidef_add_posDef hBstar_feas.2.1 (posDef_smul_one hη)
        have hP0 : (S⁻¹ + Bstar).PosDef := posDef_add_posSemidef (posDef_inv hS) hBstar_feas.2.1
        have hPη : (S⁻¹ + (Bstar + η • 1)).PosDef := posDef_add_posSemidef (posDef_inv hS) hpd.posSemidef
        have hE_le : ((S⁻¹ + Bstar)⁻¹ - (S⁻¹ + (Bstar + η • 1))⁻¹).PosSemidef := by
          apply posDef_inv_le_inv_of_le hP0 hPη
          have : (S⁻¹ + (Bstar + η • 1)) - (S⁻¹ + Bstar) = η • 1 := by abel
          rw [this]; exact (posDef_smul_one hη).posSemidef
        refine ⟨⟨hBstar_feas.1.add (isBlockDiag_one.smul η), hpd.posSemidef, ?_, ?_⟩, hpd⟩
        · have : D₁ - (S⁻¹ + (Bstar + η • 1))⁻¹.toBlocks₁₁ =
              (D₁ - (S⁻¹ + Bstar)⁻¹.toBlocks₁₁) +
              ((S⁻¹ + Bstar)⁻¹ - (S⁻¹ + (Bstar + η • 1))⁻¹).toBlocks₁₁ := by
            ext i j; simp [Matrix.toBlocks₁₁]
          rw [this]; exact hBstar_feas.2.2.1.add (posSemidef_toBlocks₁₁ hE_le)
        · have : D₂ - (S⁻¹ + (Bstar + η • 1))⁻¹.toBlocks₂₂ =
              (D₂ - (S⁻¹ + Bstar)⁻¹.toBlocks₂₂) +
              ((S⁻¹ + Bstar)⁻¹ - (S⁻¹ + (Bstar + η • 1))⁻¹).toBlocks₂₂ := by
            ext i j; simp [Matrix.toBlocks₂₂]
          rw [this]; exact hBstar_feas.2.2.2.add (posSemidef_toBlocks₂₂ hE_le)
      -- Use log_det_sub_le_trace: f(Bstar + η • 1) - f(Bstar) ≤ η * (Estar.trace)
      have hP0 : (S⁻¹ + Bstar).PosDef := posDef_add_posSemidef (posDef_inv hS) hBstar_feas.2.1
      have hE0 : (S⁻¹ + Bstar)⁻¹.PosDef := posDef_inv hP0
      by_contra hlt
      push_neg at hlt
      set gap := sInf (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B ∧ B.PosDef}) - gaussianObj S Bstar
      have hgap : 0 < gap := sub_pos.mpr hlt
      have hEtr : 0 ≤ (S⁻¹ + Bstar)⁻¹.trace := hE0.posSemidef.trace_nonneg
      set η := gap / (2 * ((S⁻¹ + Bstar)⁻¹.trace + 1))
      have hη : 0 < η := div_pos hgap (by linarith)
      have hPη : (S⁻¹ + (Bstar + η • 1)).PosDef :=
        posDef_add_posSemidef (posDef_inv hS) (hfeas_η η hη).2.posSemidef
      have hdiff_le : gaussianObj S (Bstar + η • 1) - gaussianObj S Bstar ≤ η * (S⁻¹ + Bstar)⁻¹.trace := by
        unfold gaussianObj
        have hlog := log_det_sub_le_trace hPη hP0
        have hsub' : S⁻¹ + (Bstar + η • 1) - (S⁻¹ + Bstar) = η • 1 := by abel
        rw [hsub', Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at hlog
        linarith
      have hinf_le_η : sInf (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B ∧ B.PosDef}) ≤
          gaussianObj S (Bstar + η • 1) :=
        csInf_le hBdd_strict ⟨Bstar + η • 1, hfeas_η η hη, rfl⟩
      have hηtr_lt : η * (S⁻¹ + Bstar)⁻¹.trace < gap := by
        calc η * (S⁻¹ + Bstar)⁻¹.trace = gap * (S⁻¹ + Bstar)⁻¹.trace / (2 * ((S⁻¹ + Bstar)⁻¹.trace + 1)) := by
              simp only [η]; ring
          _ < gap * (2 * ((S⁻¹ + Bstar)⁻¹.trace + 1)) / (2 * ((S⁻¹ + Bstar)⁻¹.trace + 1)) := by
              apply div_lt_div_of_pos_right _ (by linarith); nlinarith
          _ = gap := by field_simp
      linarith
    linarith
  exact le_antisymm hle hge

theorem Rsum_le_RBT
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Rsum : ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hbt : BergerTungAchievable S D₁ D₂ Rsum) :
    Rsum ≤ RBT S D₁ D₂ := by
  rw [← RBT_strict_eq_RBT hS hD₁ hD₂]
  exact hbt

/-- Helper: continuity of `s ↦ (A * (P + s • U)⁻¹ * C).trace` at `s = 0` when `P ≻ 0`. -/
private lemma continuousAt_trace_mul_inv_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    {P U A C : Matrix n n ℝ} (hP : P.PosDef) :
    ContinuousAt (fun s : ℝ => (A * (P + s • U)⁻¹ * C).trace) 0 := by
  have hdet : P.det ≠ 0 := hP.det_pos.ne'
  have hdet_inv : ContinuousAt (fun X : Matrix n n ℝ => Ring.inverse X.det) P := by
    have h' : ContinuousAt (fun X : Matrix n n ℝ => X.det⁻¹) P :=
      (continuous_id.matrix_det.continuousAt).inv₀ hdet
    simpa only [Ring.inverse_eq_inv'] using h'
  have h1 : ContinuousAt (fun X : Matrix n n ℝ => X⁻¹) P := by
    have hc : ContinuousAt (fun X : Matrix n n ℝ => Ring.inverse X.det • X.adjugate) P :=
      hdet_inv.smul continuous_id.matrix_adjugate.continuousAt
    have heq : (fun X : Matrix n n ℝ => X⁻¹) = (fun X => Ring.inverse X.det • X.adjugate) := by
      ext X i j; simp [Matrix.inv_def]
    rw [heq]; exact hc
  have h2 : ContinuousAt (fun s : ℝ => P + s • U) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have h0 : P + (0 : ℝ) • U = P := by simp
  have h1' : ContinuousAt (fun X : Matrix n n ℝ => X⁻¹) (P + (0 : ℝ) • U) := by rwa [h0]
  have hinv0 : ContinuousAt (fun s : ℝ => (P + s • U)⁻¹) 0 :=
    h1'.comp (f := fun s : ℝ => P + s • U) h2
  have htr_lin : Continuous (fun X : Matrix n n ℝ => (A * X * C).trace) := by
    have heq : (fun X : Matrix n n ℝ => (A * X * C).trace) =
        fun X => ∑ i, ∑ j, (C * A) j i * X i j := by
      ext X
      calc (A * X * C).trace
          = (C * (A * X)).trace := Matrix.trace_mul_comm _ _
        _ = ((C * A) * X).trace := by rw [Matrix.mul_assoc]
        _ = ∑ j, ∑ i, (C * A) j i * X i j := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        _ = ∑ i, ∑ j, (C * A) j i * X i j := Finset.sum_comm
    rw [heq]
    exact continuous_sum_finset' _ fun i _ =>
      continuous_sum_finset' _ fun j _ =>
        continuous_const.mul (continuous_matrix_entry i j)
  exact htr_lin.continuousAt.comp (f := fun s : ℝ => (P + s • U)⁻¹) hinv0

set_option maxHeartbeats 800000 in
/-- Lemma 1 (`lem:gauss`), part 3: Every local minimizer of (1) is a KKT point. -/
theorem isKKT_of_isLocalMinimizer
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Bstar : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hloc : IsLocalMinimizer S D₁ D₂ Bstar) :
    IsKKT S D₁ D₂ Bstar := by
  obtain ⟨hBstar_feas, U_nbhd, hU_mem, hU_min⟩ := hloc
  set Pstar := S⁻¹ + Bstar
  have hPstar : Pstar.PosDef := posDef_add_posSemidef (posDef_inv hS) hBstar_feas.2.1
  set Estar := Pstar⁻¹
  have hEstar : Estar.PosDef := posDef_inv hPstar
  -- Step 1: First-order optimality over the convex feasible set:
  -- for every feasible B, 0 ≤ (Estar * (B - Bstar)).trace
  have hlin_opt : ∀ B, IsGaussianFeasible S D₁ D₂ B → 0 ≤ (Estar * (B - Bstar)).trace := by
    intro B hB
    -- For t ∈ (0, 1], Bt = (1 - t) • Bstar + t • B is feasible by matrix convexity of inverse
    have hfeas_t : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsGaussianFeasible S D₁ D₂ ((1 - t) • Bstar + t • B) := by
      intro t ht0 ht1
      have hBt_bd : IsBlockDiag ((1 - t) • Bstar + t • B) :=
        (hBstar_feas.1.smul (1 - t)).add (hB.1.smul t)
      have hBt_psd : ((1 - t) • Bstar + t • B).PosSemidef :=
        (hBstar_feas.2.1.smul (by linarith)).add (hB.2.1.smul ht0)
      have hP_B : (S⁻¹ + B).PosDef := posDef_add_posSemidef (posDef_inv hS) hB.2.1
      have hPt_eq : S⁻¹ + ((1 - t) • Bstar + t • B) = (1 - t) • Pstar + t • (S⁻¹ + B) := by
        ext i j; simp only [Pstar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hconv := posDef_inv_convex hPstar hP_B ht0 ht1
      rw [← hPt_eq] at hconv
      refine ⟨hBt_bd, hBt_psd, ?_, ?_⟩
      · have h1 : D₁ - (S⁻¹ + ((1 - t) • Bstar + t • B))⁻¹.toBlocks₁₁ =
            (1 - t) • (D₁ - Pstar⁻¹.toBlocks₁₁) + t • (D₁ - (S⁻¹ + B)⁻¹.toBlocks₁₁) +
            (((1 - t) • Pstar⁻¹ + t • (S⁻¹ + B)⁻¹) - (S⁻¹ + ((1 - t) • Bstar + t • B))⁻¹).toBlocks₁₁ := by
          ext i j; simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul]; ring
        rw [h1]
        exact ((hBstar_feas.2.2.1.smul (by linarith)).add (hB.2.2.1.smul ht0)).add
          (posSemidef_toBlocks₁₁ hconv)
      · have h2 : D₂ - (S⁻¹ + ((1 - t) • Bstar + t • B))⁻¹.toBlocks₂₂ =
            (1 - t) • (D₂ - Pstar⁻¹.toBlocks₂₂) + t • (D₂ - (S⁻¹ + B)⁻¹.toBlocks₂₂) +
            (((1 - t) • Pstar⁻¹ + t • (S⁻¹ + B)⁻¹) - (S⁻¹ + ((1 - t) • Bstar + t • B))⁻¹).toBlocks₂₂ := by
          ext i j; simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul]; ring
        rw [h2]
        exact ((hBstar_feas.2.2.2.smul (by linarith)).add (hB.2.2.2.smul ht0)).add
          (posSemidef_toBlocks₂₂ hconv)
    -- Pick small t ∈ (0, 1] such that (1 - t) • Bstar + t • B ∈ U_nbhd
    have hcont : Continuous (fun t : ℝ => (1 - t) • Bstar + t • B) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : (1 - (0 : ℝ)) • Bstar + (0 : ℝ) • B = Bstar := by simp
    have hpre : (fun t : ℝ => (1 - t) • Bstar + t • B) ⁻¹' U_nbhd ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by rwa [h0])
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨r, hr_pos, hr_sub⟩ := hpre
    set t := min (r / 2) 1
    have ht0 : 0 < t := lt_min (half_pos hr_pos) one_pos
    have ht1 : t ≤ 1 := min_le_right _ _
    have ht_mem : (1 - t) • Bstar + t • B ∈ U_nbhd := by
      apply hr_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hmin_le := hU_min _ ht_mem (hfeas_t t ht0.le ht1)
    have hPt : (S⁻¹ + ((1 - t) • Bstar + t • B)).PosDef :=
      posDef_add_posSemidef (posDef_inv hS) (hfeas_t t ht0.le ht1).2.1
    have hlog := log_det_sub_le_trace hPt hPstar
    have hsub_P : S⁻¹ + ((1 - t) • Bstar + t • B) - Pstar = t • (B - Bstar) := by
      ext i j; simp only [Pstar, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsub_P, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hlog
    have hdiff_nn : 0 ≤ gaussianObj S ((1 - t) • Bstar + t • B) - gaussianObj S Bstar :=
      sub_nonneg.mpr hmin_le
    unfold gaussianObj at hdiff_nn
    have hmul_nn : 0 ≤ t * (Estar * (B - Bstar)).trace := by linarith
    exact nonneg_of_mul_nonneg_right hmul_nn ht0
  -- Step 2: Hahn-Banach separation on
  -- V = ℝ × Matrix (Fin d₁) (Fin d₁) ℝ × Matrix (Fin d₂) (Fin d₂) ℝ ×
  --         Matrix (Fin d₁) (Fin d₁) ℝ × Matrix (Fin d₂) (Fin d₂) ℝ
  let V := ℝ × Matrix (Fin d₁) (Fin d₁) ℝ × Matrix (Fin d₂) (Fin d₂) ℝ ×
           Matrix (Fin d₁) (Fin d₁) ℝ × Matrix (Fin d₂) (Fin d₂) ℝ
  set K : Set V :=
    {x : V | ∃ B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ,
      IsBlockDiag B ∧ B.IsHermitian ∧ (S⁻¹ + B).PosDef ∧
      (Estar * (B - Bstar)).trace < x.1 ∧
      (symPart x.2.1 - ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁)).PosDef ∧
      (symPart x.2.2.1 - ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂)).PosDef ∧
      (symPart x.2.2.2.1 + B.toBlocks₁₁).PosDef ∧
      (symPart x.2.2.2.2 + B.toBlocks₂₂).PosDef}
  have hK_open : IsOpen K := by
    -- K is a union of open sets indexed by B
    have hK_eq : K = ⋃ (B : {B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ //
        IsBlockDiag B ∧ B.IsHermitian ∧ (S⁻¹ + B).PosDef}),
        {x : V | (Estar * (B.1 - Bstar)).trace < x.1 ∧
          (symPart x.2.1 - ((S⁻¹ + B.1)⁻¹.toBlocks₁₁ - D₁)).PosDef ∧
          (symPart x.2.2.1 - ((S⁻¹ + B.1)⁻¹.toBlocks₂₂ - D₂)).PosDef ∧
          (symPart x.2.2.2.1 + B.1.toBlocks₁₁).PosDef ∧
          (symPart x.2.2.2.2 + B.1.toBlocks₂₂).PosDef} := by
      ext x; simp only [K, Set.mem_iUnion, Set.mem_setOf_eq, Subtype.exists]
      tauto
    rw [hK_eq]
    refine isOpen_iUnion fun B => ?_
    have h1 : IsOpen {x : V | (Estar * (B.1 - Bstar)).trace < x.1} :=
      isOpen_lt continuous_const continuous_fst
    have hsym_sub : ∀ {n : Type} [Fintype n] [DecidableEq n] (C : Matrix n n ℝ),
        Cᵀ = C → IsOpen {A : Matrix n n ℝ | (symPart A - C).PosDef} := by
      intro n _ _ C hCt
      have heq : {A : Matrix n n ℝ | (symPart A - C).PosDef} =
          (fun A => A - C) ⁻¹' {A | ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef} := by
        ext A; simp only [Set.mem_setOf_eq, Set.mem_preimage, symPart]
        have : (1 / 2 : ℝ) • (A - C + (A - C)ᵀ) = (1 / 2 : ℝ) • (A + Aᵀ) - C := by
          rw [Matrix.transpose_sub, hCt]
          ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
        rw [this]
      rw [heq]
      exact isOpen_symPart_posDef.preimage (continuous_id.sub continuous_const)
    have hE_B_sym : ((S⁻¹ + B.1)⁻¹)ᵀ = (S⁻¹ + B.1)⁻¹ := posDef_isSymm (posDef_inv B.2.2.2)
    have hC1_sym : ((S⁻¹ + B.1)⁻¹.toBlocks₁₁ - D₁)ᵀ = (S⁻¹ + B.1)⁻¹.toBlocks₁₁ - D₁ := by
      rw [Matrix.transpose_sub, posDef_isSymm hD₁]
      congr 1; ext i j
      have := congrFun (congrFun hE_B_sym (Sum.inl i)) (Sum.inl j)
      simpa [Matrix.toBlocks₁₁] using this
    have hC2_sym : ((S⁻¹ + B.1)⁻¹.toBlocks₂₂ - D₂)ᵀ = (S⁻¹ + B.1)⁻¹.toBlocks₂₂ - D₂ := by
      rw [Matrix.transpose_sub, posDef_isSymm hD₂]
      congr 1; ext i j
      have := congrFun (congrFun hE_B_sym (Sum.inr i)) (Sum.inr j)
      simpa [Matrix.toBlocks₂₂] using this
    have hB_sym : B.1ᵀ = B.1 := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using B.2.2.1
    have hB1_sym : (-B.1.toBlocks₁₁)ᵀ = -B.1.toBlocks₁₁ := by
      rw [Matrix.transpose_neg]; congr 1; ext i j
      have := congrFun (congrFun hB_sym (Sum.inl i)) (Sum.inl j)
      simpa [Matrix.toBlocks₁₁] using this
    have hB2_sym : (-B.1.toBlocks₂₂)ᵀ = -B.1.toBlocks₂₂ := by
      rw [Matrix.transpose_neg]; congr 1; ext i j
      have := congrFun (congrFun hB_sym (Sum.inr i)) (Sum.inr j)
      simpa [Matrix.toBlocks₂₂] using this
    have h2 : IsOpen {x : V | (symPart x.2.1 - ((S⁻¹ + B.1)⁻¹.toBlocks₁₁ - D₁)).PosDef} :=
      (hsym_sub _ hC1_sym).preimage (f := fun x : V => x.2.1) (continuous_fst.comp continuous_snd)
    have h3 : IsOpen {x : V | (symPart x.2.2.1 - ((S⁻¹ + B.1)⁻¹.toBlocks₂₂ - D₂)).PosDef} :=
      (hsym_sub _ hC2_sym).preimage (f := fun x : V => x.2.2.1)
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have h4 : IsOpen {x : V | (symPart x.2.2.2.1 + B.1.toBlocks₁₁).PosDef} := by
      simpa [sub_neg_eq_add] using
        (hsym_sub _ hB1_sym).preimage (f := fun x : V => x.2.2.2.1)
          (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have h5 : IsOpen {x : V | (symPart x.2.2.2.2 + B.1.toBlocks₂₂).PosDef} := by
      simpa [sub_neg_eq_add] using
        (hsym_sub _ hB2_sym).preimage (f := fun x : V => x.2.2.2.2)
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨Bx, hBx_bd, hBx_h, hPx, htx, hu1x, hu2x, hv1x, hv2x⟩
    rcases hy with ⟨By, hBy_bd, hBy_h, hPy, hty, hu1y, hu2y, hv1y, hv2y⟩
    refine ⟨a • Bx + b • By, (hBx_bd.smul a).add (hBy_bd.smul b), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : Bxᵀ = Bx := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hBx_h
      have h2 : Byᵀ = By := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hBy_h
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, h1, h2]
    · have hPeq : S⁻¹ + (a • Bx + b • By) = a • (S⁻¹ + Bx) + b • (S⁻¹ + By) := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -(S⁻¹ i j) * hab
      rw [hPeq, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
          posDef_isSymm hPx, posDef_isSymm hPy]
      · simp only [star_trivial]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 : 0 < v ⬝ᵥ ((S⁻¹ + Bx) *ᵥ v) := by simpa using hPx.dotProduct_mulVec_pos hv
        have h2 : 0 < v ⬝ᵥ ((S⁻¹ + By) *ᵥ v) := by simpa using hPy.dotProduct_mulVec_pos hv
        rcases eq_or_lt_of_le ha with rfl | hapos
        · have hb1 : b = 1 := by linarith
          rw [hb1]; simp only [zero_mul, one_mul, zero_add]; exact h2
        · have hnn2 : 0 ≤ b * (v ⬝ᵥ ((S⁻¹ + By) *ᵥ v)) := mul_nonneg hb h2.le
          have hpos1 : 0 < a * (v ⬝ᵥ ((S⁻¹ + Bx) *ᵥ v)) := mul_pos hapos h1
          linarith only [hpos1, hnn2]
    · have htr : (Estar * (a • Bx + b • By - Bstar)).trace =
          a * (Estar * (Bx - Bstar)).trace + b * (Estar * (By - Bstar)).trace := by
        have hsub : a • Bx + b • By - Bstar = a • (Bx - Bstar) + b • (By - Bstar) := by
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination (Bstar i j) * hab
        rw [hsub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      rw [htr]
      change a * (Estar * (Bx - Bstar)).trace + b * (Estar * (By - Bstar)).trace < a * x.1 + b * y.1
      rcases eq_or_lt_of_le ha with rfl | hapos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    · have ha' : a = 1 - b := by linarith
      have hPeq : S⁻¹ + (a • Bx + b • By) = (1 - b) • (S⁻¹ + Bx) + b • (S⁻¹ + By) := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ha']; ring
      have hconv := posDef_inv_convex hPx hPy hb (by linarith)
      rw [← hPeq, ← ha'] at hconv
      have hpos : (a • (symPart x.2.1 - ((S⁻¹ + Bx)⁻¹.toBlocks₁₁ - D₁)) +
          b • (symPart y.2.1 - ((S⁻¹ + By)⁻¹.toBlocks₁₁ - D₁))).PosDef := by
        rcases eq_or_lt_of_le ha with rfl | hapos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hu1y
        · rcases eq_or_lt_of_le hb with rfl | hbpos
          · have ha1 : a = 1 := by linarith
            simpa [ha1] using hu1x
          · exact posDef_add_posDef (hu1x.smul hapos) (hu1y.smul hbpos)
      have hsum := posDef_add_posSemidef hpos (posSemidef_toBlocks₁₁ hconv)
      have hxy1 : (a • x + b • y).2.1 = a • x.2.1 + b • y.2.1 := rfl
      have heq1 : symPart (a • x + b • y).2.1 - ((S⁻¹ + (a • Bx + b • By))⁻¹.toBlocks₁₁ - D₁) =
          a • (symPart x.2.1 - ((S⁻¹ + Bx)⁻¹.toBlocks₁₁ - D₁)) +
          b • (symPart y.2.1 - ((S⁻¹ + By)⁻¹.toBlocks₁₁ - D₁)) +
          (a • (S⁻¹ + Bx)⁻¹ + b • (S⁻¹ + By)⁻¹ - (S⁻¹ + (a • Bx + b • By))⁻¹).toBlocks₁₁ := by
        rw [hxy1]
        ext i j; simp only [symPart, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, ha']; ring
      rw [heq1]; exact hsum
    · have ha' : a = 1 - b := by linarith
      have hPeq : S⁻¹ + (a • Bx + b • By) = (1 - b) • (S⁻¹ + Bx) + b • (S⁻¹ + By) := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ha']; ring
      have hconv := posDef_inv_convex hPx hPy hb (by linarith)
      rw [← hPeq, ← ha'] at hconv
      have hpos : (a • (symPart x.2.2.1 - ((S⁻¹ + Bx)⁻¹.toBlocks₂₂ - D₂)) +
          b • (symPart y.2.2.1 - ((S⁻¹ + By)⁻¹.toBlocks₂₂ - D₂))).PosDef := by
        rcases eq_or_lt_of_le ha with rfl | hapos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hu2y
        · rcases eq_or_lt_of_le hb with rfl | hbpos
          · have ha1 : a = 1 := by linarith
            simpa [ha1] using hu2x
          · exact posDef_add_posDef (hu2x.smul hapos) (hu2y.smul hbpos)
      have hsum := posDef_add_posSemidef hpos (posSemidef_toBlocks₂₂ hconv)
      have hxy2 : (a • x + b • y).2.2.1 = a • x.2.2.1 + b • y.2.2.1 := rfl
      have heq2 : symPart (a • x + b • y).2.2.1 - ((S⁻¹ + (a • Bx + b • By))⁻¹.toBlocks₂₂ - D₂) =
          a • (symPart x.2.2.1 - ((S⁻¹ + Bx)⁻¹.toBlocks₂₂ - D₂)) +
          b • (symPart y.2.2.1 - ((S⁻¹ + By)⁻¹.toBlocks₂₂ - D₂)) +
          (a • (S⁻¹ + Bx)⁻¹ + b • (S⁻¹ + By)⁻¹ - (S⁻¹ + (a • Bx + b • By))⁻¹).toBlocks₂₂ := by
        rw [hxy2]
        ext i j; simp only [symPart, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, ha']; ring
      rw [heq2]; exact hsum
    · have hpos : (a • (symPart x.2.2.2.1 + Bx.toBlocks₁₁) +
          b • (symPart y.2.2.2.1 + By.toBlocks₁₁)).PosDef := by
        rcases eq_or_lt_of_le ha with rfl | hapos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hv1y
        · rcases eq_or_lt_of_le hb with rfl | hbpos
          · have ha1 : a = 1 := by linarith
            simpa [ha1] using hv1x
          · exact posDef_add_posDef (hv1x.smul hapos) (hv1y.smul hbpos)
      have hxy3 : (a • x + b • y).2.2.2.1 = a • x.2.2.2.1 + b • y.2.2.2.1 := rfl
      have heq : symPart (a • x + b • y).2.2.2.1 + (a • Bx + b • By).toBlocks₁₁ =
          a • (symPart x.2.2.2.1 + Bx.toBlocks₁₁) + b • (symPart y.2.2.2.1 + By.toBlocks₁₁) := by
        rw [hxy3]
        ext i j; simp only [symPart, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; ring
      rw [heq]; exact hpos
    · have hpos : (a • (symPart x.2.2.2.2 + Bx.toBlocks₂₂) +
          b • (symPart y.2.2.2.2 + By.toBlocks₂₂)).PosDef := by
        rcases eq_or_lt_of_le ha with rfl | hapos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hv2y
        · rcases eq_or_lt_of_le hb with rfl | hbpos
          · have ha1 : a = 1 := by linarith
            simpa [ha1] using hv2x
          · exact posDef_add_posDef (hv2x.smul hapos) (hv2y.smul hbpos)
      have hxy4 : (a • x + b • y).2.2.2.2 = a • x.2.2.2.2 + b • y.2.2.2.2 := rfl
      have heq : symPart (a • x + b • y).2.2.2.2 + (a • Bx + b • By).toBlocks₂₂ =
          a • (symPart x.2.2.2.2 + Bx.toBlocks₂₂) + b • (symPart y.2.2.2.2 + By.toBlocks₂₂) := by
        rw [hxy4]
        ext i j; simp only [symPart, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; ring
      rw [heq]; exact hpos
  -- 0 ∉ K
  have h0_not_mem : (0 : V) ∉ K := by
    rintro ⟨B, hBbd, _, _, htr_lt, hu1, hu2, hv1, hv2⟩
    have hB1 : B.toBlocks₁₁.PosDef := by simpa [symPart] using hv1
    have hB2 : B.toBlocks₂₂.PosDef := by simpa [symPart] using hv2
    have hBpsd : B.PosSemidef := by
      rw [hBbd.eq_blockDiag]; exact (blockDiag_posDef_iff.mpr ⟨hB1, hB2⟩).posSemidef
    have hD1_le : (D₁ - (S⁻¹ + B)⁻¹.toBlocks₁₁).PosSemidef := by
      have h0 : symPart (0 : V).2.1 - ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁) =
          D₁ - (S⁻¹ + B)⁻¹.toBlocks₁₁ := by ext i j; simp [symPart]
      rw [h0] at hu1; exact hu1.posSemidef
    have hD2_le : (D₂ - (S⁻¹ + B)⁻¹.toBlocks₂₂).PosSemidef := by
      have h0 : symPart (0 : V).2.2.1 - ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂) =
          D₂ - (S⁻¹ + B)⁻¹.toBlocks₂₂ := by ext i j; simp [symPart]
      rw [h0] at hu2; exact hu2.posSemidef
    have hfeas : IsGaussianFeasible S D₁ D₂ B := ⟨hBbd, hBpsd, hD1_le, hD2_le⟩
    change (Estar * (B - Bstar)).trace < 0 at htr_lt
    linarith [hlin_opt B hfeas]
  -- Apply geometric Hahn-Banach separation!
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_not_mem
  have hφ_pos : ∀ x ∈ K, 0 < φ x := fun x hx => by simpa [map_zero] using hφ x hx
  -- Extract coordinates of φ: φ(t, U₁, U₂, V₁, V₂) = α * t + tr(L₁' U₁) + tr(L₂' U₂) + tr(M₁' V₁) + tr(M₂' V₂)
  set α : ℝ := φ (1, 0, 0, 0, 0)
  set L₁_raw : Matrix (Fin d₁) (Fin d₁) ℝ := Matrix.of fun i j => φ (0, Matrix.single j i 1, 0, 0, 0)
  set L₂_raw : Matrix (Fin d₂) (Fin d₂) ℝ := Matrix.of fun i j => φ (0, 0, Matrix.single j i 1, 0, 0)
  set M₁_raw : Matrix (Fin d₁) (Fin d₁) ℝ := Matrix.of fun i j => φ (0, 0, 0, Matrix.single j i 1, 0)
  set M₂_raw : Matrix (Fin d₂) (Fin d₂) ℝ := Matrix.of fun i j => φ (0, 0, 0, 0, Matrix.single j i 1)
  have hφ_eval : ∀ (t : ℝ) (U₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (U₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
      (V₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (V₂ : Matrix (Fin d₂) (Fin d₂) ℝ),
      φ (t, U₁, U₂, V₁, V₂) =
        α * t + (L₁_raw * U₁).trace + (L₂_raw * U₂).trace +
        (M₁_raw * V₁).trace + (M₂_raw * V₂).trace := by
    intro t U₁ U₂ V₁ V₂
    have hmat : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
        A = ∑ i, ∑ j, Matrix.single i j (A i j) := fun A => by
      ext r c
      simp only [Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hjc; simp [hjc]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      · intro i _ hir
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hir]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hdecomp : (t, U₁, U₂, V₁, V₂) =
        t • ((1 : ℝ), (0 : Matrix (Fin d₁) (Fin d₁) ℝ), (0 : Matrix (Fin d₂) (Fin d₂) ℝ),
             (0 : Matrix (Fin d₁) (Fin d₁) ℝ), (0 : Matrix (Fin d₂) (Fin d₂) ℝ)) +
        ∑ i, ∑ j, (U₁ i j) • ((0 : ℝ), Matrix.single i j 1, 0, 0, 0) +
        ∑ i, ∑ j, (U₂ i j) • ((0 : ℝ), 0, Matrix.single i j 1, 0, 0) +
        ∑ i, ∑ j, (V₁ i j) • ((0 : ℝ), 0, 0, Matrix.single i j 1, 0) +
        ∑ i, ∑ j, (V₂ i j) • ((0 : ℝ), 0, 0, 0, Matrix.single i j 1) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Prod.fst_sum]; exact hmat U₁
      · simp [Prod.snd_sum, Prod.fst_sum]; exact hmat U₂
      · simp [Prod.snd_sum, Prod.fst_sum]; exact hmat V₁
      · simp [Prod.snd_sum]; exact hmat V₂
    rw [hdecomp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, α]
    have htr : ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ),
        ∑ i, ∑ j, B i j * A j i = (A * B).trace := fun A B => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h1 : ∑ i, ∑ j, U₁ i j * φ (0, Matrix.single i j 1, 0, 0, 0) = (L₁_raw * U₁).trace := by
      simpa [L₁_raw] using htr L₁_raw U₁
    have h2 : ∑ i, ∑ j, U₂ i j * φ (0, 0, Matrix.single i j 1, 0, 0) = (L₂_raw * U₂).trace := by
      simpa [L₂_raw] using htr L₂_raw U₂
    have h3 : ∑ i, ∑ j, V₁ i j * φ (0, 0, 0, Matrix.single i j 1, 0) = (M₁_raw * V₁).trace := by
      simpa [M₁_raw] using htr M₁_raw V₁
    have h4 : ∑ i, ∑ j, V₂ i j * φ (0, 0, 0, 0, Matrix.single i j 1) = (M₂_raw * V₂).trace := by
      simpa [M₂_raw] using htr M₂_raw V₂
    rw [h1, h2, h3, h4]
    ring
  -- Closure inequality: for every B with IsBlockDiag B, B.IsHermitian, (S⁻¹ + B).PosDef,
  -- and any t ≥ tr(E* (B - B*)), U_k ≽ (S⁻¹ + B)⁻¹_{kk} - D_k, V_k ≽ -B_k: φ(t, U₁, U₂, V₁, V₂) ≥ 0
  -- In particular, taking U_k = (S⁻¹ + B)⁻¹_{kk} - D_k + ε I, V_k = -B_k + ε I, t = tr + ε and ε → 0+:
  have hlag_nonneg : ∀ (B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
      (W₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (W₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
      (Z₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (Z₂ : Matrix (Fin d₂) (Fin d₂) ℝ),
      IsBlockDiag B → B.IsHermitian → (S⁻¹ + B).PosDef →
      (symPart W₁).PosSemidef → (symPart W₂).PosSemidef →
      (symPart Z₁).PosSemidef → (symPart Z₂).PosSemidef →
      0 ≤ α * (Estar * (B - Bstar)).trace +
          (L₁_raw * ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁ + W₁)).trace +
          (L₂_raw * ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂ + W₂)).trace +
          (M₁_raw * (-B.toBlocks₁₁ + Z₁)).trace +
          (M₂_raw * (-B.toBlocks₂₂ + Z₂)).trace := by
    intro B W₁ W₂ Z₁ Z₂ hBbd hBh hPB hW1 hW2 hZ1 hZ2
    by_contra hneg
    push_neg at hneg
    set val := α * (Estar * (B - Bstar)).trace +
      (L₁_raw * ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁ + W₁)).trace +
      (L₂_raw * ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂ + W₂)).trace +
      (M₁_raw * (-B.toBlocks₁₁ + Z₁)).trace +
      (M₂_raw * (-B.toBlocks₂₂ + Z₂)).trace
    set C0 := |α| + |L₁_raw.trace| + |L₂_raw.trace| + |M₁_raw.trace| + |M₂_raw.trace| + 1
    have hC0 : 0 < C0 := by positivity
    set ε := (-val) / (2 * C0)
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    set x : V := ((Estar * (B - Bstar)).trace + ε,
      (S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁ + W₁ + ε • 1,
      (S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂ + W₂ + ε • 1,
      -B.toBlocks₁₁ + Z₁ + ε • 1,
      -B.toBlocks₂₂ + Z₂ + ε • 1)
    have hxK : x ∈ K := by
      have hE_B_sym : ((S⁻¹ + B)⁻¹)ᵀ = (S⁻¹ + B)⁻¹ := posDef_isSymm (posDef_inv hPB)
      have hB_sym : Bᵀ = B := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hBh
      have h1s : ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁)ᵀ = (S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁ := by
        rw [Matrix.transpose_sub, posDef_isSymm hD₁]; congr 1; ext i j
        have := congrFun (congrFun hE_B_sym (Sum.inl i)) (Sum.inl j); simpa [Matrix.toBlocks₁₁] using this
      have h2s : ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂)ᵀ = (S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂ := by
        rw [Matrix.transpose_sub, posDef_isSymm hD₂]; congr 1; ext i j
        have := congrFun (congrFun hE_B_sym (Sum.inr i)) (Sum.inr j); simpa [Matrix.toBlocks₂₂] using this
      have h3s : (-B.toBlocks₁₁)ᵀ = -B.toBlocks₁₁ := by
        rw [Matrix.transpose_neg]; congr 1; ext i j
        have := congrFun (congrFun hB_sym (Sum.inl i)) (Sum.inl j); simpa [Matrix.toBlocks₁₁] using this
      have h4s : (-B.toBlocks₂₂)ᵀ = -B.toBlocks₂₂ := by
        rw [Matrix.transpose_neg]; congr 1; ext i j
        have := congrFun (congrFun hB_sym (Sum.inr i)) (Sum.inr j); simpa [Matrix.toBlocks₂₂] using this
      have hεs₁ : (ε • (1 : Matrix (Fin d₁) (Fin d₁) ℝ))ᵀ = ε • 1 := by
        ext i j; simp [Matrix.one_apply, eq_comm]
      have hεs₂ : (ε • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))ᵀ = ε • 1 := by
        ext i j; simp [Matrix.one_apply, eq_comm]
      refine ⟨B, hBbd, hBh, hPB, by linarith, ?_, ?_, ?_, ?_⟩
      · have : symPart x.2.1 - ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁) = symPart W₁ + ε • 1 := by
          dsimp only [x]
          rw [symPart_add, symPart_add, symPart_of_symm h1s, symPart_of_symm hεs₁]; abel
        rw [this]; exact posSemidef_add_posDef hW1 (posDef_smul_one hε)
      · have : symPart x.2.2.1 - ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂) = symPart W₂ + ε • 1 := by
          dsimp only [x]
          rw [symPart_add, symPart_add, symPart_of_symm h2s, symPart_of_symm hεs₂]; abel
        rw [this]; exact posSemidef_add_posDef hW2 (posDef_smul_one hε)
      · have : symPart x.2.2.2.1 + B.toBlocks₁₁ = symPart Z₁ + ε • 1 := by
          dsimp only [x]
          rw [symPart_add, symPart_add, symPart_of_symm h3s, symPart_of_symm hεs₁]; abel
        rw [this]; exact posSemidef_add_posDef hZ1 (posDef_smul_one hε)
      · have : symPart x.2.2.2.2 + B.toBlocks₂₂ = symPart Z₂ + ε • 1 := by
          dsimp only [x]
          rw [symPart_add, symPart_add, symPart_of_symm h4s, symPart_of_symm hεs₂]; abel
        rw [this]; exact posSemidef_add_posDef hZ2 (posDef_smul_one hε)
    have hpos := hφ_pos x hxK
    rw [hφ_eval] at hpos
    have hexp : φ x = val + ε * (α + L₁_raw.trace + L₂_raw.trace + M₁_raw.trace + M₂_raw.trace) := by
      rw [hφ_eval]
      simp only [x, val, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]
      ring
    have hbound : ε * (α + L₁_raw.trace + L₂_raw.trace + M₁_raw.trace + M₂_raw.trace) ≤ (-val) / 2 := by
      have h1 : α + L₁_raw.trace + L₂_raw.trace + M₁_raw.trace + M₂_raw.trace ≤ C0 := by
        linarith [le_abs_self α, le_abs_self L₁_raw.trace, le_abs_self L₂_raw.trace,
          le_abs_self M₁_raw.trace, le_abs_self M₂_raw.trace]
      have h2 : ε * C0 = (-val) / 2 := by simp only [ε]; field_simp [hC0.ne']
      nlinarith
    rw [hφ_eval] at hexp
    linarith
  -- Step 3: Show L₁_raw, L₂_raw, M₁_raw, M₂_raw are symmetric and PSD, and α > 0!
  -- First, any skew-symmetric matrix W (with symPart W = 0) has tr(L₁_raw * W) = 0, so L₁_rawᵀ = L₁_raw!
  have hsym_of_skew : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      (∀ W : Matrix n n ℝ, (symPart W).PosSemidef → 0 ≤ (A * W).trace) → A.PosSemidef := by
    intro n _ _ A hA
    have hAt : Aᵀ = A := by
      ext i j
      -- Test W = E_{ij} - E_{ji} (skew-symmetric, symPart W = 0) and -W
      set W := Matrix.single i j (1 : ℝ) - Matrix.single j i 1
      have hW0 : symPart W = 0 := by
        have hWt : Wᵀ = -W := by
          simp only [W, Matrix.transpose_sub, Matrix.transpose_single]; abel
        simp only [symPart, hWt, add_neg_cancel, smul_zero]
      have h1 := hA W (by rw [hW0]; exact Matrix.PosSemidef.zero)
      have h2 := hA (-W) (by
        have : symPart (-W) = 0 := by
          ext r c; simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
            Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul]
          have := congrFun (congrFun hW0 r) c
          simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
            Matrix.zero_apply, smul_eq_mul] at this
          linarith
        rw [this]; exact Matrix.PosSemidef.zero)
      have htr : (A * W).trace = A j i - A i j := by
        simp only [W, Matrix.mul_sub, Matrix.trace_sub, trace_mul_single]
      have htr2 : (A * (-W)).trace = -(A * W).trace := by rw [Matrix.mul_neg, Matrix.trace_neg]
      rw [htr] at h1; rw [htr2, htr] at h2
      simp only [Matrix.transpose_apply]
      linarith
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hAt, fun x => ?_⟩
    set W := Matrix.vecMulVec x x
    have hWpsd : (symPart W).PosSemidef := by
      have hWsym : symPart W = W := by
        ext i j; simp [symPart, W, Matrix.vecMulVec_apply, mul_comm]; ring
      rw [hWsym]
      simpa using Matrix.posSemidef_vecMulVec_self_star x
    have htr := hA W hWpsd
    have heq : (A * W).trace = x ⬝ᵥ (A *ᵥ x) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, W, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have := congrFun (congrFun hAt i) j
      simp only [Matrix.transpose_apply] at this
      rw [← this]; ring
    simpa [star_trivial, heq] using htr
  -- Derive nonnegativity of (L₁_raw * W).trace for symPart W ≽ 0 by scaling W → t • W (t → ∞)
  have hcone_nn : ∀ (c0 a : ℝ), (∀ t : ℝ, 0 ≤ t → 0 ≤ c0 + t * a) → 0 ≤ a := by
    intro c0 a h
    by_contra hneg; push_neg at hneg
    have h1 := h ((|c0| + 1) / (-a)) (div_nonneg (by positivity) (by linarith))
    have : ((|c0| + 1) / (-a)) * a = -(|c0| + 1) := by field_simp [hneg.ne]
    rw [this] at h1
    linarith [le_abs_self c0]
  have hL1_psd : L₁_raw.PosSemidef := hsym_of_skew L₁_raw fun W hW => by
    refine hcone_nn
      ((L₁_raw * (Estar.toBlocks₁₁ - D₁)).trace + (L₂_raw * (Estar.toBlocks₂₂ - D₂)).trace +
        (M₁_raw * (-Bstar.toBlocks₁₁)).trace + (M₂_raw * (-Bstar.toBlocks₂₂)).trace)
      (L₁_raw * W).trace fun t ht => ?_
    have h := hlag_nonneg Bstar (t • W) 0 0 0 hBstar_feas.1 hBstar_feas.2.1.isHermitian hPstar
      (by rw [symPart_smul]; exact hW.smul ht)
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
    simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_add, add_zero,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have hL2_psd : L₂_raw.PosSemidef := hsym_of_skew L₂_raw fun W hW => by
    refine hcone_nn
      ((L₁_raw * (Estar.toBlocks₁₁ - D₁)).trace + (L₂_raw * (Estar.toBlocks₂₂ - D₂)).trace +
        (M₁_raw * (-Bstar.toBlocks₁₁)).trace + (M₂_raw * (-Bstar.toBlocks₂₂)).trace)
      (L₂_raw * W).trace fun t ht => ?_
    have h := hlag_nonneg Bstar 0 (t • W) 0 0 hBstar_feas.1 hBstar_feas.2.1.isHermitian hPstar
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by rw [symPart_smul]; exact hW.smul ht)
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
    simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_add, add_zero,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have hM1_psd : M₁_raw.PosSemidef := hsym_of_skew M₁_raw fun W hW => by
    refine hcone_nn
      ((L₁_raw * (Estar.toBlocks₁₁ - D₁)).trace + (L₂_raw * (Estar.toBlocks₂₂ - D₂)).trace +
        (M₁_raw * (-Bstar.toBlocks₁₁)).trace + (M₂_raw * (-Bstar.toBlocks₂₂)).trace)
      (M₁_raw * W).trace fun t ht => ?_
    have h := hlag_nonneg Bstar 0 0 (t • W) 0 hBstar_feas.1 hBstar_feas.2.1.isHermitian hPstar
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by rw [symPart_smul]; exact hW.smul ht)
      (by simp [symPart, Matrix.PosSemidef.zero])
    simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_add, add_zero,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have hM2_psd : M₂_raw.PosSemidef := hsym_of_skew M₂_raw fun W hW => by
    refine hcone_nn
      ((L₁_raw * (Estar.toBlocks₁₁ - D₁)).trace + (L₂_raw * (Estar.toBlocks₂₂ - D₂)).trace +
        (M₁_raw * (-Bstar.toBlocks₁₁)).trace + (M₂_raw * (-Bstar.toBlocks₂₂)).trace)
      (M₂_raw * W).trace fun t ht => ?_
    have h := hlag_nonneg Bstar 0 0 0 (t • W) hBstar_feas.1 hBstar_feas.2.1.isHermitian hPstar
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by rw [symPart_smul]; exact hW.smul ht)
    simp only [sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_add, add_zero,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have hα_nn : 0 ≤ α := by
    obtain ⟨β, hβ, hB0_feas, hB0_pd, hD1_gt, hD2_gt⟩ := exists_slater_point hS hD₁ hD₂
    refine hcone_nn (α * ((Estar * (β • 1 - Bstar)).trace + 1)) α fun t ht => ?_
    set x : V := ((Estar * (β • 1 - Bstar)).trace + 1 + t, 0, 0, 0, 0)
    have hxK : x ∈ K := by
      refine ⟨β • 1, isBlockDiag_one.smul β, hB0_pd.isHermitian,
        posDef_add_posDef (posDef_inv hS) hB0_pd, by linarith, ?_, ?_, ?_, ?_⟩
      · simpa [x, symPart] using hD1_gt
      · simpa [x, symPart] using hD2_gt
      · simpa [x, symPart] using posDef_toBlocks₁₁ hB0_pd
      · simpa [x, symPart] using posDef_toBlocks₂₂ hB0_pd
    have hpos := hφ_pos x hxK
    rw [hφ_eval] at hpos
    simp only [x, Matrix.mul_zero, Matrix.trace_zero, add_zero] at hpos
    linarith
  -- Slater condition forces α > 0!
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nn with hα0 | hpos
    · exfalso
      obtain ⟨β, hβ, hB0_feas, hB0_pd, hD1_gt, hD2_gt⟩ := exists_slater_point hS hD₁ hD₂
      have hP0 : (S⁻¹ + β • 1).PosDef := posDef_add_posDef (posDef_inv hS) hB0_pd
      have hlag0 := hlag_nonneg (β • 1) 0 0 0 0 (isBlockDiag_one.smul β) hB0_pd.isHermitian hP0
        (by simp [symPart, Matrix.PosSemidef.zero])
        (by simp [symPart, Matrix.PosSemidef.zero])
        (by simp [symPart, Matrix.PosSemidef.zero])
        (by simp [symPart, Matrix.PosSemidef.zero])
      rw [← hα0, zero_mul, zero_add] at hlag0
      simp only [add_zero] at hlag0
      have h1 : 0 ≤ (L₁_raw * (D₁ - (S⁻¹ + β • 1)⁻¹.toBlocks₁₁)).trace :=
        trace_mul_nonneg hL1_psd hD1_gt.posSemidef
      have h2 : 0 ≤ (L₂_raw * (D₂ - (S⁻¹ + β • 1)⁻¹.toBlocks₂₂)).trace :=
        trace_mul_nonneg hL2_psd hD2_gt.posSemidef
      have h3 : 0 ≤ (M₁_raw * (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).toBlocks₁₁).trace :=
        trace_mul_nonneg hM1_psd (posDef_toBlocks₁₁ hB0_pd).posSemidef
      have h4 : 0 ≤ (M₂_raw * (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).toBlocks₂₂).trace :=
        trace_mul_nonneg hM2_psd (posDef_toBlocks₂₂ hB0_pd).posSemidef
      have hn1 : (L₁_raw * ((S⁻¹ + β • 1)⁻¹.toBlocks₁₁ - D₁)).trace =
          -(L₁_raw * (D₁ - (S⁻¹ + β • 1)⁻¹.toBlocks₁₁)).trace := by
        rw [← Matrix.trace_neg, ← Matrix.mul_neg]; congr 2; abel
      have hn2 : (L₂_raw * ((S⁻¹ + β • 1)⁻¹.toBlocks₂₂ - D₂)).trace =
          -(L₂_raw * (D₂ - (S⁻¹ + β • 1)⁻¹.toBlocks₂₂)).trace := by
        rw [← Matrix.trace_neg, ← Matrix.mul_neg]; congr 2; abel
      have hn3 : (M₁_raw * -(β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).toBlocks₁₁).trace =
          -(M₁_raw * (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).toBlocks₁₁).trace := by
        rw [Matrix.mul_neg, Matrix.trace_neg]
      have hn4 : (M₂_raw * -(β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).toBlocks₂₂).trace =
          -(M₂_raw * (β • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)).toBlocks₂₂).trace := by
        rw [Matrix.mul_neg, Matrix.trace_neg]
      rw [hn1, hn2, hn3, hn4] at hlag0
      -- Each of the 4 traces is 0; since the second factors are PosDef, all 4 raw matrices are 0!
      have hzero_of_pd : ∀ {n : Type} [Fintype n] [DecidableEq n] {A C : Matrix n n ℝ},
          A.PosSemidef → C.PosDef → (A * C).trace = 0 → A = 0 := fun {_} _ _ {A} {C} hA hC htr => by
        have hAC : A * C = 0 := mul_eq_zero_of_trace_mul_eq_zero hA hC.posSemidef htr
        calc A = A * (C * C⁻¹) := by rw [posDef_mul_inv_cancel hC, Matrix.mul_one]
          _ = (A * C) * C⁻¹ := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hAC, Matrix.zero_mul]
      have hL1z : L₁_raw = 0 := hzero_of_pd hL1_psd hD1_gt (by linarith)
      have hL2z : L₂_raw = 0 := hzero_of_pd hL2_psd hD2_gt (by linarith)
      have hM1z : M₁_raw = 0 := hzero_of_pd hM1_psd (posDef_toBlocks₁₁ hB0_pd) (by linarith)
      have hM2z : M₂_raw = 0 := hzero_of_pd hM2_psd (posDef_toBlocks₂₂ hB0_pd) (by linarith)
      -- Then φ = 0 everywhere, contradicting hφ_pos on a Slater point in K!
      set x : V := ((Estar * (β • 1 - Bstar)).trace + 1, 0, 0, 0, 0)
      have hxK : x ∈ K := by
        refine ⟨β • 1, isBlockDiag_one.smul β, hB0_pd.isHermitian, hP0, by linarith, ?_, ?_, ?_, ?_⟩
        · simpa [x, symPart] using hD1_gt
        · simpa [x, symPart] using hD2_gt
        · simpa [x, symPart] using posDef_toBlocks₁₁ hB0_pd
        · simpa [x, symPart] using posDef_toBlocks₂₂ hB0_pd
      have hpos := hφ_pos x hxK
      rw [hφ_eval, ← hα0, hL1z, hL2z, hM1z, hM2z] at hpos
      simp at hpos
    · exact hpos
  -- Step 4: Normalize by α⁻¹ to get L, M and prove complementary slackness & stationarity
  set L₁ := α⁻¹ • L₁_raw
  set L₂ := α⁻¹ • L₂_raw
  set M₁ := α⁻¹ • M₁_raw
  set M₂ := α⁻¹ • M₂_raw
  set L := blockDiag L₁ L₂
  set M := blockDiag M₁ M₂
  have hL1 : L₁.PosSemidef := hL1_psd.smul (inv_nonneg.mpr hα_pos.le)
  have hL2 : L₂.PosSemidef := hL2_psd.smul (inv_nonneg.mpr hα_pos.le)
  have hM1 : M₁.PosSemidef := hM1_psd.smul (inv_nonneg.mpr hα_pos.le)
  have hM2 : M₂.PosSemidef := hM2_psd.smul (inv_nonneg.mpr hα_pos.le)
  have hLag : ∀ B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ,
      IsBlockDiag B → B.IsHermitian → (S⁻¹ + B).PosDef →
      0 ≤ (Estar * (B - Bstar)).trace +
          (L₁ * ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁)).trace +
          (L₂ * ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂)).trace -
          (M₁ * B.toBlocks₁₁).trace -
          (M₂ * B.toBlocks₂₂).trace := by
    intro B hBbd hBh hPB
    have h := hlag_nonneg B 0 0 0 0 hBbd hBh hPB
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
      (by simp [symPart, Matrix.PosSemidef.zero])
    simp only [add_zero, Matrix.mul_neg, Matrix.trace_neg] at h
    have hmul := mul_nonneg (inv_nonneg.mpr hα_pos.le) h
    have hexp : α⁻¹ * (α * (Estar * (B - Bstar)).trace +
        (L₁_raw * ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁)).trace +
        (L₂_raw * ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂)).trace +
        -(M₁_raw * B.toBlocks₁₁).trace +
        -(M₂_raw * B.toBlocks₂₂).trace) =
        (Estar * (B - Bstar)).trace +
        (L₁ * ((S⁻¹ + B)⁻¹.toBlocks₁₁ - D₁)).trace +
        (L₂ * ((S⁻¹ + B)⁻¹.toBlocks₂₂ - D₂)).trace -
        (M₁ * B.toBlocks₁₁).trace -
        (M₂ * B.toBlocks₂₂).trace := by
      simp only [L₁, L₂, M₁, M₂, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      field_simp [hα_pos.ne']; ring
    linarith
  -- Complementary slackness at B = Bstar
  have hLag_star := hLag Bstar hBstar_feas.1 hBstar_feas.2.1.isHermitian hPstar
  rw [sub_self, Matrix.mul_zero, Matrix.trace_zero, zero_add] at hLag_star
  have hc1 : 0 ≤ (L₁ * (D₁ - Estar.toBlocks₁₁)).trace := trace_mul_nonneg hL1 hBstar_feas.2.2.1
  have hc2 : 0 ≤ (L₂ * (D₂ - Estar.toBlocks₂₂)).trace := trace_mul_nonneg hL2 hBstar_feas.2.2.2
  have hc3 : 0 ≤ (M₁ * Bstar.toBlocks₁₁).trace := trace_mul_nonneg hM1 (posSemidef_toBlocks₁₁ hBstar_feas.2.1)
  have hc4 : 0 ≤ (M₂ * Bstar.toBlocks₂₂).trace := trace_mul_nonneg hM2 (posSemidef_toBlocks₂₂ hBstar_feas.2.1)
  have hneg1 : (L₁ * (Estar.toBlocks₁₁ - D₁)).trace = -(L₁ * (D₁ - Estar.toBlocks₁₁)).trace := by
    rw [← Matrix.trace_neg, ← Matrix.mul_neg]; congr 2; abel
  have hneg2 : (L₂ * (Estar.toBlocks₂₂ - D₂)).trace = -(L₂ * (D₂ - Estar.toBlocks₂₂)).trace := by
    rw [← Matrix.trace_neg, ← Matrix.mul_neg]; congr 2; abel
  change 0 ≤ (L₁ * (Estar.toBlocks₁₁ - D₁)).trace + (L₂ * (Estar.toBlocks₂₂ - D₂)).trace -
      (M₁ * Bstar.toBlocks₁₁).trace - (M₂ * Bstar.toBlocks₂₂).trace at hLag_star
  rw [hneg1, hneg2] at hLag_star
  have htr_L1 : (L₁ * (D₁ - Estar.toBlocks₁₁)).trace = 0 := by linarith
  have htr_L2 : (L₂ * (D₂ - Estar.toBlocks₂₂)).trace = 0 := by linarith
  have htr_M1 : (M₁ * Bstar.toBlocks₁₁).trace = 0 := by linarith
  have htr_M2 : (M₂ * Bstar.toBlocks₂₂).trace = 0 := by linarith
  have hcomp_L1 : L₁ * (D₁ - Estar.toBlocks₁₁) = 0 :=
    mul_eq_zero_of_trace_mul_eq_zero hL1 hBstar_feas.2.2.1 htr_L1
  have hcomp_L2 : L₂ * (D₂ - Estar.toBlocks₂₂) = 0 :=
    mul_eq_zero_of_trace_mul_eq_zero hL2 hBstar_feas.2.2.2 htr_L2
  have hcomp_M1 : M₁ * Bstar.toBlocks₁₁ = 0 :=
    mul_eq_zero_of_trace_mul_eq_zero hM1 (posSemidef_toBlocks₁₁ hBstar_feas.2.1) htr_M1
  have hcomp_M2 : M₂ * Bstar.toBlocks₂₂ = 0 :=
    mul_eq_zero_of_trace_mul_eq_zero hM2 (posSemidef_toBlocks₂₂ hBstar_feas.2.1) htr_M2
  -- Stationarity: bd(Estar * L * Estar) + M = bd(Estar)
  -- For any block-diagonal symmetric U, test B = Bstar + s • U for small s > 0 and s < 0!
  have hstat_tr : ∀ U : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ,
      IsBlockDiag U → U.IsHermitian →
      0 ≤ ((bd Estar - bd (Estar * L * Estar) - M) * U).trace := by
    intro U hUbd hUh
    -- For small s > 0, Pstar + s • U is PosDef
    have hP_open : IsOpen {s : ℝ | (Pstar + s • U).PosDef} := by
      have hcont : Continuous (fun s : ℝ => Pstar + s • U) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have heq : {s : ℝ | (Pstar + s • U).PosDef} =
          (fun s : ℝ => Pstar + s • U) ⁻¹' {A | ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef} := by
        ext s; simp only [Set.mem_setOf_eq, Set.mem_preimage]
        have hUt : Uᵀ = U := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hUh
        have hsym : (1 / 2 : ℝ) • ((Pstar + s • U) + (Pstar + s • U)ᵀ) = Pstar + s • U := by
          rw [Matrix.transpose_add, Matrix.transpose_smul, posDef_isSymm hPstar, hUt]
          ext i j; simp; ring
        rw [hsym]
      rw [heq]; exact isOpen_symPart_posDef.preimage hcont
    have h0_mem : (0 : ℝ) ∈ {s : ℝ | (Pstar + s • U).PosDef} := by simpa using hPstar
    rw [Metric.isOpen_iff] at hP_open
    obtain ⟨r, hr_pos, hr_sub⟩ := hP_open 0 h0_mem
    -- Resolvent identity: (Pstar + s • U)⁻¹ - Estar = -s • (Estar * U * Estar) + s² • (Estar * U * (Pstar + s U)⁻¹ * U * Estar)
    have hres : ∀ s : ℝ, (Pstar + s • U).PosDef →
        (Pstar + s • U)⁻¹ - Estar =
          -s • (Estar * U * Estar) + (s ^ 2) • (Estar * U * (Pstar + s • U)⁻¹ * U * Estar) := by
      intro s hPs
      have h1 : (Pstar + s • U)⁻¹ - Estar = -s • ((Pstar + s • U)⁻¹ * U * Estar) := by
        have hmul : (Pstar + s • U) * ((Pstar + s • U)⁻¹ - Estar) = -s • (U * Estar) := by
          rw [Matrix.mul_sub, posDef_mul_inv_cancel hPs, Matrix.add_mul, posDef_mul_inv_cancel hPstar,
            Matrix.smul_mul]
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        calc (Pstar + s • U)⁻¹ - Estar
            = (Pstar + s • U)⁻¹ * ((Pstar + s • U) * ((Pstar + s • U)⁻¹ - Estar)) := by
              rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hPs, Matrix.one_mul]
          _ = (Pstar + s • U)⁻¹ * (-s • (U * Estar)) := by rw [hmul]
          _ = -s • ((Pstar + s • U)⁻¹ * U * Estar) := by simp [Matrix.mul_assoc]
      have h2 : (Pstar + s • U)⁻¹ - Estar = -s • (Estar * U * (Pstar + s • U)⁻¹) := by
        have ht := congrArg Matrix.transpose h1
        have hUt : Uᵀ = U := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hUh
        simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
          posDef_isSymm (posDef_inv hPs), posDef_isSymm hEstar, hUt] at ht
        simpa [Matrix.mul_assoc] using ht
      have hsplit : Estar * U * (Pstar + s • U)⁻¹ =
          Estar * U * Estar + Estar * U * ((Pstar + s • U)⁻¹ - Estar) := by
        rw [← Matrix.mul_add]; simp
      calc (Pstar + s • U)⁻¹ - Estar
          = -s • (Estar * U * (Pstar + s • U)⁻¹) := h2
        _ = -s • (Estar * U * Estar) + -s • (Estar * U * ((Pstar + s • U)⁻¹ - Estar)) := by
            rw [hsplit, smul_add]
        _ = -s • (Estar * U * Estar) + (s ^ 2) • (Estar * U * (Pstar + s • U)⁻¹ * U * Estar) := by
            rw [h1, Matrix.mul_smul, smul_smul, neg_mul_neg, ← sq]
            simp only [Matrix.mul_assoc]
    -- For every s ∈ (0, r), plug B = Bstar + s • U into hLag, divide by s, and let s → 0⁺!
    have hL_split : ∀ X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ,
        (L₁ * X.toBlocks₁₁).trace + (L₂ * X.toBlocks₂₂).trace = (L * X).trace := fun X => by
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks X]
      simp [L, blockDiag, Matrix.fromBlocks_multiply, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    have hM_split : ∀ X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ,
        (M₁ * X.toBlocks₁₁).trace + (M₂ * X.toBlocks₂₂).trace = (M * X).trace := fun X => by
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks X]
      simp [M, blockDiag, Matrix.fromBlocks_multiply, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    -- Show continuity of s ↦ (L * (Estar * U * (Pstar + s • U)⁻¹ * U * Estar)).trace at s = 0
    have hrem_cont : ContinuousAt (fun s : ℝ =>
        (L * (Estar * U * (Pstar + s • U)⁻¹ * U * Estar)).trace) 0 := by
      simpa only [Matrix.mul_assoc] using
        continuousAt_trace_mul_inv_add_smul (U := U) (A := L * Estar * U) (C := U * Estar) hPstar
    -- Bound by taking s → 0⁺
    set g0 := ((bd Estar - bd (Estar * L * Estar) - M) * U).trace
    by_contra hneg
    push_neg at hneg
    -- Find δ > 0 such that for |s| < δ, s * |rem(s)| < -g0 / 2
    have hrem_zero : Filter.Tendsto (fun s : ℝ =>
        s * (L * (Estar * U * (Pstar + s • U)⁻¹ * U * Estar)).trace) (nhds 0) (nhds 0) := by
      simpa using continuousAt_id.tendsto.mul hrem_cont.tendsto
    rw [Metric.tendsto_nhds_nhds] at hrem_zero
    obtain ⟨δ, hδ_pos, hδ_bnd⟩ := hrem_zero (-g0 / 2) (by linarith)
    set s := min (r / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hr_pos) (half_pos hδ_pos)
    have hs_in_r : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hPs : (Pstar + s • U).PosDef := hr_sub hs_in_r
    have hLag_s := hLag (Bstar + s • U) (hBstar_feas.1.add (hUbd.smul s))
      (hBstar_feas.2.1.isHermitian.add (by
        have hUt : Uᵀ = U := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hUh
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, hUt]))
      (by simpa [Pstar, add_assoc] using hPs)
    have hPB_eq : S⁻¹ + (Bstar + s • U) = Pstar + s • U := by simp only [Pstar, add_assoc]
    rw [hPB_eq] at hLag_s
    -- Simplify hLag_s using complementary slackness and hres
    have hL_term : (L₁ * ((Pstar + s • U)⁻¹.toBlocks₁₁ - D₁)).trace +
        (L₂ * ((Pstar + s • U)⁻¹.toBlocks₂₂ - D₂)).trace =
        (L * ((Pstar + s • U)⁻¹ - Estar)).trace := by
      have h1 : (Pstar + s • U)⁻¹.toBlocks₁₁ - D₁ =
          ((Pstar + s • U)⁻¹ - Estar).toBlocks₁₁ - (D₁ - Estar.toBlocks₁₁) := by
        ext i j; simp [Matrix.toBlocks₁₁]
      have h2 : (Pstar + s • U)⁻¹.toBlocks₂₂ - D₂ =
          ((Pstar + s • U)⁻¹ - Estar).toBlocks₂₂ - (D₂ - Estar.toBlocks₂₂) := by
        ext i j; simp [Matrix.toBlocks₂₂]
      have hL1' : (L₁ * ((Pstar + s • U)⁻¹.toBlocks₁₁ - D₁)).trace =
          (L₁ * ((Pstar + s • U)⁻¹ - Estar).toBlocks₁₁).trace := by
        rw [h1, Matrix.mul_sub, Matrix.trace_sub, htr_L1, sub_zero]
      have hL2' : (L₂ * ((Pstar + s • U)⁻¹.toBlocks₂₂ - D₂)).trace =
          (L₂ * ((Pstar + s • U)⁻¹ - Estar).toBlocks₂₂).trace := by
        rw [h2, Matrix.mul_sub, Matrix.trace_sub, htr_L2, sub_zero]
      rw [hL1', hL2', hL_split]
    have hM_term : (M₁ * (Bstar + s • U).toBlocks₁₁).trace + (M₂ * (Bstar + s • U).toBlocks₂₂).trace =
        s * (M * U).trace := by
      have h1 : (Bstar + s • U).toBlocks₁₁ = Bstar.toBlocks₁₁ + s • U.toBlocks₁₁ := by
        ext i j; simp [Matrix.toBlocks₁₁]
      have h2 : (Bstar + s • U).toBlocks₂₂ = Bstar.toBlocks₂₂ + s • U.toBlocks₂₂ := by
        ext i j; simp [Matrix.toBlocks₂₂]
      rw [h1, h2, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        htr_M1, htr_M2, zero_add, zero_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_add, hM_split]
    have hBsub : Bstar + s • U - Bstar = s • U := by abel
    rw [hBsub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hLag_s
    have hcomb : 0 ≤ s * (Estar * U).trace + (L * ((Pstar + s • U)⁻¹ - Estar)).trace -
        s * (M * U).trace := by linarith
    rw [hres s hPs, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hcomb
    -- Rewrite (L * (Estar * U * Estar)).trace = (Estar * L * Estar * U).trace
    have hcyc : (L * (Estar * U * Estar)).trace = (Estar * L * Estar * U).trace := by
      calc (L * (Estar * U * Estar)).trace
          = ((L * Estar) * (U * Estar)).trace := by simp only [Matrix.mul_assoc]
        _ = ((L * Estar * U) * Estar).trace := by simp only [Matrix.mul_assoc]
        _ = (Estar * (L * Estar * U)).trace := Matrix.trace_mul_comm _ _
        _ = (Estar * L * Estar * U).trace := by simp only [Matrix.mul_assoc]
    have hg0_eq : (Estar * U).trace - (Estar * L * Estar * U).trace - (M * U).trace = g0 := by
      simp only [g0, Matrix.sub_mul, Matrix.trace_sub, trace_mul_bd_eq hUbd]
    rw [hcyc] at hcomb
    have hfac : 0 ≤ s * (g0 + s * (L * (Estar * U * (Pstar + s • U)⁻¹ * U * Estar)).trace) := by
      nlinarith
    have hpos_inner : 0 ≤ g0 + s * (L * (Estar * U * (Pstar + s • U)⁻¹ * U * Estar)).trace :=
      nonneg_of_mul_nonneg_right hfac hs_pos
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    have hrem_lt := hδ_bnd hs_dist
    rw [Real.dist_eq, sub_zero] at hrem_lt
    linarith [le_abs_self (s * (L * (Estar * U * (Pstar + s • U)⁻¹ * U * Estar)).trace)]
  -- Since U and -U are both block-diagonal symmetric, the residual R = bd(E*) - bd(E* L E*) - M is 0!
  set R := bd Estar - bd (Estar * L * Estar) - M
  have hR_bd : IsBlockDiag R := ((isBlockDiag_bd _).sub (isBlockDiag_bd _)).sub (isBlockDiag_blockDiag _ _)
  have hR_sym : R.IsHermitian := by
    have hE_sym : Estarᵀ = Estar := posDef_isSymm hEstar
    have hL_sym : Lᵀ = L := posSemidef_isSymm (blockDiag_posSemidef_iff.mpr ⟨hL1, hL2⟩)
    have hM_sym : Mᵀ = M := posSemidef_isSymm (blockDiag_posSemidef_iff.mpr ⟨hM1, hM2⟩)
    have hELE_sym : (Estar * L * Estar)ᵀ = Estar * L * Estar := by
      simp [Matrix.transpose_mul, hE_sym, hL_sym, Matrix.mul_assoc]
    have hbd_sym : ∀ X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ, Xᵀ = X → (bd X)ᵀ = bd X := by
      intro X hX; ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [bd, blockDiag, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
      · simpa using congrFun (congrFun hX (Sum.inl i)) (Sum.inl j)
      · simpa using congrFun (congrFun hX (Sum.inr i)) (Sum.inr j)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [R, Matrix.transpose_sub, hbd_sym _ hE_sym, hbd_sym _ hELE_sym, hM_sym]
  have hR_tr0 : (R * R).trace = 0 := by
    have h1 := hstat_tr R hR_bd hR_sym
    have h2 := hstat_tr (-R) (by simpa using hR_bd.smul (-1)) (by
      ext i j; have := congrFun (congrFun hR_sym i) j
      simp [Matrix.conjTranspose_eq_transpose_of_trivial] at this ⊢; exact this)
    rw [Matrix.mul_neg, Matrix.trace_neg] at h2
    linarith
  have hR_zero : R = 0 := by
    have hRR : (R * Rᴴ).trace = 0 := by
      have hRt : Rᴴ = R := hR_sym
      rwa [hRt]
    exact (Matrix.trace_mul_conjTranspose_self_eq_zero_iff (A := R)).mp hRR
  have hstat_eq : bd (Estar * L * Estar) + M = bd Estar := by
    have : bd Estar - bd (Estar * L * Estar) - M = 0 := hR_zero
    calc bd (Estar * L * Estar) + M = bd Estar - (bd Estar - bd (Estar * L * Estar) - M) := by abel
      _ = bd Estar := by rw [this, sub_zero]
  exact ⟨L, M, hBstar_feas, isBlockDiag_blockDiag _ _, blockDiag_posSemidef_iff.mpr ⟨hL1, hL2⟩,
    isBlockDiag_blockDiag _ _, blockDiag_posSemidef_iff.mpr ⟨hM1, hM2⟩,
    hstat_eq, hcomp_L1, hcomp_L2, hcomp_M1, hcomp_M2⟩

end Lemma1Main

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
