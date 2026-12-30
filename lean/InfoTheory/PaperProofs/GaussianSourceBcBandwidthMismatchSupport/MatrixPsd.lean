import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Defs

/-!
# Finite-Dimensional Matrix PSD, Block Contraction, and Projected Log-Det Inequalities

Pure finite-dimensional linear algebra over `ℝ` (zero external inputs) backing Theorem 1(b),
Lemma 2(b), Theorem 4(a), and Corollary 1(a) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. `trace_mul_nonneg_of_posSemidef`: `Tr(P Q) ≥ 0` for `P, Q ⪰ 0`.
2. `frobNormSq_mono_of_posSemidef`: `0 ⪯ P ⪯ A ⟹ ‖P‖_F² ≤ ‖A‖_F²` (elementary replacement for
   Weyl's eigenvalue monotonicity via `Tr(A²) - Tr(P²) = Tr((A - P)(A + P)) ≥ 0`).
3. `block_psd_frob_bound` and `block_psd_frob_bound_proj`: For `[[A, C], [Cᵀ, B₀]] ⪰ 0` and
   `(1 + s) B₀ = α I_n + D` (`s ≥ 0, α ≥ 0, Dᵀ = D`),
   `(1 + s) ‖C‖_F² ≤ α Tr(A) + ‖A‖_F ‖D‖_F`,
   and when `n < k` there exists a rank-`n` orthogonal projection `Q` sharpening `Tr(A)` to
   `Tr(Q A)`.
4. `posDef_det_le_prod_diag` (Hadamard's inequality) and `fischer_amgm_proj`:
   For `A ≻ 0` and any rank-`n` orthogonal projection `Q` (`0 < n < k`),
   `log det(A) ≤ n log(Tr(Q A)/n) + (k - n) log(Tr((I - Q) A)/(k - n))`.
-/

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-! ### 1. Basic PSD, Trace, and Frobenius Lemmas -/

lemma dotProduct_sum_elim {k n : ℕ} (x₁ x₂ : Fin k → ℝ) (y₁ y₂ : Fin n → ℝ) :
    dotProduct (Sum.elim x₁ y₁) (Sum.elim x₂ y₂) = dotProduct x₁ x₂ + dotProduct y₁ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma trace_symm_mul_le_frob {p : ℕ} {M N : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    (M * N).trace ≤ frobNorm M * frobNorm N := by
  have hsq : ((M * N).trace) ^ 2 ≤ frobNormSq M * frobNormSq N := by
    have htr : (M * N).trace = ∑ ij : Fin p × Fin p, M ij.1 ij.2 * N ij.1 ij.2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hNj : N j i = N i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hN.eq i) j
      rw [hNj]
    have hMsq : frobNormSq M = ∑ ij : Fin p × Fin p, (M ij.1 ij.2) ^ 2 := by
      unfold frobNormSq; rw [Fintype.sum_prod_type]
    have hNsq : frobNormSq N = ∑ ij : Fin p × Fin p, (N ij.1 ij.2) ^ 2 := by
      unfold frobNormSq; rw [Fintype.sum_prod_type]
    rw [htr, hMsq, hNsq]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin p))
      (fun ij : Fin p × Fin p => M ij.1 ij.2) (fun ij : Fin p × Fin p => N ij.1 ij.2)
  have hprod_nonneg : 0 ≤ frobNorm M * frobNorm N :=
    mul_nonneg (frobNorm_nonneg M) (frobNorm_nonneg N)
  nlinarith [sq_abs (M * N).trace, frobNorm_sq M, frobNorm_sq N, le_abs_self (M * N).trace]

lemma posSemidef_diag_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (i : Fin d) : 0 ≤ A i i := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using h

lemma posDef_diag_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (i : Fin d) : 0 < A i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin d → ℝ) ≠ 0 := by
    intro h
    have := congr_fun h i
    simp at this
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hne
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using h

lemma posSemidef_trace_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.trace := by
  rw [Matrix.trace]
  exact Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hA i

lemma posSemidef_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    A.IsSymm := by
  ext i j
  have := congr_fun (congr_fun hA.1 i) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this

lemma posSemidef_transpose_mul_mul_same {p q : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (B : Matrix (Fin p) (Fin q) ℝ) :
    (Bᵀ * A * B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · have hAs := posSemidef_isSymm hA
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : ∀ a b, A b a = A a b := fun a b => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAs.eq a) b
    calc ∑ k, (∑ l, B l j * A l k) * B k i
        = ∑ l, ∑ k, B l j * A l k * B k i := by
            simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ k, ∑ l, B k i * A k l * B l j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
              rw [h1 l k]; ring
      _ = ∑ l, (∑ k, B k i * A k l) * B l j := by
            simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  · have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (B.mulVec x)
    have hrew : dotProduct (star x) ((Bᵀ * A * B).mulVec x) =
        dotProduct (star (B.mulVec x)) (A.mulVec (B.mulVec x)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hrew]; exact h

lemma posSemidef_mul_transpose_same {k n : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    (X * Xᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  · have h : dotProduct (star x) ((X * Xᵀ).mulVec x) = ∑ j : Fin n, (Xᵀ.mulVec x j) ^ 2 := by
      simp only [star_trivial]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, sq]
    rw [h]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma posSemidef_transpose_mul_same {k n : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    (Xᵀ * X).PosSemidef := by
  simpa [Matrix.transpose_transpose] using posSemidef_mul_transpose_same Xᵀ

lemma posSemidef_fromBlocks_topLeft {k n : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {C : Matrix (Fin k) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hBlk : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hBlk ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have := congr_fun (congr_fun hBlk.1 (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks] using this
  · have h := hBlk.2 (Sum.elim x 0)
    simpa [star_trivial, Matrix.fromBlocks_mulVec, dotProduct_sum_elim] using h

lemma posSemidef_fromBlocks_botRight {k n : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {C : Matrix (Fin k) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hBlk : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) : B.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hBlk ⊢
  refine ⟨?_, fun y => ?_⟩
  · ext i j
    have := congr_fun (congr_fun hBlk.1 (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks] using this
  · have h := hBlk.2 (Sum.elim 0 y)
    simpa [star_trivial, Matrix.fromBlocks_mulVec, dotProduct_sum_elim] using h

/-- Trace of the product of two PSD matrices is nonnegative. -/
lemma trace_mul_nonneg_of_posSemidef {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  have hH : P.IsHermitian := hP.1
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hP_eq : P = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hspec := hH.spectral_theorem
    have h1 : (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hH.eigenvectorUnitary)
        (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) =
        U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simp [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def]
    exact hspec.trans h1
  have htr : (P * Q).trace = (Matrix.diagonal hH.eigenvalues * (Uᵀ * Q * U)).trace := by
    conv_lhs => rw [hP_eq]
    calc (U * Matrix.diagonal hH.eigenvalues * Uᵀ * Q).trace
        = (U * (Matrix.diagonal hH.eigenvalues * (Uᵀ * Q))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hH.eigenvalues * (Uᵀ * Q) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal hH.eigenvalues * (Uᵀ * Q * U)).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hP.eigenvalues_nonneg i) ?_
  exact posSemidef_diag_nonneg (posSemidef_transpose_mul_mul_same hQ U) i

/-- Elementary Frobenius monotonicity: `0 ⪯ P ⪯ A ⟹ ‖P‖_F² ≤ ‖A‖_F²`. -/
lemma frobNormSq_mono_of_posSemidef {d : ℕ} {P A : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (hA : A.PosSemidef) (hAP : (A - P).PosSemidef) :
    frobNormSq P ≤ frobNormSq A := by
  rw [frobNormSq_symm (posSemidef_isSymm hP), frobNormSq_symm (posSemidef_isSymm hA)]
  have hdiff : (A * A).trace - (P * P).trace = ((A - P) * (A + P)).trace := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_mul_comm P A]
    ring
  have hnonneg : 0 ≤ ((A - P) * (A + P)).trace :=
    trace_mul_nonneg_of_posSemidef hAP (hA.add hP)
  linarith

lemma frobNorm_mono_of_posSemidef {d : ℕ} {P A : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (hA : A.PosSemidef) (hAP : (A - P).PosSemidef) :
    frobNorm P ≤ frobNorm A :=
  Real.sqrt_le_sqrt (frobNormSq_mono_of_posSemidef hP hA hAP)

/-! ### 2. Spectral Square Root of Positive Definite Matrices and Schur Complement -/

/-- Positive definite matrices have a symmetric positive definite square root `R` with `R * R = B`
and `R⁻¹ * R⁻¹ = B⁻¹`. -/
lemma exists_posDef_sqrt {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ (R Rinv : Matrix (Fin n) (Fin n) ℝ),
      R.IsSymm ∧ Rinv.IsSymm ∧ R * R = B ∧ R * Rinv = 1 ∧ Rinv * R = 1 ∧
      Rinv * Rinv = B⁻¹ := by
  have hH : B.IsHermitian := hB.1
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUTU : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUT : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hB_eq : B = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hspec := hH.spectral_theorem
    have h1 : (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary)
        (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) =
        U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simp [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def]
    exact hspec.trans h1
  let sqEv : Fin n → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  let invSqEv : Fin n → ℝ := fun i => (Real.sqrt (hH.eigenvalues i))⁻¹
  let R : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal sqEv * Uᵀ
  let Rinv : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal invSqEv * Uᵀ
  have hR_symm : R.IsSymm := by
    simp [R, Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]
  have hRinv_symm : Rinv.IsSymm := by
    simp [Rinv, Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]
  have hsq_mul : Matrix.diagonal sqEv * Matrix.diagonal sqEv = Matrix.diagonal hH.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    exact Real.mul_self_sqrt (hB.eigenvalues_pos i).le
  have hRR : R * R = B := by
    calc R * R = U * Matrix.diagonal sqEv * (Uᵀ * U) * Matrix.diagonal sqEv * Uᵀ := by
            simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sqEv * Matrix.diagonal sqEv) * Uᵀ := by
            rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by rw [hsq_mul]
      _ = B := hB_eq.symm
  have hdiag_inv : Matrix.diagonal sqEv * Matrix.diagonal invSqEv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'
  have hdiag_inv' : Matrix.diagonal invSqEv * Matrix.diagonal sqEv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'
  have hRRinv : R * Rinv = 1 := by
    calc R * Rinv = U * Matrix.diagonal sqEv * (Uᵀ * U) * Matrix.diagonal invSqEv * Uᵀ := by
            simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sqEv * Matrix.diagonal invSqEv) * Uᵀ := by
            rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv, Matrix.mul_one, hUUT]
  have hRinvR : Rinv * R = 1 := by
    calc Rinv * R = U * Matrix.diagonal invSqEv * (Uᵀ * U) * Matrix.diagonal sqEv * Uᵀ := by
            simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal invSqEv * Matrix.diagonal sqEv) * Uᵀ := by
            rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv', Matrix.mul_one, hUUT]
  have hBinv : Rinv * Rinv = B⁻¹ := by
    have hmul : B * (Rinv * Rinv) = 1 := by
      rw [← hRR]
      calc (R * R) * (Rinv * Rinv) = R * (R * (Rinv * Rinv)) := Matrix.mul_assoc _ _ _
        _ = R * ((R * Rinv) * Rinv) := by rw [← Matrix.mul_assoc R Rinv Rinv]
        _ = 1 := by rw [hRRinv, Matrix.one_mul, hRRinv]
    exact (Matrix.inv_eq_right_inv hmul).symm
  exact ⟨R, Rinv, hR_symm, hRinv_symm, hRR, hRRinv, hRinvR, hBinv⟩

/-- Schur complement: if `[[A, C], [Cᵀ, B]] ⪰ 0` and `B ≻ 0`, then `A - C B⁻¹ Cᵀ ⪰ 0`. -/
lemma schur_complement_posSemidef {k n : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {C : Matrix (Fin k) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hBlk : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) (hB : B.PosDef) :
    (A - C * B⁻¹ * Cᵀ).PosSemidef := by
  have hA_symm : A.IsSymm := posSemidef_isSymm (posSemidef_fromBlocks_topLeft hBlk)
  obtain ⟨R, Rinv, _, hRinv_symm, hRR, hRRinv, _, hBinv⟩ := exists_posDef_sqrt hB
  have hBinv_symm : B⁻¹.IsSymm := by
    rw [← hBinv, Matrix.IsSymm, Matrix.transpose_mul, hRinv_symm.eq]
  have hBBinv : B * B⁻¹ = 1 := by
    rw [← hBinv, ← hRR]
    calc R * R * (Rinv * Rinv) = R * (R * Rinv) * Rinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRRinv, Matrix.mul_one, hRRinv]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply]
    have h1 : A j i = A i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA_symm.eq i) j
    have h2 : (C * B⁻¹ * Cᵀ) j i = (C * B⁻¹ * Cᵀ) i j := by
      have hsym : (C * B⁻¹ * Cᵀ)ᵀ = C * B⁻¹ * Cᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            hBinv_symm.eq, Matrix.mul_assoc]
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym i) j
    rw [h1, h2]
  · let y : Fin n → ℝ := -(B⁻¹ * Cᵀ).mulVec x
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hBlk).2 (Sum.elim x y)
    have hcalc : dotProduct (Sum.elim x y) ((Matrix.fromBlocks A C Cᵀ B).mulVec (Sum.elim x y)) =
        dotProduct x ((A - C * B⁻¹ * Cᵀ).mulVec x) := by
      rw [Matrix.fromBlocks_mulVec, dotProduct_sum_elim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, Matrix.sub_mulVec, dotProduct_sub]
      have hBy : B.mulVec y = -Cᵀ.mulVec x := by
        simp only [y, Matrix.mulVec_neg]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBBinv, Matrix.one_mul]
      have hCy : C.mulVec y = -(C * B⁻¹ * Cᵀ).mulVec x := by
        simp only [y, Matrix.mulVec_neg]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 : dotProduct y (Cᵀ.mulVec x) + dotProduct y (B.mulVec y) = 0 := by
        rw [hBy, dotProduct_neg]; ring
      rw [hCy, dotProduct_neg]
      linarith
    simpa [star_trivial, hcalc] using hq

/-! ### 3. Block-PSD Frobenius/Trace Bound (with Rank-`n` Projection for `n < k`) -/

/-- Existence of a rank-`n` orthogonal projection `Q ∈ ℝ^{k×k}` containing the column space
of `X ∈ ℝ^{k×n}` whenever `n < k`. -/
lemma exists_rank_n_proj_containing_range {k n : ℕ} (hnk : n < k)
    (X : Matrix (Fin k) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ) ∧ Q * X = X := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let cols : Fin n → E := fun j => WithLp.toLp 2 (fun i => X i j)
  let colSet : Finset E := Finset.univ.image cols
  let V : Submodule ℝ E := Submodule.span ℝ (colSet : Set E)
  have hdimV : Module.finrank ℝ V ≤ n := by
    have h1 := finrank_span_le_card (R := ℝ) (colSet : Set E)
    have h2 : (colSet : Set E).toFinset.card = colSet.card := by simp
    have h3 : colSet.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    have h4 : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    exact h1.trans (by omega)
  have hfinE : Module.finrank ℝ E = k := finrank_euclideanSpace_fin
  have hdim_sum : Module.finrank ℝ V + Module.finrank ℝ (Vᗮ : Submodule ℝ E) = k := by
    rw [Submodule.finrank_add_finrank_orthogonal V, hfinE]
  let bPerp := Module.finBasis ℝ (Vᗮ : Submodule ℝ E)
  let m := n - Module.finrank ℝ V
  have hm_le : m ≤ Module.finrank ℝ (Vᗮ : Submodule ℝ E) := by omega
  let extra : Fin m → E := fun i => (bPerp ⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩ : E)
  let Usub : Submodule ℝ E := Submodule.span ℝ (Set.range extra)
  let W : Submodule ℝ E := V ⊔ Usub
  have hdisj : Disjoint V Usub := by
    rw [Submodule.disjoint_def]
    intro x hxV hxU
    have hxPerp : x ∈ (Vᗮ : Submodule ℝ E) := by
      have hle : Usub ≤ Vᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (bPerp ⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩).2
      exact hle hxU
    have h0 : @inner ℝ E _ x x = 0 := Submodule.inner_right_of_mem_orthogonal hxV hxPerp
    exact inner_self_eq_zero.mp h0
  have hextra_lin : LinearIndependent ℝ extra := by
    have hinj : Function.Injective (fun i : Fin m => (⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩ :
        Fin (Module.finrank ℝ (Vᗮ : Submodule ℝ E)))) := by
      intro a b hab
      have hval : a.val = b.val := Fin.mk.inj hab
      exact Fin.ext hval
    have h1 := bPerp.linearIndependent.comp _ hinj
    exact h1.map' (Vᗮ : Submodule ℝ E).subtype (Submodule.ker_subtype _)
  have hdimU : Module.finrank ℝ Usub = m := by
    have h := finrank_span_eq_card hextra_lin
    have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
    exact h.trans hcard
  have hdimW : Module.finrank ℝ W = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V Usub
    have hinf : (V ⊓ Usub : Submodule ℝ E) = ⊥ := hdisj.eq_bot
    have hbot : Module.finrank ℝ (V ⊓ Usub : Submodule ℝ E) = 0 := by rw [hinf]; exact finrank_bot ℝ E
    have h1 : Module.finrank ℝ W = Module.finrank ℝ V + Module.finrank ℝ Usub := by
      change Module.finrank ℝ W + Module.finrank ℝ ↥(V ⊓ Usub) = _ at h
      rw [hbot, add_zero] at h
      exact h
    rw [h1, hdimU]
    omega
  let bW : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let Q : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => ∑ r : Fin (Module.finrank ℝ W), (bW r : E) i * (bW r : E) j
  have hQ_symm : Q.IsSymm := by
    ext i j
    simp only [Q, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hQ_ortho : ∀ r s : Fin (Module.finrank ℝ W),
      ∑ l : Fin k, (bW r : E) l * (bW s : E) l = if r = s then 1 else 0 := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      have h1 : ‖(bW r : E)‖ = 1 := bW.orthonormal.1 r
      have h2 : ∑ l : Fin k, (bW r : E) l * (bW r : E) l = ‖(bW r : E)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun l _ => by rw [Real.norm_eq_abs, sq_abs, sq]
      rw [if_pos rfl, h2, h1, one_pow]
    · rw [if_neg hrs]
      have h0 : @inner ℝ W _ (bW r) (bW s) = 0 := bW.orthonormal.2 hrs
      have hinner : @inner ℝ E _ (bW r : E) (bW s : E) =
          ∑ l : Fin k, (bW r : E) l * (bW s : E) l := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change ∑ l : Fin k, (bW s : E) l * (bW r : E) l = ∑ l : Fin k, (bW r : E) l * (bW s : E) l
        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
      have hsub : @inner ℝ W _ (bW r) (bW s) = @inner ℝ E _ (bW r : E) (bW s : E) := rfl
      linarith
  have hQQ : Q * Q = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.of_apply]
    have hstep1 : ∑ l : Fin k, (∑ r, (bW r : E) i * (bW r : E) l) * (∑ s, (bW s : E) l * (bW s : E) j) =
        ∑ l : Fin k, ∑ r, ∑ s, ((bW r : E) i * (bW s : E) j) * ((bW r : E) l * (bW s : E) l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hstep1, Finset.sum_comm]
    have hstep2 : ∀ r, ∑ l : Fin k, ∑ s, ((bW r : E) i * (bW s : E) j) * ((bW r : E) l * (bW s : E) l) =
        ∑ s, ((bW r : E) i * (bW s : E) j) * (∑ l : Fin k, (bW r : E) l * (bW s : E) l) := by
      intro r
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hstep2, hQ_ortho]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  have hQ_trace : Q.trace = (n : ℝ) := by
    simp only [Q, Matrix.trace, Matrix.diag, Matrix.of_apply]
    rw [Finset.sum_comm]
    calc ∑ r : Fin (Module.finrank ℝ W), ∑ i : Fin k, (bW r : E) i * (bW r : E) i
        = ∑ r : Fin (Module.finrank ℝ W), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simpa using hQ_ortho r r
      _ = (Module.finrank ℝ W : ℝ) := by simp
      _ = (n : ℝ) := by rw [hdimW]
  have hQX : Q * X = X := by
    ext i j
    have hmem : cols j ∈ W :=
      Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem cols (Finset.mem_univ j))))
    let wj : W := ⟨cols j, hmem⟩
    have hrepr := (bW.sum_repr' wj).symm
    have hcoord : (wj : E) i = ∑ r, (@inner ℝ W _ (bW r) wj) * (bW r : E) i := by
      have h1 : (wj : E) = ∑ r, (@inner ℝ W _ (bW r) wj) • (bW r : E) := by
        have hval := congr_arg Subtype.val hrepr
        simpa [Submodule.coe_sum] using hval
      rw [h1]
      have hsum_apply : ∀ (s : Finset (Fin (Module.finrank ℝ W))) (f : Fin (Module.finrank ℝ W) → E),
          (∑ r ∈ s, f r) i = ∑ r ∈ s, (f r) i := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun r _ => rfl
    simp only [Q, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ l : Fin k, (∑ r, (bW r : E) i * (bW r : E) l) * X l j
        = ∑ r, (∑ l : Fin k, (bW r : E) l * X l j) * (bW r : E) i := by
            have h1 : ∑ l : Fin k, (∑ r, (bW r : E) i * (bW r : E) l) * X l j =
                ∑ l : Fin k, ∑ r, ((bW r : E) l * X l j) * (bW r : E) i := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ r, (@inner ℝ W _ (bW r) wj) * (bW r : E) i := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            change ∑ l : Fin k, (bW r : E) l * (cols j) l = @inner ℝ E _ (bW r : E) (cols j)
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            change ∑ l : Fin k, (bW r : E) l * (cols j) l = ∑ l : Fin k, (cols j) l * (bW r : E) l
            refine Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = (wj : E) i := hcoord.symm
      _ = X i j := rfl
  exact ⟨Q, hQ_symm, hQQ, hQ_trace, hQX⟩

/-- Core block-PSD Frobenius/trace inequality when `B₀` is strictly positive definite. -/
lemma block_psd_frob_bound_posDef {k n : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {C : Matrix (Fin k) (Fin n) ℝ} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (hBlk : (Matrix.fromBlocks A C Cᵀ B0).PosSemidef) (hB0 : B0.PosDef)
    {s α : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hdecomp : (1 + s) • B0 = α • (1 : Matrix (Fin n) (Fin n) ℝ) + D) :
    (1 + s) * frobNormSq C ≤ α * A.trace + frobNorm A * frobNorm D ∧
    (n < k → ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ) ∧
      (1 + s) * frobNormSq C ≤ α * (Q * A).trace + frobNorm A * frobNorm D) := by
  obtain ⟨R, Rinv, hR_symm, hRinv_symm, hRR, hRRinv, hRinvR, hBinv⟩ := exists_posDef_sqrt hB0
  let X : Matrix (Fin k) (Fin n) ℝ := C * Rinv
  have hA_psd : A.PosSemidef := posSemidef_fromBlocks_topLeft hBlk
  have hXXT_eq : X * Xᵀ = C * B0⁻¹ * Cᵀ := by
    simp only [X, Matrix.transpose_mul, hRinv_symm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rinv Rinv, hBinv]
  have hschur : (A - X * Xᵀ).PosSemidef := by
    rw [hXXT_eq]
    exact schur_complement_posSemidef hBlk hB0
  have hXXT_psd : (X * Xᵀ).PosSemidef := posSemidef_mul_transpose_same X
  have hXTX_symm : (Xᵀ * X).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul]
  have hexpand : (1 + s) * frobNormSq C = α * (X * Xᵀ).trace + (Xᵀ * X * D).trace := by
    have hC_eq : C = X * R := by
      simp only [X, Matrix.mul_assoc, hRinvR, Matrix.mul_one]
    have h1 : (1 + s) * frobNormSq C = (Xᵀ * X * ((1 + s) • B0)).trace := by
      rw [frobNormSq_eq_trace_transpose_mul, hC_eq, Matrix.transpose_mul, hR_symm.eq, ← hRR]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc (R * Xᵀ * (X * R)).trace = (R * (Xᵀ * X * R)).trace := by simp only [Matrix.mul_assoc]
        _ = (Xᵀ * X * R * R).trace := Matrix.trace_mul_comm _ _
        _ = (Xᵀ * X * (R * R)).trace := by simp only [Matrix.mul_assoc]
    rw [h1, hdecomp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm Xᵀ X]
  have hterm2 : (Xᵀ * X * D).trace ≤ frobNorm A * frobNorm D := by
    have hcs := trace_symm_mul_le_frob hXTX_symm hD
    have hfrob_eq : frobNorm (Xᵀ * X) = frobNorm (X * Xᵀ) := by
      unfold frobNorm
      congr 1
      have hXXT_symm : (X * Xᵀ).IsSymm := by simp [Matrix.IsSymm, Matrix.transpose_mul]
      rw [frobNormSq_symm hXTX_symm, frobNormSq_symm hXXT_symm]
      calc (Xᵀ * X * (Xᵀ * X)).trace = (Xᵀ * (X * Xᵀ * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * Xᵀ * X * Xᵀ).trace := Matrix.trace_mul_comm _ _
        _ = (X * Xᵀ * (X * Xᵀ)).trace := by simp only [Matrix.mul_assoc]
    have hmono := frobNorm_mono_of_posSemidef hXXT_psd hA_psd hschur
    calc (Xᵀ * X * D).trace ≤ frobNorm (Xᵀ * X) * frobNorm D := hcs
      _ = frobNorm (X * Xᵀ) * frobNorm D := by rw [hfrob_eq]
      _ ≤ frobNorm A * frobNorm D := mul_le_mul_of_nonneg_right hmono (frobNorm_nonneg D)
  refine ⟨?_, ?_⟩
  · have htr_le : (X * Xᵀ).trace ≤ A.trace := by
      have h := posSemidef_trace_nonneg hschur
      rw [Matrix.trace_sub] at h
      linarith
    nlinarith
  · intro hnk
    obtain ⟨Q, hQ_symm, hQQ, hQ_trace, hQX⟩ := exists_rank_n_proj_containing_range hnk X
    refine ⟨Q, hQ_symm, hQQ, hQ_trace, ?_⟩
    have htr_le : (X * Xᵀ).trace ≤ (Q * A).trace := by
      have hQ_psd : (Qᵀ * (A - X * Xᵀ) * Q).PosSemidef :=
        posSemidef_transpose_mul_mul_same hschur Q
      have h0 : 0 ≤ (Qᵀ * (A - X * Xᵀ) * Q).trace := posSemidef_trace_nonneg hQ_psd
      have htr_eq : (Qᵀ * (A - X * Xᵀ) * Q).trace = (Q * A).trace - (X * Xᵀ).trace := by
        rw [hQ_symm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
        have h1 : (Q * A * Q).trace = (Q * A).trace := by
          rw [Matrix.trace_mul_comm (Q * A) Q, ← Matrix.mul_assoc, hQQ]
        have h2 : (Q * (X * Xᵀ) * Q).trace = (X * Xᵀ).trace := by
          have hQXQ : Q * (X * Xᵀ) * Q = X * Xᵀ := by
            calc Q * (X * Xᵀ) * Q = (Q * X) * (Q * X)ᵀ := by
                    simp only [Matrix.transpose_mul, hQ_symm.eq, Matrix.mul_assoc]
              _ = X * Xᵀ := by rw [hQX]
          rw [hQXQ]
        rw [h1, h2]
      linarith
    nlinarith

/-- Helper: adding `ε • 1` (`ε > 0`) to a PSD matrix yields a `PosDef` matrix, and
adding `fromBlocks 0 0 0 (ε • 1)` preserves block PSD. -/
lemma posDef_add_smul_one {n : ℕ} {B0 : Matrix (Fin n) (Fin n) ℝ} (hB0 : B0.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) : (B0 + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hB0.1.add (by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]), fun y hy => ?_⟩
  have h1 : 0 ≤ dotProduct y (B0.mulVec y) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB0).2 y
  have h2 : 0 < dotProduct y ((ε • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec y) := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    refine mul_pos hε ?_
    have hne : ∃ i, y i ≠ 0 := by
      by_contra h; push_neg at h; exact hy (funext h)
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i))
  simp only [Matrix.add_mulVec, dotProduct_add, star_trivial]
  linarith

lemma block_psd_add_botRight_smul_one {k n : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {C : Matrix (Fin k) (Fin n) ℝ} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (hBlk : (Matrix.fromBlocks A C Cᵀ B0).PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    (Matrix.fromBlocks A C Cᵀ (B0 + ε • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
  have hadd : Matrix.fromBlocks A C Cᵀ (B0 + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Matrix.fromBlocks A C Cᵀ B0 + Matrix.fromBlocks 0 0 0 (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    ext (i | i) (j | j) <;> simp
  rw [hadd]
  refine hBlk.add ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z => ?_⟩
  · ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · simp only [star_trivial]
    have hsum : dotProduct z ((Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 0 0
        (ε • (1 : Matrix (Fin n) (Fin n) ℝ))).mulVec z) =
        ε * ∑ j : Fin n, (z (Sum.inr j)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, add_zero,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_mul, mul_ite, mul_one,
        mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    exact mul_nonneg hε (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma continuous_frobNorm_add_smul_one {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Continuous (fun ε : ℝ => frobNorm (D + (c * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  have heq : (fun ε : ℝ => frobNorm (D + (c * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      (fun ε : ℝ => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
        (D i j + (c * ε) * (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2)) := by
    funext ε; rfl
  rw [heq]
  fun_prop

/-- General block-PSD Frobenius/trace inequality for any PSD `B₀` (removes `PosDef` via
`B_ε = B₀ + ε I_n` and `ε ↓ 0`). -/
theorem block_psd_frob_bound {k n : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {C : Matrix (Fin k) (Fin n) ℝ} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (hBlk : (Matrix.fromBlocks A C Cᵀ B0).PosSemidef)
    {s α : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hdecomp : (1 + s) • B0 = α • (1 : Matrix (Fin n) (Fin n) ℝ) + D) :
    (1 + s) * frobNormSq C ≤ α * A.trace + frobNorm A * frobNorm D := by
  have hB0_psd : B0.PosSemidef := posSemidef_fromBlocks_botRight hBlk
  have hε_bound : ∀ ε > (0 : ℝ),
      (1 + s) * frobNormSq C ≤ α * A.trace +
        frobNorm A * frobNorm (D + ((1 + s) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    intro ε hε
    have hB0_psd' := hB0_psd
    have hBε_pd := posDef_add_smul_one hB0_psd' hε
    have hBlkε := block_psd_add_botRight_smul_one hBlk hε.le
    have hdecompε : (1 + s) • (B0 + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        α • (1 : Matrix (Fin n) (Fin n) ℝ) + (D + ((1 + s) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [smul_add, hdecomp, smul_smul, add_assoc]
    have hDε : (D + ((1 + s) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_add, hD.eq]
    exact (block_psd_frob_bound_posDef hBlkε hBε_pd hs hα hDε hdecompε).1
  have hcont : Continuous (fun ε : ℝ =>
      α * A.trace + frobNorm A * frobNorm (D + ((1 + s) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
    continuous_const.add (continuous_const.mul (continuous_frobNorm_add_smul_one D (1 + s)))
  have hlim : Tendsto (fun ε : ℝ =>
      α * A.trace + frobNorm A * frobNorm (D + ((1 + s) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (𝓝[>] 0) (𝓝 (α * A.trace + frobNorm A * frobNorm D)) := by
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h0
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hε_bound ε hε)

/-- Compactness extension: for `n < k`, the rank-`n` projection bound extends to any PSD `B₀`. -/
theorem block_psd_frob_bound_proj {k n : ℕ} (hnk : n < k)
    {A : Matrix (Fin k) (Fin k) ℝ} {C : Matrix (Fin k) (Fin n) ℝ} {B0 : Matrix (Fin n) (Fin n) ℝ}
    (hBlk : (Matrix.fromBlocks A C Cᵀ B0).PosSemidef)
    {s α : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hdecomp : (1 + s) • B0 = α • (1 : Matrix (Fin n) (Fin n) ℝ) + D) :
    ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ) ∧
      (1 + s) * frobNormSq C ≤ α * (Q * A).trace + frobNorm A * frobNorm D := by
  have hB0_psd : B0.PosSemidef := posSemidef_fromBlocks_botRight hBlk
  have hex : ∀ m : ℕ, ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.IsSymm ∧ Q * Q = Q ∧ Q.trace = (n : ℝ) ∧
      (1 + s) * frobNormSq C ≤ α * (Q * A).trace +
        frobNorm A * frobNorm (D + ((1 + s) * (1 / ((m : ℝ) + 1))) • 1) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hB0_psd' := hB0_psd
    have hBε_pd := posDef_add_smul_one hB0_psd' hε
    have hBlkε := block_psd_add_botRight_smul_one hBlk hε.le
    have hdecompε : (1 + s) • (B0 + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        α • (1 : Matrix (Fin n) (Fin n) ℝ) + (D + ((1 + s) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [smul_add, hdecomp, smul_smul, add_assoc]
    have hDε : (D + ((1 + s) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_add, hD.eq]
    exact (block_psd_frob_bound_posDef hBlkε hBε_pd hs hα hDε hdecompε).2 hnk
  choose Qseq hQsymm hQQ hQtr hQineq using hex
  let Kset : Set (Fin k → Fin k → ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Icc (-(Real.sqrt (n : ℝ))) (Real.sqrt (n : ℝ))
  have hK_compact : IsCompact Kset :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hQ_mem : ∀ m, (Qseq m : Fin k → Fin k → ℝ) ∈ Kset := by
    intro m i _ j _
    have hsq : (Qseq m i j) ^ 2 ≤ (n : ℝ) := by
      have hf : frobNormSq (Qseq m) = (n : ℝ) := by
        rw [frobNormSq_symm (hQsymm m), hQQ m, hQtr m]
      rw [← hf]
      unfold frobNormSq
      calc (Qseq m i j) ^ 2
          ≤ ∑ l : Fin k, (Qseq m i l) ^ 2 :=
            Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ r : Fin k, ∑ l : Fin k, (Qseq m r l) ^ 2 :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)
    have habs : |Qseq m i j| ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    exact abs_le.mp habs
  obtain ⟨Qraw, _, φ, hφ_mono, hQ_tendsto⟩ := hK_compact.tendsto_subseq hQ_mem
  let Q : Matrix (Fin k) (Fin k) ℝ := Matrix.of Qraw
  have hQ_symm : Q.IsSymm := by
    ext i j
    have hc1 : Continuous (fun M : Fin k → Fin k → ℝ => M j i) := by fun_prop
    have hc2 : Continuous (fun M : Fin k → Fin k → ℝ => M i j) := by fun_prop
    have h1 : Tendsto (fun m => Qseq (φ m) j i) atTop (𝓝 (Q j i)) :=
      hc1.continuousAt.tendsto.comp hQ_tendsto
    have h2 : Tendsto (fun m => Qseq (φ m) i j) atTop (𝓝 (Q i j)) :=
      hc2.continuousAt.tendsto.comp hQ_tendsto
    have heq : ∀ m, Qseq (φ m) j i = Qseq (φ m) i j := fun m => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hQsymm (φ m)).eq i) j
    exact tendsto_nhds_unique (h1.congr heq) h2
  have hQ_idem : Q * Q = Q := by
    ext i j
    have h1 : Tendsto (fun m => (Qseq (φ m) * Qseq (φ m)) i j) atTop (𝓝 ((Q * Q) i j)) := by
      have hcont : Continuous (fun M : Fin k → Fin k → ℝ => ∑ l : Fin k, M i l * M l j) := by
        fun_prop
      exact hcont.continuousAt.tendsto.comp hQ_tendsto
    have h2 : Tendsto (fun m => (Qseq (φ m) * Qseq (φ m)) i j) atTop (𝓝 (Q i j)) := by
      have hc : Continuous (fun M : Fin k → Fin k → ℝ => M i j) := by fun_prop
      have h3 : Tendsto (fun m => Qseq (φ m) i j) atTop (𝓝 (Q i j)) :=
        hc.continuousAt.tendsto.comp hQ_tendsto
      exact h3.congr fun m => by rw [hQQ (φ m)]
    exact tendsto_nhds_unique h1 h2
  have hQ_trace : Q.trace = (n : ℝ) := by
    have hcont : Continuous (fun M : Fin k → Fin k → ℝ => ∑ i : Fin k, M i i) := by fun_prop
    have h1 : Tendsto (fun m => (Qseq (φ m)).trace) atTop (𝓝 Q.trace) := by
      have h : Tendsto (fun m => ∑ i : Fin k, Qseq (φ m) i i) atTop (𝓝 (∑ i : Fin k, Qraw i i)) :=
        hcont.continuousAt.tendsto.comp hQ_tendsto
      exact h
    have h2 : Tendsto (fun m => (Qseq (φ m)).trace) atTop (𝓝 (n : ℝ)) := by
      simp_rw [hQtr]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  refine ⟨Q, hQ_symm, hQ_idem, hQ_trace, ?_⟩
  have htr_tendsto : Tendsto (fun m => (Qseq (φ m) * A).trace) atTop (𝓝 (Q * A).trace) := by
    have hcont : Continuous (fun M : Fin k → Fin k → ℝ => ∑ i : Fin k, ∑ j : Fin k, M i j * A j i) := by
      fun_prop
    have h : Tendsto (fun m => ∑ i : Fin k, ∑ j : Fin k, Qseq (φ m) i j * A j i)
        atTop (𝓝 (∑ i : Fin k, ∑ j : Fin k, Qraw i j * A j i)) :=
      hcont.continuousAt.tendsto.comp hQ_tendsto
    exact h
  have hε_tendsto : Tendsto (fun m : ℕ => (1 : ℝ) / (((φ m : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have hφ_top : Tendsto (fun m : ℕ => ((φ m : ℕ) : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hφ_top
  have hfrob_tendsto : Tendsto
      (fun m => frobNorm (D + ((1 + s) * (1 / (((φ m : ℕ) : ℝ) + 1))) • (1 : Matrix (Fin n) (Fin n) ℝ)))
      atTop (𝓝 (frobNorm D)) := by
    have h0 := (continuous_frobNorm_add_smul_one D (1 + s)).continuousAt (x := (0 : ℝ))
    have hcomp := h0.tendsto.comp hε_tendsto
    simpa [Function.comp_def] using hcomp
  have hrhs_tendsto := (htr_tendsto.const_mul α).add (hfrob_tendsto.const_mul (frobNorm A))
  exact ge_of_tendsto hrhs_tendsto (Eventually.of_forall fun m => hQineq (φ m))

/-! ### 4. Hadamard's Inequality and Fischer–AM–GM Projected Log-Det Bound -/

/-- Hadamard's inequality for positive definite matrices: `det(A) ≤ ∏_i A_{ii}`. -/
theorem posDef_det_le_prod_diag : ∀ {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ},
    A.PosDef → A.det ≤ ∏ i : Fin k, A i i
  | 0, _, _ => by simp
  | k + 1, A, hA => by
    have h00 : 0 < A 0 0 := posDef_diag_pos hA 0
    let b : Fin k → ℝ := fun i => A i.succ 0
    let A11 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => A i.succ j.succ
    let S : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => A i.succ j.succ - b i * b j / A 0 0
    have hAsymm : A.IsSymm := posSemidef_isSymm hA.posSemidef
    have hS_pd : S.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · ext i j
        have hij : A j.succ i.succ = A i.succ j.succ := by
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAsymm.eq i.succ) j.succ
        simp [S, Matrix.conjTranspose_apply, hij, mul_comm]
      · let v0 : ℝ := -(∑ i : Fin k, b i * v i) / A 0 0
        let w : Fin (k + 1) → ℝ := Fin.cons v0 v
        have hw_ne : w ≠ 0 := by
          intro hw0
          apply hv
          ext i
          have := congr_fun hw0 i.succ
          simpa [w] using this
        have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hw_ne
        have hcalc : dotProduct w (A.mulVec w) = dotProduct v (S.mulVec v) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, w, Fin.cons_zero, Fin.cons_succ]
          have hsym_b : ∀ i : Fin k, A 0 i.succ = b i := fun i => by
            simpa [b, Matrix.transpose_apply] using congr_fun (congr_fun hAsymm.eq i.succ) 0
          simp_rw [hsym_b]
          have hS_expand : ∑ i : Fin k, v i * ∑ j : Fin k, S i j * v j =
              (∑ i : Fin k, v i * ∑ j : Fin k, A i.succ j.succ * v j) -
                (∑ i : Fin k, b i * v i) ^ 2 / A 0 0 := by
            simp only [S, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
            congr 1
            have hfac : ∑ i : Fin k, v i * ∑ j : Fin k, b i * b j / A 0 0 * v j =
                (∑ i : Fin k, b i * v i) * (∑ j : Fin k, b j * v j) / A 0 0 := by
              rw [Finset.sum_mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hfac, sq]
          rw [hS_expand]
          have hlin1 : ∑ i : Fin k, v i * (b i * v0 + ∑ j : Fin k, A i.succ j.succ * v j) =
              v0 * (∑ i : Fin k, b i * v i) + ∑ i : Fin k, v i * ∑ j : Fin k, A i.succ j.succ * v j := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hlin1]
          have h00_ne : A 0 0 ≠ 0 := h00.ne'
          simp only [v0]
          field_simp
          ring
        simpa [star_trivial, hcalc] using hq
    have hdet : A.det = A 0 0 * S.det := by
      let e : Fin (k + 1) ≃ Fin 1 ⊕ Fin k :=
        { toFun := Fin.cases (Sum.inl 0) Sum.inr
          invFun := Sum.elim (fun _ => 0) Fin.succ
          left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun x => by
            cases x with
            | inl i => fin_cases i; rfl
            | inr i => rfl }
      let M : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ := A.submatrix e.symm e.symm
      have hdetM : M.det = A.det := Matrix.det_reindex_self e A
      have hM_eq : M = Matrix.fromBlocks
          (Matrix.of fun (_ _ : Fin 1) => A 0 0)
          (Matrix.of fun (_ : Fin 1) (j : Fin k) => A 0 j.succ)
          (Matrix.of fun (i : Fin k) (_ : Fin 1) => b i)
          A11 := by
        ext (i | i) (j | j)
        · fin_cases i; fin_cases j; rfl
        · fin_cases i; rfl
        · fin_cases j; rfl
        · rfl
      have hinv11 : (Matrix.of fun (_ _ : Fin 1) => A 0 0)⁻¹ =
          Matrix.of fun (_ _ : Fin 1) => (A 0 0)⁻¹ := by
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, mul_inv_cancel₀ h00.ne']
      have hschur_eq : A11 - (Matrix.of fun (i : Fin k) (_ : Fin 1) => b i) *
          (Matrix.of fun (_ _ : Fin 1) => A 0 0)⁻¹ *
          (Matrix.of fun (_ : Fin 1) (j : Fin k) => A 0 j.succ) = S := by
        ext i j
        have hbj : A 0 j.succ = b j := by
          simpa [b, Matrix.transpose_apply] using congr_fun (congr_fun hAsymm.eq j.succ) 0
        rw [hinv11]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, A11, S, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, hbj, div_eq_mul_inv]
        ring
      have hdet11 : (Matrix.of fun (_ _ : Fin 1) => A 0 0).det = A 0 0 := by
        simp [Matrix.det_unique]
      have hinv_inst : Invertible (Matrix.of fun (_ _ : Fin 1) => A 0 0) :=
        Matrix.invertibleOfIsUnitDet _ (by rw [hdet11]; exact isUnit_iff_ne_zero.mpr h00.ne')
      rw [← hdetM, hM_eq, Matrix.det_fromBlocks₁₁, hdet11]
      have hinv_eq : ⅟(Matrix.of fun (_ _ : Fin 1) => A 0 0) =
          (Matrix.of fun (_ _ : Fin 1) => A 0 0)⁻¹ := by
        rw [Matrix.invOf_eq_nonsing_inv]
      rw [hinv_eq, hschur_eq]
    have hIH := posDef_det_le_prod_diag hS_pd
    have hdiag_le : ∏ i : Fin k, S i i ≤ ∏ i : Fin k, A i.succ i.succ := by
      have hprod_le : ∀ s : Finset (Fin k), ∏ i ∈ s, S i i ≤ ∏ i ∈ s, A i.succ i.succ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hSa : 0 ≤ S a a := (posDef_diag_pos hS_pd a).le
          have hSa_le : S a a ≤ A a.succ a.succ := by
            simp only [S, Matrix.of_apply]
            have hsq : 0 ≤ b a * b a / A 0 0 := div_nonneg (mul_self_nonneg _) h00.le
            linarith
          have hprod_nn : 0 ≤ ∏ i ∈ s, S i i :=
            Finset.prod_nonneg fun i _ => (posDef_diag_pos hS_pd i).le
          exact mul_le_mul hSa_le ih hprod_nn (hSa.trans hSa_le)
      exact hprod_le Finset.univ
    rw [hdet, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (hIH.trans hdiag_le) h00.le

/-- **Projected Fischer–AM–GM Log-Det Inequality (Lemma 2(b) core):**
For any positive definite `A ∈ ℝ^{k×k}` and any rank-`n` orthogonal projection `Q ∈ ℝ^{k×k}`
(`Qᵀ = Q`, `Q² = Q`, `Tr(Q) = n`, `0 < n < k`):
1. `0 < Tr(Q A)` and `0 < Tr((I - Q) A)`;
2. `log det(A) ≤ n log(Tr(Q A) / n) + (k - n) log(Tr((I - Q) A) / (k - n))`. -/
theorem fischer_amgm_proj {k n : ℕ} (hn : 0 < n) (hnk : n < k)
    {A Q : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (hQ_symm : Q.IsSymm) (hQQ : Q * Q = Q) (hQ_trace : Q.trace = (n : ℝ)) :
    0 < (Q * A).trace ∧ 0 < ((1 - Q) * A).trace ∧
    Real.log A.det ≤
      (n : ℝ) * Real.log ((Q * A).trace / (n : ℝ)) +
      ((k - n : ℕ) : ℝ) * Real.log (((1 - Q) * A).trace / ((k - n : ℕ) : ℝ)) := by
  have hQH : Q.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ_symm.eq
  let U : Matrix (Fin k) (Fin k) ℝ := (hQH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hUTU : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hQH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUT : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hQH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let ev : Fin k → ℝ := hQH.eigenvalues
  have hQ_eq : Q = U * Matrix.diagonal ev * Uᵀ := by
    have hspec := hQH.spectral_theorem
    have h1 : (Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) hQH.eigenvectorUnitary)
        (Matrix.diagonal (RCLike.ofReal ∘ hQH.eigenvalues)) =
        U * Matrix.diagonal ev * Uᵀ := by
      simp [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def]
    exact hspec.trans h1
  have hev_idem : ∀ i : Fin k, ev i = 0 ∨ ev i = 1 := by
    intro i
    have hdiag_sq : Matrix.diagonal ev * Matrix.diagonal ev = Matrix.diagonal ev := by
      have h1 : Uᵀ * (Q * Q) * U = Uᵀ * Q * U := by rw [hQQ]
      have hL : Uᵀ * (Q * Q) * U = Matrix.diagonal ev * Matrix.diagonal ev := by
        rw [hQ_eq]
        calc Uᵀ * (U * Matrix.diagonal ev * Uᵀ * (U * Matrix.diagonal ev * Uᵀ)) * U
            = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ev * Matrix.diagonal ev := by
                rw [hUTU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      have hR : Uᵀ * Q * U = Matrix.diagonal ev := by
        rw [hQ_eq]
        calc Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U
            = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ev := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
      rw [← hL, ← hR, h1]
    have hi := congr_fun (congr_fun hdiag_sq i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
    have hfac : ev i * (ev i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  let S1 : Finset (Fin k) := Finset.univ.filter (fun i => ev i = 1)
  let S0 : Finset (Fin k) := Finset.univ.filter (fun i => ev i ≠ 1)
  have hS0_zero : ∀ i ∈ S0, ev i = 0 := by
    intro i hi
    have hne : ev i ≠ 1 := (Finset.mem_filter.mp hi).2
    rcases hev_idem i with h0 | h1
    · exact h0
    · exact absurd h1 hne
  have hcardS1 : (S1.card : ℝ) = (n : ℝ) := by
    have htr : Q.trace = ∑ i : Fin k, ev i := by
      rw [hQ_eq, Matrix.trace_mul_comm (U * Matrix.diagonal ev) Uᵀ, ← Matrix.mul_assoc,
          hUTU, Matrix.one_mul, Matrix.trace_diagonal]
    have hsum : ∑ i : Fin k, ev i = (S1.card : ℝ) := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => ev i = 1) ev
      have h1 : ∑ i ∈ S1, ev i = (S1.card : ℝ) := by
        calc ∑ i ∈ S1, ev i = ∑ _i ∈ S1, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (S1.card : ℝ) := by simp
      have h0 : ∑ i ∈ S0, ev i = 0 := Finset.sum_eq_zero fun i hi => hS0_zero i hi
      change ∑ i ∈ S1, ev i + ∑ i ∈ S0, ev i = ∑ i : Fin k, ev i at hpart
      linarith
    linarith
  have hcardS1_nat : S1.card = n := Nat.cast_injective hcardS1
  have hcardS0_nat : S0.card = k - n := by
    have hsum : S1.card + S0.card = (Finset.univ : Finset (Fin k)).card :=
      Finset.card_filter_add_card_filter_not (fun i : Fin k => ev i = 1)
    rw [Finset.card_fin, hcardS1_nat] at hsum
    omega
  let A' : Matrix (Fin k) (Fin k) ℝ := Uᵀ * A * U
  have hA'_pd : A'.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [A', Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [(posSemidef_isSymm hA.posSemidef).eq]
    · have hUx : U.mulVec x ≠ 0 := by
        intro h0
        apply hx
        have := congr_arg Uᵀ.mulVec h0
        simpa [Matrix.mulVec_mulVec, hUTU] using this
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hUx
      have hrew : dotProduct (star x) (A'.mulVec x) =
          dotProduct (star (U.mulVec x)) (A.mulVec (U.mulVec x)) := by
        simp only [A', star_trivial]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hrew]; exact h
  have hdet_eq : A'.det = A.det := by
    simp only [A', Matrix.det_mul, Matrix.det_transpose]
    have hUdet : U.det * U.det = 1 := by
      have h := congr_arg Matrix.det hUTU
      simpa [Matrix.det_mul, Matrix.det_transpose] using h
    calc U.det * A.det * U.det = (U.det * U.det) * A.det := by ring
      _ = A.det := by rw [hUdet, one_mul]
  have htrQA : (Q * A).trace = ∑ i ∈ S1, A' i i := by
    have h1 : (Q * A).trace = (Matrix.diagonal ev * A').trace := by
      rw [hQ_eq]
      calc (U * Matrix.diagonal ev * Uᵀ * A).trace
          = (U * (Matrix.diagonal ev * (Uᵀ * A))).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal ev * (Uᵀ * A) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal ev * A').trace := by simp only [A', Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => ev i = 1)
      (fun i => ev i * A' i i)).symm
    change ∑ i : Fin k, ev i * A' i i = ∑ i ∈ S1, ev i * A' i i + ∑ i ∈ S0, ev i * A' i i at hpart
    rw [hpart]
    have hsum1 : ∑ i ∈ S1, ev i * A' i i = ∑ i ∈ S1, A' i i :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    have hsum0 : ∑ i ∈ S0, ev i * A' i i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hS0_zero i hi, zero_mul]
    rw [hsum1, hsum0, add_zero]
  have htrIQA : ((1 - Q) * A).trace = ∑ i ∈ S0, A' i i := by
    have htot : A.trace = A'.trace := by
      simp only [A']
      rw [Matrix.trace_mul_comm (Uᵀ * A) U, ← Matrix.mul_assoc, hUUT, Matrix.one_mul]
    have hsub : ((1 - Q) * A).trace = A'.trace - (Q * A).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htot]
    rw [hsub, htrQA]
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => ev i = 1)
      (fun i => A' i i)).symm
    change A'.trace = ∑ i ∈ S1, A' i i + ∑ i ∈ S0, A' i i at hpart
    linarith
  have hS1_nonempty : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hS0_nonempty : S0.Nonempty := Finset.card_pos.mp (by omega)
  have hQA_pos : 0 < (Q * A).trace := by
    rw [htrQA]
    exact Finset.sum_pos (fun i _ => posDef_diag_pos hA'_pd i) hS1_nonempty
  have hIQA_pos : 0 < ((1 - Q) * A).trace := by
    rw [htrIQA]
    exact Finset.sum_pos (fun i _ => posDef_diag_pos hA'_pd i) hS0_nonempty
  refine ⟨hQA_pos, hIQA_pos, ?_⟩
  have hdet_pos : 0 < A'.det := hA'_pd.det_pos
  have hhad : Real.log A.det ≤ ∑ i : Fin k, Real.log (A' i i) := by
    rw [← hdet_eq]
    have hprod_pos : ∀ i : Fin k, A' i i ≠ 0 := fun i => (posDef_diag_pos hA'_pd i).ne'
    calc Real.log A'.det ≤ Real.log (∏ i : Fin k, A' i i) :=
            Real.log_le_log hdet_pos (posDef_det_le_prod_diag hA'_pd)
      _ = ∑ i : Fin k, Real.log (A' i i) := Real.log_prod (fun i _ => hprod_pos i)
  have hpart_log : ∑ i : Fin k, Real.log (A' i i) =
      ∑ i ∈ S1, Real.log (A' i i) + ∑ i ∈ S0, Real.log (A' i i) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => ev i = 1)
      (fun i => Real.log (A' i i))).symm
  -- Elementary finite Jensen for log via log(u) ≤ u - 1:
  have hlog_jensen : ∀ (S : Finset (Fin k)) (hS : 0 < (S.card : ℝ)),
      ∑ i ∈ S, Real.log (A' i i) ≤ (S.card : ℝ) * Real.log ((∑ i ∈ S, A' i i) / (S.card : ℝ)) := by
    intro S hS
    set μ := (∑ i ∈ S, A' i i) / (S.card : ℝ)
    have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS)
    have hμ_pos : 0 < μ := div_pos (Finset.sum_pos (fun i _ => posDef_diag_pos hA'_pd i) hS_ne) hS
    have hpt : ∀ i ∈ S, Real.log (A' i i) - Real.log μ ≤ A' i i / μ - 1 := fun i _ => by
      rw [← Real.log_div (posDef_diag_pos hA'_pd i).ne' hμ_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (posDef_diag_pos hA'_pd i) hμ_pos)
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum
    have hdiv_eq : (∑ i ∈ S, A' i i) / μ = (S.card : ℝ) := by
      have hsum_pos : 0 < ∑ i ∈ S, A' i i := Finset.sum_pos (fun i _ => posDef_diag_pos hA'_pd i) hS_ne
      dsimp only [μ]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hsum_pos.ne']
    linarith
  have hjensen1 : ∑ i ∈ S1, Real.log (A' i i) ≤ (n : ℝ) * Real.log ((Q * A).trace / (n : ℝ)) := by
    have h := hlog_jensen S1 (by rw [hcardS1]; exact Nat.cast_pos.mpr hn)
    rwa [hcardS1, ← htrQA] at h
  have hjensen0 : ∑ i ∈ S0, Real.log (A' i i) ≤
      ((k - n : ℕ) : ℝ) * Real.log (((1 - Q) * A).trace / ((k - n : ℕ) : ℝ)) := by
    have hcardS0 : (S0.card : ℝ) = ((k - n : ℕ) : ℝ) := by rw [hcardS0_nat]
    have h := hlog_jensen S0 (by rw [hcardS0]; exact Nat.cast_pos.mpr (by omega))
    rwa [hcardS0, ← htrIQA] at h
  linarith

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
