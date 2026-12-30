import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.MatrixHelpers

/-!
# Lemma 1: Indefinite-Remainder Trace-Norm Estimates and Powers–Størmer Inequality

Formalizes Lemma 1 of the paper:
- `powers_stormer`: for PSD `P, Q`, `Re Tr((P - Q)^2) ≤ ‖P^2 - Q^2‖_1`.
- `lemma_indef_rb_norm`: `‖R B‖_1 ≤ √(d_B * ‖B‖_2)`.
- `lemma_indef_y_lower`: `‖Y(B)‖_1 ≥ 1 - 2 d_B - 2 ‖R B‖_1`.
- `lemma_indef_avg_upper`: `‖H^2 - (H B + B H)/2‖_1 ≤ 1 - Re Tr(H B) - d_B + ‖R B‖_1`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

/-- Elementary Powers–Størmer inequality: for PSD `P, Q` on `ℂ^d`,
    `Re Tr((P - Q)^2) ≤ ‖P^2 - Q^2‖_1`. -/
theorem powers_stormer {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ((P - Q) * (P - Q)).trace.re ≤ traceNorm (P * P - Q * Q) := by
  have hD : (P - Q).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  let S := sgnUnitary hD
  have hS_mem : S ∈ Matrix.unitaryGroup (Fin d) ℂ := sgnUnitary_mem_unitaryGroup hD
  have h1 : (S * (P * P - Q * Q)).trace.re ≤ traceNorm (P * P - Q * Q) :=
    re_trace_unitary_mul_le_traceNorm hS_mem (P * P - Q * Q)
  have halg : (2 : ℂ) • (P * P - Q * Q) = (P - Q) * (P + Q) + (P + Q) * (P - Q) := by
    rw [two_smul]
    noncomm_ring
  have htr_eq : (S * (P * P - Q * Q)).trace = (absMat hD * (P + Q)).trace := by
    have h2 : (2 : ℂ) * (S * (P * P - Q * Q)).trace = (2 : ℂ) * (absMat hD * (P + Q)).trace := by
      calc (2 : ℂ) * (S * (P * P - Q * Q)).trace
          = (S * ((2 : ℂ) • (P * P - Q * Q))).trace := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = (S * ((P - Q) * (P + Q) + (P + Q) * (P - Q))).trace := by rw [halg]
        _ = (S * (P - Q) * (P + Q)).trace + (S * (P + Q) * (P - Q)).trace := by
            rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (absMat hD * (P + Q)).trace + ((P + Q) * ((P - Q) * S)).trace := by
            rw [sgnUnitary_mul_self_eq_absMat hD, Matrix.mul_assoc S (P + Q) (P - Q),
              Matrix.trace_mul_comm S ((P + Q) * (P - Q)), Matrix.mul_assoc]
        _ = (absMat hD * (P + Q)).trace + ((P + Q) * absMat hD).trace := by
            rw [self_mul_sgnUnitary_eq_absMat hD]
        _ = (2 : ℂ) * (absMat hD * (P + Q)).trace := by
            rw [Matrix.trace_mul_comm (P + Q) (absMat hD), two_mul]
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  -- Expand in the eigenbasis of `P - Q`
  let U : Matrix (Fin d) (Fin d) ℂ := hD.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := spectral_unitary_mul_left hD
  have hdiag_diff : Uᴴ * (P - Q) * U = Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
    have hspec := spectral_decomp hD
    calc Uᴴ * (P - Q) * U
        = Uᴴ * (U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ) * U := by
          conv_lhs => rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have htr_abs : (absMat hD * (P + Q)).trace.re =
      ∑ i : Fin d, |hD.eigenvalues i| * ((Uᴴ * P * U) i i + (Uᴴ * Q * U) i i).re := by
    have htr1 : (absMat hD * (P + Q)).trace =
        (Matrix.diagonal (fun i => ((|hD.eigenvalues i| : ℝ) : ℂ)) * (Uᴴ * (P + Q) * U)).trace := by
      unfold absMat
      calc (U * Matrix.diagonal (fun i => ((|hD.eigenvalues i| : ℝ) : ℂ)) * Uᴴ * (P + Q)).trace
          = ((U * Matrix.diagonal (fun i => ((|hD.eigenvalues i| : ℝ) : ℂ))) * (Uᴴ * (P + Q))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (P + Q) * (U * Matrix.diagonal (fun i => ((|hD.eigenvalues i| : ℝ) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * (P + Q) * U) * Matrix.diagonal (fun i => ((|hD.eigenvalues i| : ℝ) : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => ((|hD.eigenvalues i| : ℝ) : ℂ)) * (Uᴴ * (P + Q) * U)).trace :=
            Matrix.trace_mul_comm _ _
    rw [htr1, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [← mul_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr_sq : ((P - Q) * (P - Q)).trace.re = ∑ i : Fin d, (hD.eigenvalues i) ^ 2 := by
    have hspec := spectral_decomp hD
    have hsq : ((P - Q) * (P - Q)).trace =
        (Matrix.diagonal (fun i => ((hD.eigenvalues i : ℂ) * (hD.eigenvalues i : ℂ)))).trace := by
      have h1 : (P - Q) * (P - Q) =
          U * Matrix.diagonal (fun i => ((hD.eigenvalues i : ℂ) * (hD.eigenvalues i : ℂ))) * Uᴴ := by
        conv_lhs => rw [hspec]
        exact conj_diag_mul_conj_diag hU1 _ _
      rw [h1, trace_conj_unitary U hU1]
    rw [hsq, Matrix.trace_diagonal]
    simp [sq]
  have hP' : (Uᴴ * P * U).PosSemidef := hP.conjTranspose_mul_mul_same U
  have hQ' : (Uᴴ * Q * U).PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hle : ∑ i : Fin d, (hD.eigenvalues i) ^ 2 ≤
      ∑ i : Fin d, |hD.eigenvalues i| * ((Uᴴ * P * U) i i + (Uᴴ * Q * U) i i).re := by
    apply Finset.sum_le_sum; intro i _
    have hp : 0 ≤ ((Uᴴ * P * U) i i).re := diag_re_nonneg_of_posSemidef hP' i
    have hq : 0 ≤ ((Uᴴ * Q * U) i i).re := diag_re_nonneg_of_posSemidef hQ' i
    have hdiff_i : ((Uᴴ * P * U) i i).re - ((Uᴴ * Q * U) i i).re = hD.eigenvalues i := by
      have h := congrFun (congrFun hdiag_diff i) i
      have h' := congrArg Complex.re h
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Complex.sub_re, Complex.ofReal_re] at h'
      exact h'
    have habs : |hD.eigenvalues i| ≤ ((Uᴴ * P * U) i i + (Uᴴ * Q * U) i i).re := by
      rw [Complex.add_re, ← hdiff_i]
      rw [abs_le]
      constructor <;> linarith
    calc (hD.eigenvalues i) ^ 2 = |hD.eigenvalues i| * |hD.eigenvalues i| := by
          rw [← sq_abs, sq]
      _ ≤ |hD.eigenvalues i| * ((Uᴴ * P * U) i i + (Uᴴ * Q * U) i i).re :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  calc ((P - Q) * (P - Q)).trace.re
      = ∑ i : Fin d, (hD.eigenvalues i) ^ 2 := htr_sq
    _ ≤ ∑ i : Fin d, |hD.eigenvalues i| * ((Uᴴ * P * U) i i + (Uᴴ * Q * U) i i).re := hle
    _ = (absMat hD * (P + Q)).trace.re := htr_abs.symm
    _ = (S * (P * P - Q * Q)).trace.re := by rw [htr_eq]
    _ ≤ traceNorm (P * P - Q * Q) := h1

section Lemma1

variable {d m : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} {A : Fin m → Matrix (Fin d) (Fin d) ℂ}

lemma sum_sq_of_pairwise_ortho (h_ortho : ∀ i j : Fin m, i ≠ j → A i * A j = 0) :
    (∑ i : Fin m, A i) * (∑ i : Fin m, A i) = ∑ i : Fin m, A i * A i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · intro j _ hji; exact h_ortho i j hji.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma dB_eq_sum (h_ortho : ∀ i j : Fin m, i ≠ j → A i * A j = 0) :
    let B := ∑ i : Fin m, A i
    let R := H - B
    (R * B).trace.re = ∑ i : Fin m, ((H - A i) * A i).trace.re := by
  intro B R
  have h1 : R * B = ∑ i : Fin m, (H - A i) * A i := by
    calc (H - B) * B = H * B - B * B := Matrix.sub_mul H B B
      _ = (∑ i : Fin m, H * A i) - (∑ i : Fin m, A i * A i) := by
          rw [Finset.mul_sum, sum_sq_of_pairwise_ortho h_ortho]
      _ = ∑ i : Fin m, (H * A i - A i * A i) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i : Fin m, (H - A i) * A i := by
          apply Finset.sum_congr rfl; intro i _; rw [Matrix.sub_mul]
  rw [h1, Matrix.trace_sum, Complex.re_sum]

lemma dB_nonneg (hA_pos : ∀ i, (A i).PosSemidef) (hA_le : ∀ i, (H - A i).PosSemidef)
    (h_ortho : ∀ i j : Fin m, i ≠ j → A i * A j = 0) :
    let B := ∑ i : Fin m, A i
    0 ≤ ((H - B) * B).trace.re := by
  intro B
  rw [dB_eq_sum h_ortho]
  exact Finset.sum_nonneg fun i _ => trace_mul_re_nonneg_of_posSemidef (hA_le i) (hA_pos i)

/-- Lemma 1, equation (3): `‖R B‖_1 ≤ √(d_B * ‖B‖_2)`. -/
theorem lemma_indef_rb_norm
    (hH : H.PosSemidef) (hH2 : (H * H).trace.re = 1)
    (hA_pos : ∀ i, (A i).PosSemidef) (hA_le : ∀ i, (H - A i).PosSemidef)
    (h_ortho : ∀ i j : Fin m, i ≠ j → A i * A j = 0) :
    let B := ∑ i : Fin m, A i
    let R := H - B
    let dB := (R * B).trace.re
    traceNorm (R * B) ≤ Real.sqrt (dB * hsNorm B) := by
  intro B R dB
  have hB_pos : B.PosSemidef := posSemidef_sum Finset.univ A (fun i _ => hA_pos i)
  apply traceNorm_le_of_unitary_bound
  intro U hU
  have hRB : R * B = ∑ i : Fin m, (H - A i) * A i := by
    calc (H - B) * B = H * B - B * B := Matrix.sub_mul H B B
      _ = (∑ i : Fin m, H * A i) - (∑ i : Fin m, A i * A i) := by
          rw [Finset.mul_sum, sum_sq_of_pairwise_ortho h_ortho]
      _ = ∑ i : Fin m, (H * A i - A i * A i) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i : Fin m, (H - A i) * A i := by
          apply Finset.sum_congr rfl; intro i _; rw [Matrix.sub_mul]
  let X : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i =>
    psdSqrt (hA_le i) * Uᴴ * psdSqrt (hA_pos i)
  let Y : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i =>
    psdSqrt (hA_le i) * psdSqrt (hA_pos i)
  have htr_split : (U * (R * B)).trace = ∑ i : Fin m, ((X i)ᴴ * Y i).trace := by
    rw [hRB, Finset.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro i _
    have hX : (X i)ᴴ = psdSqrt (hA_pos i) * U * psdSqrt (hA_le i) := by
      simp only [X, Matrix.conjTranspose_mul, (psdSqrt_isHermitian _).eq,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hX]
    calc (U * ((H - A i) * A i)).trace
        = (U * ((psdSqrt (hA_le i) * psdSqrt (hA_le i)) *
            (psdSqrt (hA_pos i) * psdSqrt (hA_pos i)))).trace := by
          rw [psdSqrt_mul_self (hA_le i), psdSqrt_mul_self (hA_pos i)]
      _ = (psdSqrt (hA_pos i) * U * psdSqrt (hA_le i) *
            (psdSqrt (hA_le i) * psdSqrt (hA_pos i))).trace := by
          have hassoc : U * (psdSqrt (hA_le i) * psdSqrt (hA_le i) *
              (psdSqrt (hA_pos i) * psdSqrt (hA_pos i))) =
              (U * psdSqrt (hA_le i) * (psdSqrt (hA_le i) * psdSqrt (hA_pos i))) *
                psdSqrt (hA_pos i) := by simp only [Matrix.mul_assoc]
          rw [hassoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (psdSqrt (hA_pos i) * U * psdSqrt (hA_le i) * Y i).trace := rfl
  rw [htr_split]
  have hcs := norm_sum_trace_conjTranspose_mul_le Finset.univ X Y
  have hsumY : ∑ i : Fin m, ((Y i)ᴴ * Y i).trace.re = dB := by
    rw [show dB = ∑ i : Fin m, ((H - A i) * A i).trace.re from dB_eq_sum h_ortho]
    apply Finset.sum_congr rfl; intro i _
    have hY : ((Y i)ᴴ * Y i).trace = ((H - A i) * A i).trace := by
      simp only [Y, Matrix.conjTranspose_mul, (psdSqrt_isHermitian _).eq]
      calc (psdSqrt (hA_pos i) * psdSqrt (hA_le i) * (psdSqrt (hA_le i) * psdSqrt (hA_pos i))).trace
          = (psdSqrt (hA_pos i) * (psdSqrt (hA_le i) * psdSqrt (hA_le i)) * psdSqrt (hA_pos i)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (psdSqrt (hA_pos i) * (H - A i) * psdSqrt (hA_pos i)).trace := by
            rw [psdSqrt_mul_self (hA_le i)]
        _ = ((H - A i) * (psdSqrt (hA_pos i) * psdSqrt (hA_pos i))).trace := by
            rw [Matrix.trace_mul_comm (psdSqrt (hA_pos i) * (H - A i)) (psdSqrt (hA_pos i)),
              ← Matrix.mul_assoc, Matrix.trace_mul_comm (psdSqrt (hA_pos i) * psdSqrt (hA_pos i)) (H - A i)]
        _ = ((H - A i) * A i).trace := by rw [psdSqrt_mul_self (hA_pos i)]
    rw [hY]
  have hsumX : ∑ i : Fin m, ((X i)ᴴ * X i).trace.re ≤ hsNorm B := by
    have hterm : ∀ i : Fin m, ((X i)ᴴ * X i).trace.re = (A i * (U * (H - A i) * Uᴴ)).trace.re := by
      intro i
      have h1 : ((X i)ᴴ * X i).trace = (A i * (U * (H - A i) * Uᴴ)).trace := by
        simp only [X, Matrix.conjTranspose_mul, (psdSqrt_isHermitian _).eq,
          Matrix.conjTranspose_conjTranspose]
        calc (psdSqrt (hA_pos i) * (U * psdSqrt (hA_le i)) * (psdSqrt (hA_le i) * Uᴴ * psdSqrt (hA_pos i))).trace
            = (psdSqrt (hA_pos i) * (U * (psdSqrt (hA_le i) * psdSqrt (hA_le i)) * Uᴴ) * psdSqrt (hA_pos i)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (psdSqrt (hA_pos i) * (U * (H - A i) * Uᴴ) * psdSqrt (hA_pos i)).trace := by
              rw [psdSqrt_mul_self (hA_le i)]
          _ = ((psdSqrt (hA_pos i) * psdSqrt (hA_pos i)) * (U * (H - A i) * Uᴴ)).trace := by
              rw [Matrix.trace_mul_comm (psdSqrt (hA_pos i) * (U * (H - A i) * Uᴴ)) (psdSqrt (hA_pos i))]
              simp only [Matrix.mul_assoc]
          _ = (A i * (U * (H - A i) * Uᴴ)).trace := by rw [psdSqrt_mul_self (hA_pos i)]
      rw [h1]
    have hle_i : ∀ i : Fin m, (A i * (U * (H - A i) * Uᴴ)).trace.re ≤ (A i * (U * H * Uᴴ)).trace.re := by
      intro i
      apply trace_mul_le_of_le (hA_pos i)
      have hdiff : U * H * Uᴴ - U * (H - A i) * Uᴴ = U * A i * Uᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, sub_sub_cancel]
      rw [hdiff]
      exact (hA_pos i).mul_mul_conjTranspose_same U
    calc ∑ i : Fin m, ((X i)ᴴ * X i).trace.re
        = ∑ i : Fin m, (A i * (U * (H - A i) * Uᴴ)).trace.re :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ ≤ ∑ i : Fin m, (A i * (U * H * Uᴴ)).trace.re :=
          Finset.sum_le_sum (fun i _ => hle_i i)
      _ = (B * (U * H * Uᴴ)).trace.re := by
          rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
      _ ≤ ‖(B * (U * H * Uᴴ)).trace‖ := Complex.re_le_norm _
      _ ≤ hsNorm B * hsNorm (U * H * Uᴴ) := norm_trace_mul_le_hsNorm B (U * H * Uᴴ)
      _ = hsNorm B * hsNorm H := by rw [hsNorm_unitary_conj hU H]
      _ = hsNorm B * 1 := by
          congr 1
          unfold hsNorm
          rw [hH.isHermitian.eq, hH2, Real.sqrt_one]
      _ = hsNorm B := mul_one _
  have hdB_nn : 0 ≤ dB := dB_nonneg hA_pos hA_le h_ortho
  calc ‖∑ i : Fin m, ((X i)ᴴ * Y i).trace‖
      ≤ Real.sqrt (∑ i : Fin m, ((X i)ᴴ * X i).trace.re) *
          Real.sqrt (∑ i : Fin m, ((Y i)ᴴ * Y i).trace.re) := hcs
    _ = Real.sqrt (∑ i : Fin m, ((X i)ᴴ * X i).trace.re) * Real.sqrt dB := by rw [hsumY]
    _ ≤ Real.sqrt (hsNorm B) * Real.sqrt dB := by
        gcongr
    _ = Real.sqrt (dB * hsNorm B) := by
        rw [mul_comm, ← Real.sqrt_mul hdB_nn]

/-- Lemma 1, equation (4): `‖Y(B)‖_1 ≥ 1 - 2 d_B - 2 ‖R B‖_1`, where `Y(B) = H^2 - H B - B H`. -/
theorem lemma_indef_y_lower
    (hH : H.PosSemidef) (hH2 : (H * H).trace.re = 1)
    (hA_pos : ∀ i, (A i).PosSemidef) :
    let B := ∑ i : Fin m, A i
    let R := H - B
    let dB := (R * B).trace.re
    let YB := H * H - H * B - B * H
    1 - 2 * dB - 2 * traceNorm (R * B) ≤ traceNorm YB := by
  intro B R dB YB
  have hB_pos : B.PosSemidef := posSemidef_sum Finset.univ A (fun i _ => hA_pos i)
  have hR_herm : R.IsHermitian := hH.isHermitian.sub hB_pos.isHermitian
  have hYB_eq : YB = R * R - B * B := by
    change H * H - H * B - B * H = (H - B) * (H - B) - B * B
    noncomm_ring
  have hps := powers_stormer (absMat_posSemidef hR_herm) hB_pos
  rw [absMat_mul_self hR_herm, ← hYB_eq] at hps
  have htr_RB_eq : (B * R).trace.re = dB := by
    rw [Matrix.trace_mul_comm B R]
  have htr_R2_B2 : (R * R).trace.re + (B * B).trace.re = 1 - 2 * dB := by
    have h1 : H * H = (R + B) * (R + B) := by
      have : R + B = H := sub_add_cancel H B
      rw [this]
    have h2 : (H * H).trace.re =
        (R * R).trace.re + (R * B).trace.re + (B * R).trace.re + (B * B).trace.re := by
      have hexp : H * H = R * R + R * B + B * R + B * B := by
        rw [h1]; noncomm_ring
      rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Complex.add_re, Complex.add_re, Complex.add_re]
    linarith [hH2, htr_RB_eq]
  have htr_expand : ((absMat hR_herm - B) * (absMat hR_herm - B)).trace.re =
      1 - 2 * dB - 2 * (absMat hR_herm * B).trace.re := by
    have hexp : (absMat hR_herm - B) * (absMat hR_herm - B) =
        R * R - absMat hR_herm * B - B * absMat hR_herm + B * B := by
      calc (absMat hR_herm - B) * (absMat hR_herm - B)
          = absMat hR_herm * absMat hR_herm - absMat hR_herm * B - B * absMat hR_herm + B * B := by
            noncomm_ring
        _ = R * R - absMat hR_herm * B - B * absMat hR_herm + B * B := by
            rw [absMat_mul_self hR_herm]
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, Complex.sub_re,
      Matrix.trace_mul_comm B (absMat hR_herm)]
    linarith
  have htr_absB : (absMat hR_herm * B).trace.re ≤ traceNorm (R * B) := by
    rw [← sgnUnitary_mul_self_eq_absMat hR_herm, Matrix.mul_assoc]
    exact re_trace_unitary_mul_le_traceNorm (sgnUnitary_mem_unitaryGroup hR_herm) (R * B)
  linarith

/-- Lemma 1, equation (5): `‖H^2 - (H B + B H)/2‖_1 ≤ 1 - Re Tr(H B) - d_B + ‖R B‖_1`. -/
theorem lemma_indef_avg_upper
    (hH : H.PosSemidef) (hH2 : (H * H).trace.re = 1)
    (hA_pos : ∀ i, (A i).PosSemidef) :
    let B := ∑ i : Fin m, A i
    let R := H - B
    let dB := (R * B).trace.re
    traceNorm (H * H - ((1 / 2 : ℝ) : ℂ) • (H * B + B * H)) ≤
      1 - (H * B).trace.re - dB + traceNorm (R * B) := by
  intro B R dB
  have hB_pos : B.PosSemidef := posSemidef_sum Finset.univ A (fun i _ => hA_pos i)
  have hR_herm : R.IsHermitian := hH.isHermitian.sub hB_pos.isHermitian
  have hR2_pos : (R * R).PosSemidef := by
    have : R * R = Rᴴ * R := by rw [hR_herm.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self R
  have halg : H * H - ((1 / 2 : ℝ) : ℂ) • (H * B + B * H) =
      R * R + (((1 / 2 : ℝ) : ℂ) • (R * B) + ((1 / 2 : ℝ) : ℂ) • (B * R)) := by
    change H * H - ((1 / 2 : ℝ) : ℂ) • (H * B + B * H) =
      (H - B) * (H - B) + (((1 / 2 : ℝ) : ℂ) • ((H - B) * B) + ((1 / 2 : ℝ) : ℂ) • (B * (H - B)))
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hBR_norm : traceNorm (B * R) = traceNorm (R * B) := by
    have hct : (R * B)ᴴ = B * R := by
      rw [Matrix.conjTranspose_mul, hB_pos.isHermitian.eq, hR_herm.eq]
    rw [← hct, traceNorm_conjTranspose]
  have hR2_tr : (R * R).trace.re = 1 - (H * B).trace.re - dB := by
    have h1 : R * R = H * H - B * H - R * B := by
      change (H - B) * (H - B) = H * H - B * H - (H - B) * B
      noncomm_ring
    rw [h1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B H,
      Complex.sub_re, Complex.sub_re, hH2]
  have htri1 := traceNorm_add_le (R * R) (((1 / 2 : ℝ) : ℂ) • (R * B) + ((1 / 2 : ℝ) : ℂ) • (B * R))
  have htri2 := traceNorm_add_le (((1 / 2 : ℝ) : ℂ) • (R * B)) (((1 / 2 : ℝ) : ℂ) • (B * R))
  have hsm1 := traceNorm_smul_real (1 / 2 : ℝ) (R * B)
  have hsm2 := traceNorm_smul_real (1 / 2 : ℝ) (B * R)
  have hR2_n := traceNorm_eq_trace_of_posSemidef hR2_pos
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [halg]
  linarith

end Lemma1

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
