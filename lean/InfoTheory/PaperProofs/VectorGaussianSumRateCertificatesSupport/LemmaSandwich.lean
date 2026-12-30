import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.MatrixHelpers

/-!
# Lemma 3 (`lem:sandwich`): Gram condition and `d₂ = 1` lens condition

Matches Lemma 3 of `paper/vector-gaussian-sum-rate-certificates/main.tex`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

/-- Horizontal concatenation `[A B]` of two matrices of the same row dimension. -/
def hcatMat {d₁ d₂ : ℕ} (A B : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin d₁) (Fin d₂ ⊕ Fin d₂) ℝ :=
  fun i j => Sum.elim (A i) (B i) j

/-- Lemma 3(a) (`lem:sandwich`): If `Y ∈ 𝒱`, `W = Y - C`, and there exists `0 ≺ K ≺ I` with
`[C W]ᵀ [C W] ≺ diag(K, I - K)`, then a dual certificate `(M', G)` satisfying (3) exists
in normalized coordinates. -/
theorem exists_dualCert_of_gram_lt {d₁ d₂ : ℕ} (nk : NormalizedKKT d₁ d₂)
    {Y : Matrix (Fin d₁) (Fin d₂) ℝ} (hY : Y ∈ nk.VSet)
    {K : Matrix (Fin d₂) (Fin d₂) ℝ} (hK : K.PosDef) (h1K : (1 - K).PosDef)
    (hGram : (blockDiag K (1 - K) -
      (hcatMat nk.C (Y - nk.C))ᵀ * hcatMat nk.C (Y - nk.C)).PosDef) :
    ∃ M' G, IsDualCert nk.E nk.L nk.M M' G := by
  set W := Y - nk.C
  set X : Matrix (Fin d₁) (Fin d₂ ⊕ Fin d₂) ℝ := hcatMat nk.C W
  set Δ : Matrix (Fin d₂ ⊕ Fin d₂) (Fin d₂ ⊕ Fin d₂) ℝ := blockDiag K (1 - K)
  have hΔ : Δ.PosDef := blockDiag_posDef_iff.mpr ⟨hK, h1K⟩
  have hΔinv_sym : Δ⁻¹ᵀ = Δ⁻¹ := posDef_isSymm (posDef_inv hΔ)
  -- Step 1: Direct quadratic-form identity yields I - X Δ⁻¹ Xᵀ ≻ 0:
  -- For any x, letting y = Δ⁻¹ Xᵀ x, xᵀ (I - X Δ⁻¹ Xᵀ) x = ‖x - X y‖² + yᵀ (Δ - Xᵀ X) y > 0!
  have hSchur2 : (1 - X * Δ⁻¹ * Xᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · have ht : (1 - X * Δ⁻¹ * Xᵀ)ᵀ = 1 - X * Δ⁻¹ * Xᵀ := by
        simp [Matrix.transpose_sub, Matrix.transpose_mul, hΔinv_sym, Matrix.mul_assoc]
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using ht
    · set y : Fin d₂ ⊕ Fin d₂ → ℝ := Δ⁻¹ *ᵥ (Xᵀ *ᵥ x)
      have hΔy : Δ *ᵥ y = Xᵀ *ᵥ x := by
        simp only [y, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, posDef_mul_inv_cancel hΔ, Matrix.one_mul]
      have hxXy : x ⬝ᵥ (X *ᵥ y) = y ⬝ᵥ (Δ *ᵥ y) := by
        calc x ⬝ᵥ (X *ᵥ y) = (Xᵀ *ᵥ x) ⬝ᵥ y := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = (Δ *ᵥ y) ⬝ᵥ y := by rw [← hΔy]
          _ = y ⬝ᵥ (Δ *ᵥ y) := dotProduct_comm _ _
      have hyXtXy : y ⬝ᵥ ((Xᵀ * X) *ᵥ y) = (X *ᵥ y) ⬝ᵥ (X *ᵥ y) := by
        calc y ⬝ᵥ ((Xᵀ * X) *ᵥ y) = y ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ y)) := by rw [← Matrix.mulVec_mulVec]
          _ = (X *ᵥ y) ⬝ᵥ (X *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      have hident : x ⬝ᵥ ((1 - X * Δ⁻¹ * Xᵀ) *ᵥ x) =
          (x - X *ᵥ y) ⬝ᵥ (x - X *ᵥ y) + y ⬝ᵥ ((Δ - Xᵀ * X) *ᵥ y) := by
        have h1 : x ⬝ᵥ ((1 - X * Δ⁻¹ * Xᵀ) *ᵥ x) = x ⬝ᵥ x - y ⬝ᵥ (Δ *ᵥ y) := by
          simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
          have h2 : (X * Δ⁻¹ * Xᵀ) *ᵥ x = X *ᵥ y := by
            simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [h2, hxXy]
        have h2 : (x - X *ᵥ y) ⬝ᵥ (x - X *ᵥ y) =
            x ⬝ᵥ x - 2 * (y ⬝ᵥ (Δ *ᵥ y)) + (X *ᵥ y) ⬝ᵥ (X *ᵥ y) := by
          simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (X *ᵥ y) x, hxXy]
          ring
        have h3 : y ⬝ᵥ ((Δ - Xᵀ * X) *ᵥ y) = y ⬝ᵥ (Δ *ᵥ y) - (X *ᵥ y) ⬝ᵥ (X *ᵥ y) := by
          simp only [Matrix.sub_mulVec, dotProduct_sub, hyXtXy]
        linarith
      simp only [star_trivial, hident]
      by_cases hy0 : y = 0
      · rw [hy0, Matrix.mulVec_zero, sub_zero, zero_dotProduct, add_zero]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        calc 0 < x i * x i := mul_self_pos.mpr hi
          _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
          _ = x ⬝ᵥ x := rfl
      · have hpos1 : 0 ≤ (x - X *ᵥ y) ⬝ᵥ (x - X *ᵥ y) :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have hpos2 : 0 < y ⬝ᵥ ((Δ - Xᵀ * X) *ᵥ y) := by
          simpa using hGram.dotProduct_mulVec_pos hy0
        linarith
  have hXΔX : X * Δ⁻¹ * Xᵀ = nk.C * K⁻¹ * nk.Cᵀ + W * (1 - K)⁻¹ * Wᵀ := by
    rw [show Δ⁻¹ = blockDiag K⁻¹ (1 - K)⁻¹ from blockDiag_inv_of_posDef hK h1K]
    ext i j
    simp only [X, hcatMat, blockDiag, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
  rw [hXΔX] at hSchur2
  -- Step 2: Pick η > 0 small enough that I - C K⁻¹ Cᵀ - η I - W (I - K)⁻¹ Wᵀ ≻ 0
  have hη_exists : ∃ η : ℝ, 0 < η ∧
      (1 - nk.C * K⁻¹ * nk.Cᵀ - η • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) - W * (1 - K)⁻¹ * Wᵀ).PosDef := by
    by_cases hd₁ : d₁ = 0
    · subst hd₁
      refine ⟨1, one_pos, ?_⟩
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => (hx (Subsingleton.elim x 0)).elim⟩
      ext i j; exact Fin.elim0 i
    · have hne : (Finset.univ : Finset (Fin d₁)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd₁⟩, Finset.mem_univ _⟩
      set M0 := 1 - (nk.C * K⁻¹ * nk.Cᵀ + W * (1 - K)⁻¹ * Wᵀ)
      have hM0 : M0.PosDef := hSchur2
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hM0.isHermitian.eigenvalues hne
      set lam := hM0.isHermitian.eigenvalues i₀
      have hlam_pos : 0 < lam := hM0.eigenvalues_pos i₀
      refine ⟨lam / 2, half_pos hlam_pos, ?_⟩
      have hsub : 1 - nk.C * K⁻¹ * nk.Cᵀ - (lam / 2) • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) -
          W * (1 - K)⁻¹ * Wᵀ = M0 - (lam / 2) • 1 := by
        simp only [M0]; abel
      rw [hsub, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hM0.isHermitian.sub ((posDef_smul_one (half_pos hlam_pos)).isHermitian), ?_⟩
      intro x hx
      set U : Matrix (Fin d₁) (Fin d₁) ℝ := (hM0.isHermitian.eigenvectorUnitary : Matrix (Fin d₁) (Fin d₁) ℝ)
      set y := Uᵀ *ᵥ x
      have hUU : U * Uᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hM0.isHermitian.eigenvectorUnitary
      have hy_sq : y ⬝ᵥ y = x ⬝ᵥ x := by
        calc y ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := rfl
          _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
                dotProduct_comm, Matrix.mulVec_mulVec]
          _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
      have hM0_spec : M0 = U * Matrix.diagonal hM0.isHermitian.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hM0.isHermitian.spectral_theorem
      have hquad : x ⬝ᵥ (M0 *ᵥ x) = ∑ i, hM0.isHermitian.eigenvalues i * (y i * y i) := by
        calc x ⬝ᵥ (M0 *ᵥ x)
            = x ⬝ᵥ ((U * Matrix.diagonal hM0.isHermitian.eigenvalues * Uᵀ) *ᵥ x) := by
              conv_lhs => rw [hM0_spec]
          _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal hM0.isHermitian.eigenvalues *ᵥ y)) := by
              simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = y ⬝ᵥ (Matrix.diagonal hM0.isHermitian.eigenvalues *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = ∑ i, hM0.isHermitian.eigenvalues i * (y i * y i) := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ => by ring
      have hxx_pos : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        calc 0 < x i * x i := mul_self_pos.mpr hi
          _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
          _ = x ⬝ᵥ x := rfl
      have hge : lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M0 *ᵥ x) := by
        rw [hquad, ← hy_sq]
        calc lam * (y ⬝ᵥ y) = ∑ i, lam * (y i * y i) := by rw [dotProduct, Finset.mul_sum]
          _ ≤ ∑ i, hM0.isHermitian.eigenvalues i * (y i * y i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (mul_self_nonneg (y i))
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      nlinarith
  obtain ⟨η, hη_pos, hG1_schur⟩ := hη_exists
  -- Step 3: Define F, G = E - F, M' = Q(Y) - E L E
  set F := Matrix.fromBlocks (nk.C * K⁻¹ * nk.Cᵀ + η • 1) nk.C nk.Cᵀ K
  set G := nk.E - F
  set M' := normQ Y - nk.E * nk.L * nk.E
  have hG_eq : G = blockDiag (1 - nk.C * K⁻¹ * nk.Cᵀ - η • 1) (1 - K) := by
    ext i j; cases i <;> cases j <;> simp [G, F, NormalizedKKT.E, normE, blockDiag, sub_add_eq_sub_sub]
  -- Check all 6 conditions of IsDualCert
  have hM'_eq : M' = Matrix.fromBlocks nk.M₁ (Y - nk.c1) (Y - nk.c1)ᵀ nk.M₂ := by
    have hELE : nk.E * nk.L * nk.E = Matrix.fromBlocks
        (nk.L₁ + nk.C * nk.L₂ * nk.Cᵀ) nk.c1 nk.c1ᵀ (nk.L₂ + nk.Cᵀ * nk.L₁ * nk.C) := by
      have hL1t : nk.L₁ᵀ = nk.L₁ := posSemidef_isSymm nk.hL₁
      have hL2t : nk.L₂ᵀ = nk.L₂ := posSemidef_isSymm nk.hL₂
      simp only [NormalizedKKT.E, normE, NormalizedKKT.L, blockDiag, Matrix.fromBlocks_multiply,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
        NormalizedKKT.c1, Matrix.transpose_add, Matrix.transpose_mul, hL1t, hL2t]
      congr 1
      exact add_comm _ _
    rw [show M' = normQ Y - nk.E * nk.L * nk.E from rfl, hELE]
    ext i j; cases i <;> cases j <;>
      simp [normQ, NormalizedKKT.M₁, NormalizedKKT.M₂, sub_sub]
  have hM'_psd : M'.PosSemidef := by
    rw [hM'_eq]; exact hY
  have hbd_M' : bd M' = nk.M := by
    rw [hM'_eq]; ext i j; cases i <;> cases j <;> simp [bd, blockDiag, NormalizedKKT.M]
  have hG_bd : IsBlockDiag G := by
    rw [hG_eq]; exact isBlockDiag_blockDiag _ _
  have hG1_pd : (1 - nk.C * K⁻¹ * nk.Cᵀ - η • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)).PosDef := by
    have hWterm : (W * (1 - K)⁻¹ * Wᵀ).PosSemidef :=
      posSemidef_congr (posDef_inv h1K).posSemidef W
    have hsum := posDef_add_posSemidef hG1_schur hWterm
    simpa [sub_add_cancel] using hsum
  have hG_pd : G.PosDef := by
    rw [hG_eq]; exact blockDiag_posDef_iff.mpr ⟨hG1_pd, h1K⟩
  have hEG_pd : (nk.E - G).PosDef := by
    have hEG : nk.E - G = F := by simp [G]
    rw [hEG, posDef_fromBlocks₂₂_iff hK]
    simpa [add_sub_cancel_left] using posDef_smul_one (n := Fin d₁) hη_pos
  have hCert_psd : (nk.E * nk.L * nk.E + M' - nk.E + G).PosSemidef := by
    have hQF : nk.E * nk.L * nk.E + M' - nk.E + G =
        Matrix.fromBlocks (1 - nk.C * K⁻¹ * nk.Cᵀ - η • 1) W Wᵀ (1 - K) := by
      have h1 : nk.E * nk.L * nk.E + M' - nk.E + G = normQ Y - F := by
        simp only [M', G]; abel
      rw [h1]
      ext i j; cases i <;> cases j <;>
        simp [normQ, F, W, sub_add_eq_sub_sub]
    rw [hQF]
    exact ((posDef_fromBlocks₂₂_iff h1K).mpr hG1_schur).posSemidef
  exact ⟨M', G, hM'_psd, hbd_M', hG_bd, hG_pd, hEG_pd, hCert_psd⟩

/-- Lemma 3(b) (`lem:sandwich`): When `d₂ = 1`, if `‖Y‖ < 1` and `‖Y - 2C‖ < 1`, then the
Gram hypothesis of Lemma 3(a) holds (and hence a dual certificate exists). -/
theorem exists_gram_lt_of_lens {d₁ : ℕ} (nk : NormalizedKKT d₁ 1)
    {Y : Matrix (Fin d₁) (Fin 1) ℝ}
    (hY1 : vecNorm (fun i => Y i 0) < 1)
    (hY2 : vecNorm (fun i => Y i 0 - 2 * nk.C i 0) < 1) :
    ∃ K : Matrix (Fin 1) (Fin 1) ℝ,
      K.PosDef ∧ (1 - K).PosDef ∧
      (blockDiag K (1 - K) -
        (hcatMat nk.C (Y - nk.C))ᵀ * hcatMat nk.C (Y - nk.C)).PosDef := by
  set c : Fin d₁ → ℝ := fun i => nk.C i 0
  set y : Fin d₁ → ℝ := fun i => Y i 0
  set w : Fin d₁ → ℝ := fun i => y i - c i
  have hY1_sq : y ⬝ᵥ y < 1 := by
    have := Real.sqrt_lt' one_pos |>.mp hY1
    simpa using this
  have hY2_sq : (fun i => y i - 2 * c i) ⬝ᵥ (fun i => y i - 2 * c i) < 1 := by
    have := Real.sqrt_lt' one_pos |>.mp hY2
    simpa using this
  set s := c ⬝ᵥ c
  set w2 := w ⬝ᵥ w
  set cw := c ⬝ᵥ w
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)
  have hw2_nn : 0 ≤ w2 := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hplus : s + w2 + 2 * cw < 1 := by
    have : y ⬝ᵥ y = s + w2 + 2 * cw := by
      simp only [s, w2, cw, w, dotProduct]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    linarith
  have hminus : s + w2 - 2 * cw < 1 := by
    have : (fun i => y i - 2 * c i) ⬝ᵥ (fun i => y i - 2 * c i) = s + w2 - 2 * cw := by
      simp only [s, w2, cw, w, dotProduct]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    linarith
  set q := (1 - s - w2) / 2
  have hq_pos : 0 < q := by simp only [q]; linarith
  have hq_gt_pos : cw < q := by simp only [q]; linarith
  have hq_gt_neg : -cw < q := by simp only [q]; linarith
  set k := s + q
  have hk_pos : 0 < k := by linarith
  have h1k_pos : 0 < 1 - k := by
    have : 1 - k = w2 + q := by simp only [k, q]; ring
    linarith
  set K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => k)
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [K, Matrix.conjTranspose], ?_⟩
    intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro h0; apply hx; ext i; fin_cases i; exact h0
    simp only [K, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
    have : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [K, Matrix.conjTranspose], ?_⟩
    intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro h0; apply hx; ext i; fin_cases i; exact h0
    simp only [K, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.of_apply]
    have : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith
  · -- Check the 2x2 matrix [[q, -cw], [-cw, q]] is PosDef
    set Gmat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      blockDiag K (1 - K) - (hcatMat nk.C (Y - nk.C))ᵀ * hcatMat nk.C (Y - nk.C)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · have ht : Gmatᵀ = Gmat := by
        have hKsym : Kᵀ = K := by ext i j; fin_cases i; fin_cases j; rfl
        have h1Ksym : (1 - K)ᵀ = 1 - K := by rw [Matrix.transpose_sub, Matrix.transpose_one, hKsym]
        have hbd : (blockDiag K (1 - K))ᵀ = blockDiag K (1 - K) := by
          simp [blockDiag, Matrix.fromBlocks_transpose, hKsym, h1Ksym]
        simp [Gmat, Matrix.transpose_sub, hbd, Matrix.transpose_mul, Matrix.transpose_transpose]
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using ht
    · intro x hx
      set a := x (Sum.inl 0)
      set b := x (Sum.inr 0)
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h
        push Not at h
        apply hx; ext i
        cases i with
        | inl i => fin_cases i; exact h.1
        | inr i => fin_cases i; exact h.2
      have hquad : x ⬝ᵥ (Gmat *ᵥ x) = q * (a ^ 2 + b ^ 2) - 2 * cw * a * b := by
        have h11 : Gmat (Sum.inl 0) (Sum.inl 0) = q := by
          simp only [Gmat, Matrix.sub_apply, blockDiag, Matrix.fromBlocks_apply₁₁, K, Matrix.of_apply,
            Matrix.mul_apply, Matrix.transpose_apply, hcatMat, Sum.elim_inl]
          have : ∑ i : Fin d₁, nk.C i 0 * nk.C i 0 = s := rfl
          rw [this]; simp only [k]; ring
        have h22 : Gmat (Sum.inr 0) (Sum.inr 0) = q := by
          simp only [Gmat, Matrix.sub_apply, blockDiag, Matrix.fromBlocks_apply₂₂, K, Matrix.of_apply,
            Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply, hcatMat, Sum.elim_inr]
          have : ∑ i : Fin d₁, (Y i 0 - nk.C i 0) * (Y i 0 - nk.C i 0) = w2 := rfl
          rw [this]; simp only [k, q]; ring
        have h12 : Gmat (Sum.inl 0) (Sum.inr 0) = -cw := by
          simp only [Gmat, Matrix.sub_apply, blockDiag, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            Matrix.mul_apply, Matrix.transpose_apply, hcatMat, Sum.elim_inl, Sum.elim_inr]
          have : ∑ i : Fin d₁, nk.C i 0 * (Y i 0 - nk.C i 0) = cw := rfl
          rw [this]; ring
        have h21 : Gmat (Sum.inr 0) (Sum.inl 0) = -cw := by
          simp only [Gmat, Matrix.sub_apply, blockDiag, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            Matrix.mul_apply, Matrix.transpose_apply, hcatMat, Sum.elim_inl, Sum.elim_inr]
          have : ∑ i : Fin d₁, (Y i 0 - nk.C i 0) * nk.C i 0 = cw := by
            simp only [cw, dotProduct, c, w, y]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [this]; ring
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one]
        rw [h11, h12, h21, h22]
        change a * (q * a + -cw * b) + b * (-cw * a + q * b) = q * (a ^ 2 + b ^ 2) - 2 * cw * a * b
        ring
      simp only [star_trivial, hquad]
      have hsq : q * (a ^ 2 + b ^ 2) - 2 * cw * a * b =
          (q - cw) * (a + b) ^ 2 / 2 + (q + cw) * (a - b) ^ 2 / 2 := by ring
      rw [hsq]
      rcases hab with ha | hb
      · by_cases hsum : a + b = 0
        · have hdiff : a - b ≠ 0 := by intro h; apply ha; linarith
          have h1 : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero hdiff
          nlinarith
        · have h1 : 0 < (a + b) ^ 2 := sq_pos_of_ne_zero hsum
          have h2 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
          nlinarith
      · by_cases hsum : a + b = 0
        · have hdiff : a - b ≠ 0 := by intro h; apply hb; linarith
          have h1 : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero hdiff
          nlinarith
        · have h1 : 0 < (a + b) ^ 2 := sq_pos_of_ne_zero hsum
          have h2 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
          nlinarith

/-- Combined Lemma 3 for `d₂ = 1`: if `Y ∈ 𝒱`, `‖Y‖ < 1`, and `‖Y - 2C‖ < 1`, then a dual
certificate `(M', G)` exists in normalized coordinates. -/
theorem exists_dualCert_of_lens {d₁ : ℕ} (nk : NormalizedKKT d₁ 1)
    {Y : Matrix (Fin d₁) (Fin 1) ℝ} (hY : Y ∈ nk.VSet)
    (hY1 : vecNorm (fun i => Y i 0) < 1)
    (hY2 : vecNorm (fun i => Y i 0 - 2 * nk.C i 0) < 1) :
    ∃ M' G, IsDualCert nk.E nk.L nk.M M' G := by
  obtain ⟨K, hK, h1K, hGram⟩ := exists_gram_lt_of_lens nk hY1 hY2
  exact exists_dualCert_of_gram_lt nk hY hK h1K hGram

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
