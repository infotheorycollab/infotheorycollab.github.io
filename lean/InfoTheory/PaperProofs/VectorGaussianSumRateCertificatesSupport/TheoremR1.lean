import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.MatrixHelpers
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaCube
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.PropCert
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaGauss
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.TheoremVS

/-!
# Theorem 2 (`thm:r1`): Rank-one cross-covariance sum-rate optimality

Matches Theorem 2 of `paper/vector-gaussian-sum-rate-certificates/main.tex`:
If `rank Σ₁₂ ≤ 1` and the Gaussian program (1) has a KKT point `B` with `B₂ ≻ 0` (or `B₁ ≻ 0`),
then `B` is a global minimizer and `R_sum(D₁, D₂) = R_BT(D₁, D₂)`.  This holds for every `D₁ ≻ 0`
whenever `D₂ ≺ Cov(X₂ | X₁) = (A₂₂)⁻¹`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

/-- Matrix has rank at most one (`M = u vᵀ` for some vectors `u, v`). -/
def HasRankLeOne {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) : Prop :=
  ∃ (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ), M = Matrix.vecMulVec u v

lemma hasRankLeOne_mul_left {d₁ d₂ d₃ : ℕ} {M : Matrix (Fin d₂) (Fin d₃) ℝ}
    (A : Matrix (Fin d₁) (Fin d₂) ℝ) (hM : HasRankLeOne M) :
    HasRankLeOne (A * M) := by
  rcases hM with ⟨u, v, rfl⟩
  refine ⟨A *ᵥ u, v, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

lemma hasRankLeOne_mul_right {d₁ d₂ d₃ : ℕ} {M : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hM : HasRankLeOne M) (B : Matrix (Fin d₂) (Fin d₃) ℝ) :
    HasRankLeOne (M * B) := by
  rcases hM with ⟨u, v, rfl⟩
  refine ⟨u, Bᵀ *ᵥ v, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_comm, mul_left_comm]

lemma hasRankLeOne_neg {d₁ d₂ : ℕ} {M : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hM : HasRankLeOne M) : HasRankLeOne (-M) := by
  rcases hM with ⟨u, v, rfl⟩
  refine ⟨-u, v, ?_⟩
  ext i j; simp [Matrix.vecMulVec_apply]

lemma hasRankLeOne_transpose {d₁ d₂ : ℕ} {M : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hM : HasRankLeOne M) : HasRankLeOne Mᵀ := by
  rcases hM with ⟨u, v, rfl⟩
  refine ⟨v, u, ?_⟩
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Block inversion preserves `HasRankLeOne` on the `(1,2)` block for PD matrices. -/
lemma hasRankLeOne_inv_toBlocks₁₂ {d₁ d₂ : ℕ}
    {M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hM : M.PosDef) (hr : HasRankLeOne M.toBlocks₁₂) :
    HasRankLeOne M⁻¹.toBlocks₁₂ := by
  have h1 : M.toBlocks₁₁ * M⁻¹.toBlocks₁₂ + M.toBlocks₁₂ * M⁻¹.toBlocks₂₂ = 0 := by
    have hmul : M * M⁻¹ = 1 := posDef_mul_inv_cancel hM
    ext i j
    have hij := congrFun (congrFun hmul (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₂, Matrix.one_apply] using hij
  have hM11 : M.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hM
  have heq : M⁻¹.toBlocks₁₂ = -(M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ * M⁻¹.toBlocks₂₂) := by
    have h2 : M.toBlocks₁₁ * M⁻¹.toBlocks₁₂ = -(M.toBlocks₁₂ * M⁻¹.toBlocks₂₂) :=
      eq_neg_of_add_eq_zero_left h1
    calc M⁻¹.toBlocks₁₂ = M.toBlocks₁₁⁻¹ * (M.toBlocks₁₁ * M⁻¹.toBlocks₁₂) := by
          rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hM11, Matrix.one_mul]
      _ = M.toBlocks₁₁⁻¹ * -(M.toBlocks₁₂ * M⁻¹.toBlocks₂₂) := by rw [h2]
      _ = -(M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ * M⁻¹.toBlocks₂₂) := by simp [Matrix.mul_assoc]
  rw [heq]
  exact hasRankLeOne_neg (hasRankLeOne_mul_right (hasRankLeOne_mul_left _ hr) _)

/-- Sufficient condition in Theorem 2: if `D₂ ≺ (S⁻¹₂₂)⁻¹ = Cov(X₂ | X₁)`, then every
feasible `B` has `B₂ ≻ 0`. -/
theorem posDef_B2_of_D2_lt_condCov {d₁ d₂ : ℕ}
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hS : S.PosDef) (hD₂ : D₂.PosDef)
    (hD2_lt : ((S⁻¹.toBlocks₂₂)⁻¹ - D₂).PosDef)
    (hB : IsGaussianFeasible S D₁ D₂ B) :
    B.toBlocks₂₂.PosDef := by
  set P := S⁻¹ + B
  have hP : P.PosDef := posDef_add_posSemidef (posDef_inv hS) hB.2.1
  set E := P⁻¹
  have hE : E.PosDef := posDef_inv hP
  have hP11 : P.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hP
  have hP22 : P.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hP
  have hE22 : E.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hE
  -- Schur complement: E₂₂⁻¹ = P₂₂ - P₂₁ P₁₁⁻¹ P₁₂ ≼ P₂₂
  have hPE12 : P.toBlocks₁₁ * E.toBlocks₁₂ + P.toBlocks₁₂ * E.toBlocks₂₂ = 0 := by
    have hmul : P * E = 1 := posDef_mul_inv_cancel hP
    ext i j
    have hij := congrFun (congrFun hmul (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₂, Matrix.one_apply] using hij
  have hPE22 : P.toBlocks₂₁ * E.toBlocks₁₂ + P.toBlocks₂₂ * E.toBlocks₂₂ = 1 := by
    have hmul : P * E = 1 := posDef_mul_inv_cancel hP
    ext i j
    have hij := congrFun (congrFun hmul (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₂, Matrix.one_apply] using hij
  have hE12 : E.toBlocks₁₂ = -(P.toBlocks₁₁⁻¹ * P.toBlocks₁₂ * E.toBlocks₂₂) := by
    have h2 : P.toBlocks₁₁ * E.toBlocks₁₂ = -(P.toBlocks₁₂ * E.toBlocks₂₂) :=
      eq_neg_of_add_eq_zero_left hPE12
    calc E.toBlocks₁₂ = P.toBlocks₁₁⁻¹ * (P.toBlocks₁₁ * E.toBlocks₁₂) := by
          rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hP11, Matrix.one_mul]
      _ = -(P.toBlocks₁₁⁻¹ * P.toBlocks₁₂ * E.toBlocks₂₂) := by rw [h2]; simp [Matrix.mul_assoc]
  have hE22_inv : E.toBlocks₂₂⁻¹ = P.toBlocks₂₂ - P.toBlocks₂₁ * P.toBlocks₁₁⁻¹ * P.toBlocks₁₂ := by
    have hmul : (P.toBlocks₂₂ - P.toBlocks₂₁ * P.toBlocks₁₁⁻¹ * P.toBlocks₁₂) * E.toBlocks₂₂ = 1 := by
      rw [Matrix.sub_mul]
      have h1 : P.toBlocks₂₁ * E.toBlocks₁₂ = -(P.toBlocks₂₁ * P.toBlocks₁₁⁻¹ * P.toBlocks₁₂ * E.toBlocks₂₂) := by
        rw [hE12]; simp [Matrix.mul_assoc]
      rw [h1] at hPE22
      simpa [sub_eq_add_neg, add_comm] using hPE22
    calc E.toBlocks₂₂⁻¹ = 1 * E.toBlocks₂₂⁻¹ := by simp
      _ = ((P.toBlocks₂₂ - P.toBlocks₂₁ * P.toBlocks₁₁⁻¹ * P.toBlocks₁₂) * E.toBlocks₂₂) * E.toBlocks₂₂⁻¹ := by
          rw [hmul]
      _ = P.toBlocks₂₂ - P.toBlocks₂₁ * P.toBlocks₁₁⁻¹ * P.toBlocks₁₂ := by
          rw [Matrix.mul_assoc, posDef_mul_inv_cancel hE22, Matrix.mul_one]
  have hP21 : P.toBlocks₂₁ = P.toBlocks₁₂ᵀ := by
    ext i j
    have := congrFun (congrFun (posDef_isSymm hP) (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using this.symm
  have hP22_ge_E22inv : (P.toBlocks₂₂ - E.toBlocks₂₂⁻¹).PosSemidef := by
    rw [hE22_inv, sub_sub_cancel, hP21]
    exact posSemidef_congr_left (posDef_inv hP11).posSemidef P.toBlocks₁₂
  have hE22inv_ge_D2inv : (E.toBlocks₂₂⁻¹ - D₂⁻¹).PosSemidef :=
    posDef_inv_le_inv_of_le hE22 hD₂ hB.2.2.2
  have hD2inv_gt_A22 : (D₂⁻¹ - S⁻¹.toBlocks₂₂).PosDef := by
    have hA22 : S⁻¹.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ (posDef_inv hS)
    have h1 := posDef_inv_lt_inv_of_lt hD₂ (posDef_inv hA22) hD2_lt
    simpa [posDef_inv_inv hA22] using h1
  have hB2_eq : B.toBlocks₂₂ =
      (P.toBlocks₂₂ - E.toBlocks₂₂⁻¹) + (E.toBlocks₂₂⁻¹ - D₂⁻¹) + (D₂⁻¹ - S⁻¹.toBlocks₂₂) := by
    have hP22_eq : P.toBlocks₂₂ = S⁻¹.toBlocks₂₂ + B.toBlocks₂₂ := by
      ext i j; simp [P, Matrix.toBlocks₂₂]
    rw [hP22_eq]; abel
  rw [hB2_eq]
  exact posSemidef_add_posDef (hP22_ge_E22inv.add hE22inv_ge_D2inv) hD2inv_gt_A22

set_option maxHeartbeats 600000 in
/-- Explicit dual certificate in normalized coordinates when `rank C ≤ 1` and `M₂ = 0`. -/
theorem exists_dualCert_rankOne_normalized {d₁ d₂ : ℕ} (nk : NormalizedKKT d₁ d₂)
    (hr : HasRankLeOne nk.C) (hM2 : nk.M₂ = 0) :
    ∃ M' G, IsDualCert nk.E nk.L nk.M M' G := by
  rcases hr with ⟨u₀, v₀, hC_eq⟩
  -- Case 1: u₀ = 0 or v₀ = 0 (i.e. C = 0)
  by_cases hC0 : u₀ ⬝ᵥ u₀ = 0 ∨ v₀ ⬝ᵥ v₀ = 0
  · have hCz : nk.C = 0 := by
      rw [hC_eq]
      rcases hC0 with hu0 | hv0
      · have : u₀ = 0 := eq_zero_of_dotProduct_self_eq_zero hu0
        ext i j; simp [Matrix.vecMulVec_apply, this]
      · have : v₀ = 0 := eq_zero_of_dotProduct_self_eq_zero hv0
        ext i j; simp [Matrix.vecMulVec_apply, this]
    -- Take M' = nk.M and G = (1/2) • 1
    have hE1 : nk.E = 1 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [NormalizedKKT.E, normE, hCz, Matrix.one_apply]
    have hMpsd : nk.M.PosSemidef := blockDiag_posSemidef_iff.mpr ⟨nk.hM₁, nk.hM₂⟩
    have hELE_M : nk.E * nk.L * nk.E + nk.M = 1 := by
      rw [hE1, Matrix.one_mul, Matrix.mul_one]
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [NormalizedKKT.L, NormalizedKKT.M, NormalizedKKT.M₁, NormalizedKKT.M₂, blockDiag,
          hCz, Matrix.one_apply]
    refine ⟨nk.M, (1 / 2 : ℝ) • 1, hMpsd, (isBlockDiag_blockDiag _ _).bd_eq,
      isBlockDiag_one.smul (1 / 2), posDef_smul_one (by norm_num), ?_, ?_⟩
    · rw [hE1]
      have : (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
      rw [this]; exact posDef_smul_one (by norm_num)
    · rw [hELE_M, hE1, sub_self, zero_add]
      exact (posDef_smul_one (by norm_num)).posSemidef
  · -- Case 2: σ > 0
    push_neg at hC0
    have hu_pos : 0 < u₀ ⬝ᵥ u₀ :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hC0.1)
    have hv_pos : 0 < v₀ ⬝ᵥ v₀ :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hC0.2)
    set nu := Real.sqrt (u₀ ⬝ᵥ u₀)
    set nv := Real.sqrt (v₀ ⬝ᵥ v₀)
    have hnu : 0 < nu := Real.sqrt_pos.mpr hu_pos
    have hnv : 0 < nv := Real.sqrt_pos.mpr hv_pos
    set σ := nu * nv
    have hσ_pos : 0 < σ := mul_pos hnu hnv
    set e : Fin d₁ → ℝ := nu⁻¹ • u₀
    set f : Fin d₂ → ℝ := nv⁻¹ • v₀
    have he_unit : e ⬝ᵥ e = 1 := by
      simp only [e, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsq : nu ^ 2 = u₀ ⬝ᵥ u₀ := Real.sq_sqrt hu_pos.le
      rw [← hsq]; field_simp [hnu.ne']
    have hf_unit : f ⬝ᵥ f = 1 := by
      simp only [f, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsq : nv ^ 2 = v₀ ⬝ᵥ v₀ := Real.sq_sqrt hv_pos.le
      rw [← hsq]; field_simp [hnv.ne']
    have hC_ef : nk.C = σ • Matrix.vecMulVec e f := by
      rw [hC_eq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, e, f, Pi.smul_apply, smul_eq_mul, σ]
      field_simp [hnu.ne', hnv.ne']
    -- σ < 1 because 1 - Cᵀ C ≻ 0
    set s := σ ^ 2
    have hs_pos : 0 < s := sq_pos_of_pos hσ_pos
    have hs_lt1 : s < 1 := by
      have h1CtC : (1 - nk.Cᵀ * nk.C).PosDef := by
        have hpd := (posDef_fromBlocks₁₁_iff (A := (1 : Matrix (Fin d₁) (Fin d₁) ℝ))
          (B := nk.C) (D := (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) (by
            simpa using (posDef_smul_one (n := Fin d₁) one_pos))).mp nk.hE
        simpa [inv_one] using hpd
      have hf_ne : f ≠ 0 := by
        intro h0; rw [h0, dotProduct_zero] at hf_unit; norm_num at hf_unit
      have hpos := h1CtC.dotProduct_mulVec_pos hf_ne
      have hCtC_f : (nk.Cᵀ * nk.C) *ᵥ f = s • f := by
        have hCf : nk.C *ᵥ f = σ • e := by
          rw [hC_ef]; ext i
          simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
          congr 1
          calc (Matrix.vecMulVec e f *ᵥ f) i = ∑ j, e i * f j * f j := rfl
            _ = e i * (f ⬝ᵥ f) := by
                simp only [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = e i := by rw [hf_unit, mul_one]
        have hCt_e : nk.Cᵀ *ᵥ e = σ • f := by
          rw [hC_ef]; ext j
          simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
          congr 1
          calc ((Matrix.vecMulVec e f)ᵀ *ᵥ e) j = ∑ i, e i * f j * e i := rfl
            _ = f j * (e ⬝ᵥ e) := by
                simp only [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
            _ = f j := by rw [he_unit, mul_one]
        rw [← Matrix.mulVec_mulVec, hCf, Matrix.mulVec_smul, hCt_e, smul_smul, ← sq]
      have hquad : f ⬝ᵥ ((1 - nk.Cᵀ * nk.C) *ᵥ f) = 1 - s := by
        simp [Matrix.sub_mulVec, Matrix.one_mulVec, hCtC_f, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, hf_unit]
      have : 0 < 1 - s := by simpa [star_trivial, hquad] using hpos
      linarith
    have hσ_lt1 : σ < 1 := by nlinarith
    -- Multipliers: M₂ = 0 ⇒ L₂ = 1 - s l1 ffᵀ
    set l1 : ℝ := e ⬝ᵥ (nk.L₁ *ᵥ e)
    have hl1_nn : 0 ≤ l1 := by simpa using nk.hL₁.dotProduct_mulVec_nonneg e
    have hL2_eq : nk.L₂ = 1 - (s * l1) • Matrix.vecMulVec f f := by
      have h1 : 1 - nk.L₂ - nk.Cᵀ * nk.L₁ * nk.C = 0 := hM2
      have hCtLC : nk.Cᵀ * nk.L₁ * nk.C = (s * l1) • Matrix.vecMulVec f f := by
        rw [hC_ef]
        ext i j
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, smul_eq_mul, s]
        have hinner : ∑ k, (∑ m, e m * f i * nk.L₁ m k) * (e k * f j) = l1 * (f i * f j) := by
          have hL1t : nk.L₁ᵀ = nk.L₁ := posSemidef_isSymm nk.hL₁
          have h1' : ∑ k, (∑ m, e m * f i * nk.L₁ m k) * (e k * f j) =
              f i * f j * ∑ k, (∑ m, e m * nk.L₁ m k) * e k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [h1']
          have h2' : ∑ k, (∑ m, e m * nk.L₁ m k) * e k = l1 := by
            simp only [l1, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
            have := congrFun (congrFun hL1t k) m
            simp only [Matrix.transpose_apply] at this
            rw [this]; ring
          rw [h2']; ring
        have hinner' : ∑ k, (σ * ∑ m, e m * f i * nk.L₁ m k) * (σ * (e k * f j)) =
            σ ^ 2 * ∑ k, (∑ m, e m * f i * nk.L₁ m k) * (e k * f j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hinner', hinner]; ring
      rw [hCtLC] at h1
      have : nk.L₂ = 1 - (s * l1) • Matrix.vecMulVec f f := by
        calc nk.L₂ = 1 - (s * l1) • Matrix.vecMulVec f f - (1 - nk.L₂ - (s * l1) • Matrix.vecMulVec f f) := by abel
          _ = 1 - (s * l1) • Matrix.vecMulVec f f := by rw [h1, sub_zero]
      exact this
    have hsl1_le1 : s * l1 ≤ 1 := by
      have hnn := nk.hL₂.dotProduct_mulVec_nonneg f
      have hff : Matrix.vecMulVec f f *ᵥ f = f := by
        rw [vecMulVec_mulVec_eq, hf_unit, one_smul]
      have hq : f ⬝ᵥ (nk.L₂ *ᵥ f) = 1 - s * l1 := by
        rw [hL2_eq]
        simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hff, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, hf_unit]
      have : 0 ≤ 1 - s * l1 := by simpa [star_trivial, hq] using hnn
      linarith
    -- Define l = L₁ e, l_perp, τ², v = σ (l - s l1 e), Δ = 1 - s (1 - s l1) eeᵀ
    set lvec : Fin d₁ → ℝ := nk.L₁ *ᵥ e
    set lperp : Fin d₁ → ℝ := lvec - l1 • e
    set tau2 : ℝ := lperp ⬝ᵥ lperp
    have htau2_nn : 0 ≤ tau2 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hlperp_orth : e ⬝ᵥ lperp = 0 := by
      simp [lperp, dotProduct_sub, dotProduct_smul, smul_eq_mul, he_unit, l1, lvec]
    set v : Fin d₁ → ℝ := σ • (lvec - (s * l1) • e)
    -- Show L₁ + M₁ = Δ = 1 - s (1 - s l1) eeᵀ
    set Δ : Matrix (Fin d₁) (Fin d₁) ℝ := 1 - (s * (1 - s * l1)) • Matrix.vecMulVec e e
    have hCL2Ct : nk.C * nk.L₂ * nk.Cᵀ = (s * (1 - s * l1)) • Matrix.vecMulVec e e := by
      rw [hC_ef, hL2_eq]
      have hL2f : (1 - (s * l1) • Matrix.vecMulVec f f) *ᵥ f = (1 - s * l1) • f := by
        have hff : Matrix.vecMulVec f f *ᵥ f = f := by
          rw [vecMulVec_mulVec_eq, hf_unit, one_smul]
        simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hff, sub_smul]
      ext i j
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, smul_eq_mul]
      have h1 : ∑ k, (∑ m, e i * f m * (1 - (s * l1) • Matrix.vecMulVec f f) m k) * (e j * f k) =
          (e i * e j) * (f ⬝ᵥ ((1 - (s * l1) • Matrix.vecMulVec f f) *ᵥ f)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      have h1' : ∑ k, (σ * ∑ m, e i * f m * (1 - (s * l1) • Matrix.vecMulVec f f) m k) *
          (σ * (e j * f k)) =
          σ ^ 2 * ∑ k, (∑ m, e i * f m * (1 - (s * l1) • Matrix.vecMulVec f f) m k) * (e j * f k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1', h1, hL2f, dotProduct_smul, smul_eq_mul, hf_unit, mul_one]; simp only [s]; ring
    have hΔ_sub_L1 : (Δ - nk.L₁).PosSemidef := by
      have : Δ - nk.L₁ = nk.M₁ := by
        simp only [Δ, NormalizedKKT.M₁, hCL2Ct]; abel
      rw [this]; exact nk.hM₁
    -- δ₁ = 1 - s + s² l1 > 0 and Δ⁻¹ = 1 + (s (1 - s l1) / δ₁) eeᵀ
    set δ₁ : ℝ := 1 - s + s ^ 2 * l1
    have hδ₁_pos : 0 < δ₁ := denom_pos hs_lt1 hl1_nn
    have hΔ_pd : Δ.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · ext i j; simp [Δ, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.one_apply,
          Matrix.vecMulVec_apply, eq_comm, mul_comm]
      · have hxx : 0 < x ⬝ᵥ x := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          calc 0 < x i * x i := mul_self_pos.mpr hi
            _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
            _ = x ⬝ᵥ x := rfl
        have hxe2 : (x ⬝ᵥ e) ^ 2 ≤ x ⬝ᵥ x := by
          simpa [he_unit] using dotProduct_sq_le_mul x e
        have hq : x ⬝ᵥ (Δ *ᵥ x) = x ⬝ᵥ x - s * (1 - s * l1) * (x ⬝ᵥ e) ^ 2 := by
          have hve : Matrix.vecMulVec e e *ᵥ x = (x ⬝ᵥ e) • e := by
            rw [vecMulVec_mulVec_eq, dotProduct_comm]
          simp [Δ, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hve, dotProduct_sub,
            dotProduct_smul, smul_eq_mul, sq]
        have hcoef_lt1 : s * (1 - s * l1) < 1 := by nlinarith
        have hcoef_nn : 0 ≤ s * (1 - s * l1) := mul_nonneg hs_pos.le (by linarith)
        simp only [star_trivial, hq]
        nlinarith
    have hΔ_inv : Δ⁻¹ = 1 + (s * (1 - s * l1) / δ₁) • Matrix.vecMulVec e e := by
      have hmul : Δ * (1 + (s * (1 - s * l1) / δ₁) • Matrix.vecMulVec e e) = 1 := by
        have hee : Matrix.vecMulVec e e * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
          have : ∑ k, e i * e k * (e k * e j) = e i * e j * (e ⬝ᵥ e) := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [this, he_unit, mul_one]
        simp only [Δ, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hee, smul_smul]
        have hcoef : s * (1 - s * l1) / δ₁ - s * (1 - s * l1) -
            s * (1 - s * l1) * (s * (1 - s * l1) / δ₁) = 0 := by
          field_simp [hδ₁_pos.ne']
          simp only [δ₁]; ring
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (Matrix.vecMulVec e e i j) * hcoef
      calc Δ⁻¹ = Δ⁻¹ * (Δ * (1 + (s * (1 - s * l1) / δ₁) • Matrix.vecMulVec e e)) := by
            rw [hmul, Matrix.mul_one]
        _ = 1 + (s * (1 - s * l1) / δ₁) • Matrix.vecMulVec e e := by
            rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hΔ_pd, Matrix.one_mul]
    -- Direct proof that L₁ - L₁ Δ⁻¹ L₁ ≽ 0 from 0 ≼ L₁ ≼ Δ and Δ ≻ 0
    have hL1_schur : (nk.L₁ - nk.L₁ * Δ⁻¹ * nk.L₁).PosSemidef := by
      have hL1t : nk.L₁ᵀ = nk.L₁ := posSemidef_isSymm nk.hL₁
      have hΔit : Δ⁻¹ᵀ = Δ⁻¹ := posDef_isSymm (posDef_inv hΔ_pd)
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
          Matrix.transpose_mul, Matrix.transpose_mul, hL1t, hΔit, Matrix.mul_assoc]
      · set y := Δ⁻¹ *ᵥ (nk.L₁ *ᵥ x)
        have h1 : 0 ≤ (x - y) ⬝ᵥ (nk.L₁ *ᵥ (x - y)) := by
          simpa only [star_trivial] using nk.hL₁.dotProduct_mulVec_nonneg (x - y)
        have h2 : 0 ≤ y ⬝ᵥ ((Δ - nk.L₁) *ᵥ y) := by
          simpa only [star_trivial] using hΔ_sub_L1.dotProduct_mulVec_nonneg y
        have hΔy : Δ *ᵥ y = nk.L₁ *ᵥ x := by
          calc Δ *ᵥ y = (Δ * Δ⁻¹) *ᵥ (nk.L₁ *ᵥ x) := by rw [Matrix.mulVec_mulVec]
            _ = nk.L₁ *ᵥ x := by rw [posDef_mul_inv_cancel hΔ_pd, Matrix.one_mulVec]
        have hxy : y ⬝ᵥ (nk.L₁ *ᵥ x) = x ⬝ᵥ (nk.L₁ *ᵥ y) := by
          calc y ⬝ᵥ (nk.L₁ *ᵥ x) = (nk.L₁ᵀ *ᵥ y) ⬝ᵥ x := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = x ⬝ᵥ (nk.L₁ *ᵥ y) := by rw [hL1t, dotProduct_comm]
        have hquad : x ⬝ᵥ ((nk.L₁ * Δ⁻¹ * nk.L₁) *ᵥ x) = y ⬝ᵥ (nk.L₁ *ᵥ x) := by
          calc x ⬝ᵥ ((nk.L₁ * Δ⁻¹ * nk.L₁) *ᵥ x)
              = x ⬝ᵥ (nk.L₁ *ᵥ y) := by simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = y ⬝ᵥ (nk.L₁ *ᵥ x) := hxy.symm
        have hexp : (x - y) ⬝ᵥ (nk.L₁ *ᵥ (x - y)) + y ⬝ᵥ ((Δ - nk.L₁) *ᵥ y) =
            x ⬝ᵥ ((nk.L₁ - nk.L₁ * Δ⁻¹ * nk.L₁) *ᵥ x) := by
          simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
            hΔy, hquad, hxy]; ring
        simp only [star_trivial]; linarith
    -- Evaluate eᵀ (L₁ - L₁ Δ⁻¹ L₁) e ≥ 0 ⇒ τ² + l1² / δ₁ ≤ l1
    have htau_ineq : tau2 + l1 ^ 2 / δ₁ ≤ l1 := by
      have hnn := hL1_schur.dotProduct_mulVec_nonneg e
      have hq : e ⬝ᵥ ((nk.L₁ - nk.L₁ * Δ⁻¹ * nk.L₁) *ᵥ e) = l1 - (tau2 + l1 ^ 2 / δ₁) := by
        have hL1t : nk.L₁ᵀ = nk.L₁ := posSemidef_isSymm nk.hL₁
        have h1 : e ⬝ᵥ ((nk.L₁ * Δ⁻¹ * nk.L₁) *ᵥ e) = lvec ⬝ᵥ (Δ⁻¹ *ᵥ lvec) := by
          calc e ⬝ᵥ ((nk.L₁ * Δ⁻¹ * nk.L₁) *ᵥ e)
              = e ⬝ᵥ (nk.L₁ *ᵥ (Δ⁻¹ *ᵥ lvec)) := by simp [lvec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = lvec ⬝ᵥ (Δ⁻¹ *ᵥ lvec) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL1t]
        have h2 : lvec ⬝ᵥ lvec = l1 ^ 2 + tau2 := by
          have hlvec_eq : lvec = l1 • e + lperp := by simp [lperp]
          rw [hlvec_eq]
          simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            he_unit, hlperp_orth, dotProduct_comm lperp e]
          simp only [tau2]; ring
        have h3 : lvec ⬝ᵥ e = l1 := by rw [dotProduct_comm]
        have h4 : lvec ⬝ᵥ (Δ⁻¹ *ᵥ lvec) = tau2 + l1 ^ 2 / δ₁ := by
          rw [hΔ_inv]
          have hve : Matrix.vecMulVec e e *ᵥ lvec = l1 • e := by
            rw [vecMulVec_mulVec_eq, dotProduct_comm, h3]
          simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hve, dotProduct_add,
            dotProduct_smul, smul_eq_mul, h2, h3]
          have hcalc : l1 ^ 2 + tau2 + s * (1 - s * l1) / δ₁ * (l1 * l1) = tau2 + l1 ^ 2 / δ₁ := by
            field_simp [hδ₁_pos.ne']
            simp only [δ₁]; ring
          exact hcalc
        simp only [Matrix.sub_mulVec, dotProduct_sub, h1, h4]
        rfl
      have : 0 ≤ l1 - (tau2 + l1 ^ 2 / δ₁) := by simpa [star_trivial, hq] using hnn
      linarith
    have hl1_le : l1 ≤ 1 / (1 + s) := by
      have h1 : l1 ^ 2 / δ₁ ≤ l1 := by linarith
      have h2 : l1 ^ 2 ≤ l1 * δ₁ := (div_le_iff₀ hδ₁_pos).mp h1
      have h3 : l1 * (δ₁ - l1) ≥ 0 := by nlinarith
      have h4 : δ₁ - l1 = (1 - s) * (1 - (1 + s) * l1) := by simp only [δ₁]; ring
      rw [h4] at h3
      by_cases hl10 : l1 = 0
      · rw [hl10]; positivity
      · have hl1_pos : 0 < l1 := lt_of_le_of_ne hl1_nn (Ne.symm hl10)
        have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt1
        have hfac : 0 ≤ 1 - (1 + s) * l1 := by
          nlinarith only [h3, mul_pos hl1_pos h1ms]
        rw [le_div_iff₀' (by linarith : 0 < 1 + s)]
        linarith
    have hstau2_le : s * tau2 ≤ psiS s l1 := by
      have h1 : tau2 ≤ l1 * (δ₁ - l1) / δ₁ := by
        have : l1 - l1 ^ 2 / δ₁ = l1 * (δ₁ - l1) / δ₁ := by field_simp [hδ₁_pos.ne']
        linarith
      have h2 : l1 * (δ₁ - l1) / δ₁ = (1 - s) * l1 * (1 - (1 + s) * l1) / (1 - s + s ^ 2 * l1) := by
        simp only [δ₁]; ring
      rw [h2] at h1
      unfold psiS
      calc s * tau2 ≤ s * ((1 - s) * l1 * (1 - (1 + s) * l1) / (1 - s + s ^ 2 * l1)) :=
            mul_le_mul_of_nonneg_left h1 hs_pos.le
        _ = s * (1 - s) * l1 * (1 - (1 + s) * l1) / (1 - s + s ^ 2 * l1) := by ring
    -- Choose g and construct G₂, G₁
    set g : ℝ := if l1 = 0 then (1 - s) / 2 else (1 - s) * (1 - s * l1)
    have hg_pos : 0 < g := by
      by_cases hl0 : l1 = 0
      · simp only [g, hl0, ↓reduceIte]; linarith
      · simp only [g, hl0, ↓reduceIte]
        have : s * l1 < 1 := by
          have : (1 + s) * l1 ≤ 1 := by
            have := (le_div_iff₀' (by linarith : 0 < 1 + s)).mp hl1_le; linarith
          nlinarith
        exact mul_pos (by linarith) (by linarith)
    have hg_lt1 : g < 1 := by
      by_cases hl0 : l1 = 0
      · simp only [g, hl0, ↓reduceIte]; linarith
      · simp only [g, hl0, ↓reduceIte]
        have : 0 ≤ s * l1 := mul_nonneg hs_pos.le hl1_nn
        nlinarith
    have hs_lt_1mg : s < 1 - g := by
      by_cases hl0 : l1 = 0
      · simp only [g, hl0, ↓reduceIte]; linarith
      · simp only [g, hl0, ↓reduceIte]
        have hl1_pos : 0 < l1 := lt_of_le_of_ne hl1_nn (Ne.symm hl0)
        have hprod : 0 < (1 - s) * (s * l1) := mul_pos (by linarith) (mul_pos hs_pos hl1_pos)
        linarith
    set c : ℝ := s / (1 - g)
    have hc_lt1 : c < 1 := (div_lt_one (by linarith)).mpr hs_lt_1mg
    -- Show M0 := 1 - c eeᵀ - g⁻¹ vvᵀ is PosDef!
    set M0 : Matrix (Fin d₁) (Fin d₁) ℝ :=
      1 - c • Matrix.vecMulVec e e - g⁻¹ • Matrix.vecMulVec v v
    have hM0_pd : M0.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j
        simp only [M0, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]; ring
      · have hxx : 0 < x ⬝ᵥ x := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          calc 0 < x i * x i := mul_self_pos.mpr hi
            _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
            _ = x ⬝ᵥ x := rfl
        have hquad : x ⬝ᵥ (M0 *ᵥ x) = x ⬝ᵥ x - c * (x ⬝ᵥ e) ^ 2 - g⁻¹ * (x ⬝ᵥ v) ^ 2 := by
          have hve : Matrix.vecMulVec e e *ᵥ x = (x ⬝ᵥ e) • e := by
            rw [vecMulVec_mulVec_eq, dotProduct_comm]
          have hvv : Matrix.vecMulVec v v *ᵥ x = (x ⬝ᵥ v) • v := by
            rw [vecMulVec_mulVec_eq, dotProduct_comm]
          simp [M0, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hve, hvv,
            dotProduct_sub, dotProduct_smul, smul_eq_mul, sq]
        simp only [star_trivial, hquad]
        by_cases hl0 : l1 = 0
        · -- l1 = 0 ⇒ lvec = 0 ⇒ v = 0!
          have hlvec0 : lvec = 0 := by
            set S₁ := posSemidefSqrt nk.hL₁
            have hS₁t : S₁ᵀ = S₁ := posSemidef_isSymm (posSemidefSqrt_posSemidef nk.hL₁)
            have hS₁sq : S₁ * S₁ = nk.L₁ := posSemidefSqrt_sq nk.hL₁
            have hSe : (S₁ *ᵥ e) ⬝ᵥ (S₁ *ᵥ e) = 0 := by
              calc (S₁ *ᵥ e) ⬝ᵥ (S₁ *ᵥ e) = e ⬝ᵥ (S₁ᵀ *ᵥ (S₁ *ᵥ e)) := by
                    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                      dotProduct_comm]
                _ = e ⬝ᵥ (S₁ *ᵥ (S₁ *ᵥ e)) := by rw [hS₁t]
                _ = e ⬝ᵥ ((S₁ * S₁) *ᵥ e) := by rw [Matrix.mulVec_mulVec]
                _ = l1 := by rw [hS₁sq]
                _ = 0 := hl0
            have hSe0 : S₁ *ᵥ e = 0 := eq_zero_of_dotProduct_self_eq_zero hSe
            calc lvec = (S₁ * S₁) *ᵥ e := by rw [hS₁sq]
              _ = S₁ *ᵥ (S₁ *ᵥ e) := by rw [← Matrix.mulVec_mulVec]
              _ = 0 := by rw [hSe0, Matrix.mulVec_zero]
          have hv0 : v = 0 := by simp [v, hlvec0, hl0]
          rw [hv0, dotProduct_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
          have hxe2 : (x ⬝ᵥ e) ^ 2 ≤ x ⬝ᵥ x := by
            simpa [he_unit] using dotProduct_sq_le_mul x e
          have hc_nn : 0 ≤ c := div_nonneg hs_pos.le (by linarith)
          nlinarith only [hxx, hxe2, hc_lt1, hc_nn]
        · -- l1 > 0: decompose x = x1 e + xperp and v = v1 e + vperp
          have hl1_pos : 0 < l1 := lt_of_le_of_ne hl1_nn (Ne.symm hl0)
          have hg_eq : g = (1 - s) * (1 - s * l1) := by simp [g, hl0]
          set x1 : ℝ := x ⬝ᵥ e
          set xperp : Fin d₁ → ℝ := x - x1 • e
          have hxp_orth : e ⬝ᵥ xperp = 0 := by
            simp [xperp, dotProduct_sub, dotProduct_smul, smul_eq_mul, he_unit, dotProduct_comm e x, x1]
          have hx_sq : x ⬝ᵥ x = x1 ^ 2 + xperp ⬝ᵥ xperp := by
            have h1 : x = x1 • e + xperp := by simp [xperp]
            conv_lhs => rw [h1]
            simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              he_unit, hxp_orth, dotProduct_comm xperp e]
            ring
          set v1 : ℝ := σ * (1 - s) * l1
          set vperp : Fin d₁ → ℝ := σ • lperp
          have hv_decomp : v = v1 • e + vperp := by
            ext i; simp only [v, v1, vperp, lperp, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
          have hxv : x ⬝ᵥ v = x1 * v1 + xperp ⬝ᵥ vperp := by
            have h1 : x = x1 • e + xperp := by simp [xperp]
            rw [h1, hv_decomp]
            have hev : e ⬝ᵥ vperp = 0 := by simp [vperp, dotProduct_smul, hlperp_orth]
            simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              he_unit, hxp_orth, hev, dotProduct_comm xperp e]
            ring
          have hvp_sq : vperp ⬝ᵥ vperp = s * tau2 := by
            simp [vperp, dotProduct_smul, smul_dotProduct, smul_eq_mul, s, tau2]; ring
          have hxp_nn : 0 ≤ xperp ⬝ᵥ xperp := Finset.sum_nonneg fun i _ => mul_self_nonneg _
          have hcs_perp : (xperp ⬝ᵥ vperp) ^ 2 ≤ (xperp ⬝ᵥ xperp) * (s * tau2) := by
            rw [← hvp_sq]
            exact dotProduct_sq_le_mul xperp vperp
          -- Key scalar inequality: v1² / (1 - c) + s * tau2 < g
          have hkey : v1 ^ 2 / (1 - c) + s * tau2 < g := by
            have h1mc : 1 - c = (1 - s - g) / (1 - g) := by
              simp only [c]; field_simp [show 1 - g ≠ 0 by linarith]; ring
            have hu_eq : 1 - s - g = s * (1 - s) * l1 := by rw [hg_eq]; ring
            have hu_pos' : 0 < 1 - s - g := by rw [hu_eq]; exact mul_pos (mul_pos hs_pos (by linarith)) hl1_pos
            have h1mc_pos : 0 < 1 - c := by linarith
            have hval : v1 ^ 2 / (1 - c) = (1 - g) * (1 - s) * l1 := by
              rw [h1mc, hu_eq]
              simp only [v1, s]
              field_simp [hs_pos.ne', (show 1 - σ ^ 2 ≠ 0 by linarith), hl1_pos.ne',
                (show 1 - g ≠ 0 by linarith)]
            have hdiff : g - (v1 ^ 2 / (1 - c) + s * tau2) =
                1 - (s * (1 + (1 - s) * l1) ^ 2 + s * tau2) := by
              rw [hval, hg_eq]; ring
            have hlt1 : s * (1 + (1 - s) * l1) ^ 2 + s * tau2 < 1 := by
              have hle_g : s * (1 + (1 - s) * l1) ^ 2 + s * tau2 ≤ gS s l1 := by
                unfold gS; linarith
              exact lt_of_le_of_lt hle_g (gS_lt_one hs_pos.le hs_lt1 hl1_nn hl1_le)
            linarith
          -- By Cauchy-Schwarz: (x1 v1 + xperp ⬝ᵥ vperp)² ≤ ((1 - c) x1² + xperp ⬝ᵥ xperp) * (v1²/(1-c) + s * tau2)
          have hcs2 : (x1 * v1 + xperp ⬝ᵥ vperp) ^ 2 ≤
              ((1 - c) * x1 ^ 2 + xperp ⬝ᵥ xperp) * (v1 ^ 2 / (1 - c) + s * tau2) := by
            have h1mc_pos : 0 < 1 - c := by linarith
            have hsq : 0 ≤ (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2) -
                (xperp ⬝ᵥ vperp) / Real.sqrt (1 - c) * v1 * 0) ^ 2 := sq_nonneg _
            -- Direct algebraic proof:
            -- ((1-c) x1² + P) * (v1²/(1-c) + Q) - (x1 v1 + R)²
            -- = (P * v1²/(1-c) - 2 x1 v1 R + (1-c) x1² Q) + (P Q - R²)
            -- Wait: P Q ≥ R² ⇒ P * v1²/(1-c) + (1-c) x1² Q ≥ 2 √((1-c) x1² Q * P v1²/(1-c)) = 2 |x1 v1| √(PQ) ≥ 2 x1 v1 R!
            have hPQ : (xperp ⬝ᵥ vperp) ^ 2 ≤ (xperp ⬝ᵥ xperp) * (s * tau2) := hcs_perp
            have h1 : 2 * (x1 * v1) * (xperp ⬝ᵥ vperp) ≤
                (xperp ⬝ᵥ xperp) * (v1 ^ 2 / (1 - c)) + (1 - c) * x1 ^ 2 * (s * tau2) := by
              have hsq_nn : 0 ≤ (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2) -
                  Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c))) ^ 2 := sq_nonneg _
              have hsq_nn2 : 0 ≤ (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2) +
                  Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c))) ^ 2 := sq_nonneg _
              have hsr1 : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt h1mc_pos.le
              have hsr2 : Real.sqrt (s * tau2) ^ 2 = s * tau2 := Real.sq_sqrt (mul_nonneg hs_pos.le htau2_nn)
              have hsr3 : Real.sqrt (xperp ⬝ᵥ xperp) ^ 2 = xperp ⬝ᵥ xperp := Real.sq_sqrt hxp_nn
              have hmid : (Real.sqrt (xperp ⬝ᵥ xperp) * Real.sqrt (s * tau2)) ^ 2 =
                  (xperp ⬝ᵥ xperp) * (s * tau2) := by rw [mul_pow, hsr3, hsr2]
              have habs : |xperp ⬝ᵥ vperp| ≤ Real.sqrt (xperp ⬝ᵥ xperp) * Real.sqrt (s * tau2) := by
                have hnn : 0 ≤ Real.sqrt (xperp ⬝ᵥ xperp) * Real.sqrt (s * tau2) :=
                  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                nlinarith only [hPQ, hmid, hnn, sq_abs (xperp ⬝ᵥ vperp), abs_nonneg (xperp ⬝ᵥ vperp)]
              have hterm : (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2)) *
                  (Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c))) =
                  (x1 * v1) * (Real.sqrt (xperp ⬝ᵥ xperp) * Real.sqrt (s * tau2)) := by
                field_simp [(Real.sqrt_pos.mpr h1mc_pos).ne']
              have hsq1 : (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2)) ^ 2 =
                  (1 - c) * x1 ^ 2 * (s * tau2) := by
                calc (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2)) ^ 2
                    = x1 ^ 2 * Real.sqrt (1 - c) ^ 2 * Real.sqrt (s * tau2) ^ 2 := by ring
                  _ = (1 - c) * x1 ^ 2 * (s * tau2) := by rw [hsr1, hsr2]; ring
              have hsq2 : (Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c))) ^ 2 =
                  (xperp ⬝ᵥ xperp) * (v1 ^ 2 / (1 - c)) := by
                rw [mul_pow, div_pow, hsr3, hsr1]
              have hbound : 2 * |x1 * v1| * (Real.sqrt (xperp ⬝ᵥ xperp) * Real.sqrt (s * tau2)) ≤
                  (xperp ⬝ᵥ xperp) * (v1 ^ 2 / (1 - c)) + (1 - c) * x1 ^ 2 * (s * tau2) := by
                rcases le_or_gt 0 (x1 * v1) with hnn | hneg
                · rw [abs_of_nonneg hnn]
                  have hexp : (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2) -
                      Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c))) ^ 2 =
                      (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2)) ^ 2 +
                      (Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c))) ^ 2 -
                      2 * ((x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2)) *
                        (Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c)))) := by ring
                  linarith only [hsq_nn, hexp, hterm, hsq1, hsq2]
                · rw [abs_of_neg hneg]
                  have hexp : (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2) +
                      Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c))) ^ 2 =
                      (x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2)) ^ 2 +
                      (Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c))) ^ 2 +
                      2 * ((x1 * Real.sqrt (1 - c) * Real.sqrt (s * tau2)) *
                        (Real.sqrt (xperp ⬝ᵥ xperp) * (v1 / Real.sqrt (1 - c)))) := by ring
                  linarith only [hsq_nn2, hexp, hterm, hsq1, hsq2]
              have h2 : (x1 * v1) * (xperp ⬝ᵥ vperp) ≤
                  |x1 * v1| * (Real.sqrt (xperp ⬝ᵥ xperp) * Real.sqrt (s * tau2)) := by
                calc (x1 * v1) * (xperp ⬝ᵥ vperp) ≤ |(x1 * v1) * (xperp ⬝ᵥ vperp)| := le_abs_self _
                  _ = |x1 * v1| * |xperp ⬝ᵥ vperp| := abs_mul _ _
                  _ ≤ |x1 * v1| * (Real.sqrt (xperp ⬝ᵥ xperp) * Real.sqrt (s * tau2)) :=
                    mul_le_mul_of_nonneg_left habs (abs_nonneg _)
              linarith only [hbound, h2]
            have hdiff : ((1 - c) * x1 ^ 2 + xperp ⬝ᵥ xperp) * (v1 ^ 2 / (1 - c) + s * tau2) -
                (x1 * v1 + xperp ⬝ᵥ vperp) ^ 2 =
                ((xperp ⬝ᵥ xperp) * (v1 ^ 2 / (1 - c)) + (1 - c) * x1 ^ 2 * (s * tau2) -
                  2 * (x1 * v1) * (xperp ⬝ᵥ vperp)) +
                ((xperp ⬝ᵥ xperp) * (s * tau2) - (xperp ⬝ᵥ vperp) ^ 2) := by
              field_simp [h1mc_pos.ne']; ring
            linarith only [hdiff, h1, hPQ]
          have hpos_lhs : 0 < (1 - c) * x1 ^ 2 + xperp ⬝ᵥ xperp := by
            have h1mc_pos : 0 < 1 - c := by linarith
            rcases eq_or_lt_of_le (sq_nonneg x1) with h0 | hpos
            · have : 0 < xperp ⬝ᵥ xperp := by linarith [hx_sq]
              rw [← h0, mul_zero, zero_add]; exact this
            · nlinarith only [h1mc_pos, hpos, hxp_nn]
          rw [hx_sq, hxv]
          have hdiv : g⁻¹ * (x1 * v1 + xperp ⬝ᵥ vperp) ^ 2 < (1 - c) * x1 ^ 2 + xperp ⬝ᵥ xperp := by
            rw [inv_mul_lt_iff₀ hg_pos]
            calc (x1 * v1 + xperp ⬝ᵥ vperp) ^ 2
                ≤ ((1 - c) * x1 ^ 2 + xperp ⬝ᵥ xperp) * (v1 ^ 2 / (1 - c) + s * tau2) := hcs2
              _ < ((1 - c) * x1 ^ 2 + xperp ⬝ᵥ xperp) * g :=
                mul_lt_mul_of_pos_left hkey hpos_lhs
              _ = g * ((1 - c) * x1 ^ 2 + xperp ⬝ᵥ xperp) := mul_comm _ _
          linarith
    -- Pick κ > 0 small enough that M0 - κ • 1 is PosDef
    obtain ⟨c0, hc0, hlb0⟩ := posDef_exists_lower_bound hM0_pd
    set κ := c0 / 2
    have hκ_pos : 0 < κ := half_pos hc0
    have hM0_sub_κ : (M0 - κ • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hM0_pd.isHermitian.sub (posDef_smul_one hκ_pos).isHermitian, fun x hx => ?_⟩
      have hxx : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        calc 0 < x i * x i := mul_self_pos.mpr hi
          _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
          _ = x ⬝ᵥ x := rfl
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, κ]
      nlinarith only [hlb0 x, hxx, hc0]
    -- Define G₂, G₁, G, M' = nk.M
    set G₂ : Matrix (Fin d₂) (Fin d₂) ℝ :=
      g • Matrix.vecMulVec f f + (1 / 2 : ℝ) • (1 - Matrix.vecMulVec f f)
    set G₁ : Matrix (Fin d₁) (Fin d₁) ℝ := g⁻¹ • Matrix.vecMulVec v v + κ • 1
    set G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ := blockDiag G₁ G₂
    have hG1_pd : G₁.PosDef := by
      have hvv_psd : (Matrix.vecMulVec v v).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star v
      exact posSemidef_add_posDef (hvv_psd.smul (inv_nonneg.mpr hg_pos.le)) (posDef_smul_one hκ_pos)
    -- Helper: projector P_f = f fᵀ satisfies P_f² = P_f and 0 ≼ P_f ≼ 1
    have hff_sq : Matrix.vecMulVec f f * Matrix.vecMulVec f f = Matrix.vecMulVec f f := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      have : ∑ k, f i * f k * (f k * f j) = f i * f j * (f ⬝ᵥ f) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hf_unit, mul_one]
    have hG2_pd : G₂.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · ext i j; simp [G₂, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.one_apply,
          Matrix.vecMulVec_apply, eq_comm, mul_comm]
      · have hxx : 0 < x ⬝ᵥ x := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          calc 0 < x i * x i := mul_self_pos.mpr hi
            _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
            _ = x ⬝ᵥ x := rfl
        have hxf2 : (x ⬝ᵥ f) ^ 2 ≤ x ⬝ᵥ x := by
          simpa [hf_unit] using dotProduct_sq_le_mul x f
        have hvf : Matrix.vecMulVec f f *ᵥ x = (x ⬝ᵥ f) • f := by
          rw [vecMulVec_mulVec_eq, dotProduct_comm]
        have hq : x ⬝ᵥ (G₂ *ᵥ x) = g * (x ⬝ᵥ f) ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ x - (x ⬝ᵥ f) ^ 2) := by
          simp [G₂, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            hvf, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, sq]
        simp only [star_trivial, hq]
        have hmin : 0 < min g (1 / 2 : ℝ) := lt_min hg_pos (by norm_num)
        have hle : min g (1 / 2 : ℝ) * (x ⬝ᵥ x) ≤
            g * (x ⬝ᵥ f) ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ x - (x ⬝ᵥ f) ^ 2) := by
          nlinarith only [min_le_left g (1 / 2 : ℝ), min_le_right g (1 / 2 : ℝ), hxf2,
            sq_nonneg (x ⬝ᵥ f)]
        exact lt_of_lt_of_le (mul_pos hmin hxx) hle
    have h1G2_pd : (1 - G₂).PosDef := by
      have h1G2_eq : 1 - G₂ = (1 - g) • Matrix.vecMulVec f f + (1 / 2 : ℝ) • (1 - Matrix.vecMulVec f f) := by
        ext i j; simp only [G₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [h1G2_eq, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · ext i j; simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.one_apply,
          Matrix.vecMulVec_apply, eq_comm, mul_comm]
      · have hxx : 0 < x ⬝ᵥ x := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          calc 0 < x i * x i := mul_self_pos.mpr hi
            _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
            _ = x ⬝ᵥ x := rfl
        have hxf2 : (x ⬝ᵥ f) ^ 2 ≤ x ⬝ᵥ x := by
          simpa [hf_unit] using dotProduct_sq_le_mul x f
        have hvf : Matrix.vecMulVec f f *ᵥ x = (x ⬝ᵥ f) • f := by
          rw [vecMulVec_mulVec_eq, dotProduct_comm]
        have hq : x ⬝ᵥ (((1 - g) • Matrix.vecMulVec f f + (1 / 2 : ℝ) • (1 - Matrix.vecMulVec f f)) *ᵥ x) =
            (1 - g) * (x ⬝ᵥ f) ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ x - (x ⬝ᵥ f) ^ 2) := by
          simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            hvf, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, sq]
        simp only [star_trivial, hq]
        have hmin : 0 < min (1 - g) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
        have hle : min (1 - g) (1 / 2 : ℝ) * (x ⬝ᵥ x) ≤
            (1 - g) * (x ⬝ᵥ f) ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ x - (x ⬝ᵥ f) ^ 2) := by
          nlinarith only [min_le_left (1 - g) (1 / 2 : ℝ), min_le_right (1 - g) (1 / 2 : ℝ), hxf2,
            sq_nonneg (x ⬝ᵥ f)]
        exact lt_of_lt_of_le (mul_pos hmin hxx) hle
    -- Compute G₂⁻¹ and (1 - G₂)⁻¹
    have hG2_inv : G₂⁻¹ = g⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f) := by
      have hmul : G₂ * (g⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) = 1 := by
        simp only [G₂, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hff_sq, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hg_pos.ne']; ring
      calc G₂⁻¹ = G₂⁻¹ * (G₂ * (g⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f))) := by
            rw [hmul, Matrix.mul_one]
        _ = g⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f) := by
            rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hG2_pd, Matrix.one_mul]
    have h1G2_inv : (1 - G₂)⁻¹ = (1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f) := by
      have h1G2_eq : 1 - G₂ = (1 - g) • Matrix.vecMulVec f f + (1 / 2 : ℝ) • (1 - Matrix.vecMulVec f f) := by
        ext i j; simp only [G₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hmul : (1 - G₂) * ((1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) = 1 := by
        rw [h1G2_eq]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hff_sq, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [show 1 - g ≠ 0 by linarith]; ring
      calc (1 - G₂)⁻¹ = (1 - G₂)⁻¹ * ((1 - G₂) * ((1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f))) := by
            rw [hmul, Matrix.mul_one]
        _ = (1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f) := by
            rw [← Matrix.mul_assoc, posDef_inv_mul_cancel h1G2_pd, Matrix.one_mul]
    -- Verify IsDualCert nk.E nk.L nk.M nk.M G
    refine ⟨nk.M, G, blockDiag_posSemidef_iff.mpr ⟨nk.hM₁, nk.hM₂⟩,
      (isBlockDiag_blockDiag _ _).bd_eq, isBlockDiag_blockDiag _ _,
      blockDiag_posDef_iff.mpr ⟨hG1_pd, hG2_pd⟩, ?_, ?_⟩
    · -- E - G ≻ 0 by Schur complement (2,2)
      have hEG_eq : nk.E - G = Matrix.fromBlocks (1 - G₁) nk.C nk.Cᵀ (1 - G₂) := by
        ext i j; cases i <;> cases j <;> simp [NormalizedKKT.E, normE, G, blockDiag]
      rw [hEG_eq, posDef_fromBlocks₂₂_iff h1G2_pd]
      -- Compute C (1 - G₂)⁻¹ Cᵀ = c • eeᵀ
      have hC_inv_Ct : nk.C * (1 - G₂)⁻¹ * nk.Cᵀ = c • Matrix.vecMulVec e e := by
        rw [hC_ef, h1G2_inv]
        have h1 : ((1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) *ᵥ f =
            (1 - g)⁻¹ • f := by
          have hff : Matrix.vecMulVec f f *ᵥ f = f := by
            rw [vecMulVec_mulVec_eq, hf_unit, one_smul]
          simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hff]
        ext i j
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, smul_eq_mul, c, s]
        have h2 : ∑ k, (∑ m, e i * f m * ((1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) m k) * (e j * f k) =
            (e i * e j) * (f ⬝ᵥ (((1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) *ᵥ f)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
        have h2' : ∑ k, (σ * ∑ m, e i * f m * ((1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) m k) *
            (σ * (e j * f k)) =
            σ ^ 2 * ∑ k, (∑ m, e i * f m * ((1 - g)⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) m k) * (e j * f k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h2', h2, h1, dotProduct_smul, smul_eq_mul, hf_unit, mul_one]
        field_simp [show 1 - g ≠ 0 by linarith]
      rw [hC_inv_Ct]
      have hsub_eq : 1 - G₁ - c • Matrix.vecMulVec e e = M0 - κ • 1 := by
        simp only [G₁, M0]; abel
      rw [hsub_eq]; exact hM0_sub_κ
    · -- E L E + M - E + G ≽ 0 by Schur complement (2,2) (in fact ≻ 0!)
      have hc1_sub_C : nk.c1 - nk.C = Matrix.vecMulVec v f := by
        rw [NormalizedKKT.c1, hC_ef, hL2_eq]
        have hL2f : (1 - (s * l1) • Matrix.vecMulVec f f) *ᵥ f = (1 - s * l1) • f := by
          have hff : Matrix.vecMulVec f f *ᵥ f = f := by
            rw [vecMulVec_mulVec_eq, hf_unit, one_smul]
          simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hff, sub_smul]
        ext i j
        have h1 : (nk.L₁ * (σ • Matrix.vecMulVec e f)) i j = σ * (nk.L₁ *ᵥ e) i * f j := by
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        have h2 : ((σ • Matrix.vecMulVec e f) *
            ((1 : Matrix (Fin d₂) (Fin d₂) ℝ) - (s * l1) • Matrix.vecMulVec f f)) i j =
            σ * e i * ((1 - s * l1) * f j) := by
          have hL2t : (1 - (s * l1) • Matrix.vecMulVec f f)ᵀ = 1 - (s * l1) • Matrix.vecMulVec f f := by
            rw [← hL2_eq]; exact posSemidef_isSymm nk.hL₂
          have h3 : ∑ k, f k * (1 - (s * l1) • Matrix.vecMulVec f f) k j = (1 - s * l1) * f j := by
            have := congrFun hL2f j
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
            rw [← this]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hsym := congrFun (congrFun hL2t j) k
            simp only [Matrix.transpose_apply] at hsym
            rw [hsym]; ring
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
          calc ∑ k, σ * (e i * f k) * (1 - (s * l1) • Matrix.vecMulVec f f) k j
              = σ * e i * ∑ k, f k * (1 - (s * l1) • Matrix.vecMulVec f f) k j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = σ * e i * ((1 - s * l1) * f j) := by rw [h3]
        simp only [Matrix.sub_apply, Matrix.add_apply, h1, h2, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, v, lvec, Pi.smul_apply, Pi.sub_apply]
        ring
      have hblk_eq : nk.E * nk.L * nk.E + nk.M - nk.E + G =
          Matrix.fromBlocks G₁ (Matrix.vecMulVec v f) (Matrix.vecMulVec v f)ᵀ G₂ := by
        have hELE : nk.E * nk.L * nk.E = Matrix.fromBlocks
            (nk.L₁ + nk.C * nk.L₂ * nk.Cᵀ) nk.c1 nk.c1ᵀ (nk.L₂ + nk.Cᵀ * nk.L₁ * nk.C) := by
          have hL1t : nk.L₁ᵀ = nk.L₁ := posSemidef_isSymm nk.hL₁
          have hL2t : nk.L₂ᵀ = nk.L₂ := posSemidef_isSymm nk.hL₂
          simp only [NormalizedKKT.E, normE, NormalizedKKT.L, blockDiag, Matrix.fromBlocks_multiply,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
          congr 1
          · simp [NormalizedKKT.c1, hL1t, hL2t]
          · simp [Matrix.mul_assoc, add_comm]
        rw [hELE]
        ext i j; rcases i with i | i <;> rcases j with j | j
        · simp [NormalizedKKT.M, NormalizedKKT.M₁, NormalizedKKT.E, normE, G, blockDiag]
        · have hij := congrFun (congrFun hc1_sub_C i) j
          simp only [Matrix.sub_apply] at hij
          simpa [NormalizedKKT.M, NormalizedKKT.E, normE, G, blockDiag] using hij
        · have hji := congrFun (congrFun hc1_sub_C j) i
          simp only [Matrix.sub_apply] at hji
          simpa [NormalizedKKT.M, NormalizedKKT.E, normE, G, blockDiag,
            Matrix.vecMulVec_apply, mul_comm] using hji
        · simp [NormalizedKKT.M, NormalizedKKT.M₂, NormalizedKKT.E, normE, G, blockDiag]
      rw [hblk_eq]
      apply Matrix.PosDef.posSemidef
      rw [posDef_fromBlocks₂₂_iff hG2_pd]
      -- Compute (v fᵀ) G₂⁻¹ (v fᵀ)ᵀ = g⁻¹ • vvᵀ
      have hsch : Matrix.vecMulVec v f * G₂⁻¹ * (Matrix.vecMulVec v f)ᵀ = g⁻¹ • Matrix.vecMulVec v v := by
        rw [hG2_inv]
        have h1 : (g⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) *ᵥ f = g⁻¹ • f := by
          have hff : Matrix.vecMulVec f f *ᵥ f = f := by
            rw [vecMulVec_mulVec_eq, hf_unit, one_smul]
          simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hff]
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
          Matrix.smul_apply, smul_eq_mul]
        have h2 : ∑ k, (∑ m, v i * f m * (g⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) m k) * (v j * f k) =
            (v i * v j) * (f ⬝ᵥ ((g⁻¹ • Matrix.vecMulVec f f + (2 : ℝ) • (1 - Matrix.vecMulVec f f)) *ᵥ f)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
        rw [h2, h1, dotProduct_smul, smul_eq_mul, hf_unit, mul_one]; ring
      rw [hsch]
      have : G₁ - g⁻¹ • Matrix.vecMulVec v v = κ • 1 := by simp only [G₁]; abel
      rw [this]; exact posDef_smul_one hκ_pos

/-- Theorem 2 (`thm:r1`), main part (`B₂ ≻ 0`):
If `rank S₁₂ ≤ 1` and `B` is a KKT point with `B₂ ≻ 0`, then `B` is a global minimizer
and `Rsum = RBT S D₁ D₂ = (1/2) f(B)`. -/
theorem theorem_rankOne_of_B2_posDef {d₁ d₂ : ℕ}
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {Rsum : ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hr : HasRankLeOne S.toBlocks₁₂)
    (hkkt : IsKKT S D₁ D₂ B) (hB2 : B.toBlocks₂₂.PosDef)
    (hop : OperationalSumRate S D₁ D₂ Rsum) :
    Rsum = RBT S D₁ D₂ ∧ RBT S D₁ D₂ = (1 / 2 : ℝ) * gaussianObj S B ∧
      IsGlobalMinimizer S D₁ D₂ B := by
  rcases hkkt with ⟨L, M, hkktW⟩
  obtain ⟨T₁, T₂, nk, _, _, hTET, _, hTM, hpull⟩ := exists_normalized_kkt_and_cert_pullback hS hkktW
  -- Show E₁₂ has rank ≤ 1, hence nk.C has rank ≤ 1
  have hSinv_r : HasRankLeOne S⁻¹.toBlocks₁₂ := hasRankLeOne_inv_toBlocks₁₂ hS hr
  have hP_r : HasRankLeOne (S⁻¹ + B).toBlocks₁₂ := by
    have : (S⁻¹ + B).toBlocks₁₂ = S⁻¹.toBlocks₁₂ := by
      ext i j
      have := congrFun (congrFun hkktW.1.1.1 i) j
      simp [Matrix.toBlocks₁₂] at this ⊢; exact this
    rw [this]; exact hSinv_r
  have hP : (S⁻¹ + B).PosDef := posDef_add_posSemidef (posDef_inv hS) hkktW.1.2.1
  have hE_r : HasRankLeOne (S⁻¹ + B)⁻¹.toBlocks₁₂ := hasRankLeOne_inv_toBlocks₁₂ hP hP_r
  have hC_r : HasRankLeOne nk.C := by
    have hC_eq : nk.C = T₁ * (S⁻¹ + B)⁻¹.toBlocks₁₂ * T₂ᵀ := by
      have h1 := congrArg Matrix.toBlocks₁₂ hTET
      conv_lhs at h1 => rw [← Matrix.fromBlocks_toBlocks ((S⁻¹ + B)⁻¹)]
      simpa [NormalizedKKT.E, normE, blockDiag, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply] using h1.symm
    rw [hC_eq]
    exact hasRankLeOne_mul_right (hasRankLeOne_mul_left _ hE_r) _
  -- M₂ * B₂ = 0 and B₂ ≻ 0 ⇒ M₂ = 0 ⇒ nk.M₂ = 0
  have hM2_zero : M.toBlocks₂₂ = 0 := by
    have hMB := hkktW.2.2.2.2.2.2.2.2.2
    calc M.toBlocks₂₂ = (M.toBlocks₂₂ * B.toBlocks₂₂) * B.toBlocks₂₂⁻¹ := by
          rw [Matrix.mul_assoc, posDef_mul_inv_cancel hB2, Matrix.mul_one]
      _ = 0 := by rw [hMB, Matrix.zero_mul]
  have hnkM2_zero : nk.M₂ = 0 := by
    have h1 := congrArg Matrix.toBlocks₂₂ hTM
    have h2 : (blockDiag T₁ T₂ * M * (blockDiag T₁ T₂)ᵀ).toBlocks₂₂ = T₂ * M.toBlocks₂₂ * T₂ᵀ := by
      conv_lhs => rw [hkktW.2.2.2.1.eq_blockDiag]
      simp [blockDiag, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    rw [h2, hM2_zero, Matrix.mul_zero, Matrix.zero_mul] at h1
    simpa [NormalizedKKT.M, blockDiag] using h1.symm
  obtain ⟨M'_n, G_n, hcert_n⟩ := exists_dualCert_rankOne_normalized nk hC_r hnkM2_zero
  have hcert := hpull M'_n G_n hcert_n
  have hBdd : BddBelow (gaussianObj S '' {B' | IsGaussianFeasible S D₁ D₂ B'}) := by
    refine ⟨0, ?_⟩; rintro v ⟨B', hB', rfl⟩; exact gaussianObj_nonneg hS hB'.2.1
  exact dualCert_sumRate_optimal hS hkktW hcert (RBT_strict_eq_RBT hS hD₁ hD₂) hBdd hop

/-- Theorem 2 (`thm:r1`), corollary for `D₂ ≺ Cov(X₂ | X₁) = (S⁻¹₂₂)⁻¹`:
Whenever `rank S₁₂ ≤ 1` and `D₂ ≺ (S⁻¹₂₂)⁻¹`, `Rsum = RBT S D₁ D₂` unconditionally. -/
theorem theorem_rankOne_of_D2_lt_condCov {d₁ d₂ : ℕ}
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Rsum : ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hr : HasRankLeOne S.toBlocks₁₂)
    (hD2_lt : ((S⁻¹.toBlocks₂₂)⁻¹ - D₂).PosDef)
    (hop : OperationalSumRate S D₁ D₂ Rsum) :
    Rsum = RBT S D₁ D₂ := by
  obtain ⟨Bopt, hBopt_feas, hBopt_min⟩ := gaussianProgram_exists_globalMinimizer hS hD₁ hD₂
  have hBopt_loc : IsLocalMinimizer S D₁ D₂ Bopt :=
    ⟨hBopt_feas, Set.univ, Filter.univ_mem, fun B' _ hB' => hBopt_min B' hB'⟩
  have hBopt_kkt : IsKKT S D₁ D₂ Bopt := isKKT_of_isLocalMinimizer hS hD₁ hD₂ hBopt_loc
  have hB2 : Bopt.toBlocks₂₂.PosDef := posDef_B2_of_D2_lt_condCov hS hD₂ hD2_lt hBopt_feas
  exact (theorem_rankOne_of_B2_posDef hS hD₁ hD₂ hr hBopt_kkt hB2 hop).1

/-- Theorem 2 (`thm:r1`), symmetric case (`B₁ ≻ 0`):
If `rank S₁₂ ≤ 1` and `B` is a KKT point with `B₁ ≻ 0`, then `B` is a global minimizer
and `Rsum = RBT S D₁ D₂ = (1/2) f(B)`. -/
theorem theorem_rankOne_of_B1_posDef {d₁ d₂ : ℕ}
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {Rsum : ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hr : HasRankLeOne S.toBlocks₁₂)
    (hkkt : IsKKT S D₁ D₂ B) (hB1 : B.toBlocks₁₁.PosDef)
    (hop : OperationalSumRate S D₁ D₂ Rsum) :
    Rsum = RBT S D₁ D₂ ∧ RBT S D₁ D₂ = (1 / 2 : ℝ) * gaussianObj S B ∧
      IsGlobalMinimizer S D₁ D₂ B := by
  rcases hkkt with ⟨L, M, hkktW⟩
  -- Swap terminals and build dual certificate via `exists_dualCert_rankOne_normalized`
  have hSs : (swapBlocks S).PosDef := swapBlocks_posDef hS
  have hP : (S⁻¹ + B).PosDef := posDef_add_posSemidef (posDef_inv hS) hkktW.1.2.1
  have hPs_eq : (swapBlocks S)⁻¹ + swapBlocks B = swapBlocks (S⁻¹ + B) := by
    rw [← swapBlocks_inv hS, ← swapBlocks_add]
  have hEs_eq : ((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ = swapBlocks (S⁻¹ + B)⁻¹ := by
    rw [hPs_eq, ← swapBlocks_inv hP]
  have hkkt_s : IsKKTWith (swapBlocks S) D₂ D₁ (swapBlocks B) (swapBlocks L) (swapBlocks M) := by
    obtain ⟨⟨hBbd, hBpsd, hD1, hD2⟩, hLbd, hLpsd, hMbd, hMpsd, hstat, hL1c, hL2c, hM1c, hM2c⟩ := hkktW
    refine ⟨⟨swapBlocks_isBlockDiag hBbd, swapBlocks_posSemidef hBpsd, ?_, ?_⟩,
      swapBlocks_isBlockDiag hLbd, swapBlocks_posSemidef hLpsd,
      swapBlocks_isBlockDiag hMbd, swapBlocks_posSemidef hMpsd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEs_eq]; exact hD2
    · rw [hEs_eq]; exact hD1
    · rw [hEs_eq, ← swapBlocks_mul, ← swapBlocks_mul, ← swapBlocks_bd, ← swapBlocks_add,
        hstat, swapBlocks_bd]
    · rw [hEs_eq]; exact hL2c
    · rw [hEs_eq]; exact hL1c
    · exact hM2c
    · exact hM1c
  have hr_s : HasRankLeOne (swapBlocks S).toBlocks₁₂ := by
    have h21 : (swapBlocks S).toBlocks₁₂ = S.toBlocks₁₂ᵀ := by
      ext i j
      have := congrFun (congrFun (posDef_isSymm hS) (Sum.inr i)) (Sum.inl j)
      simpa [swapBlocks, Matrix.toBlocks₁₂] using this.symm
    rw [h21]; exact hasRankLeOne_transpose hr
  obtain ⟨T₁, T₂, nk, _, _, hTET, _, hTM, hpull⟩ := exists_normalized_kkt_and_cert_pullback hSs hkkt_s
  have hSinv_r : HasRankLeOne (swapBlocks S)⁻¹.toBlocks₁₂ := hasRankLeOne_inv_toBlocks₁₂ hSs hr_s
  have hP_r : HasRankLeOne ((swapBlocks S)⁻¹ + swapBlocks B).toBlocks₁₂ := by
    have : ((swapBlocks S)⁻¹ + swapBlocks B).toBlocks₁₂ = (swapBlocks S)⁻¹.toBlocks₁₂ := by
      ext i j
      have := congrFun (congrFun hkkt_s.1.1.1 i) j
      simp [Matrix.toBlocks₁₂] at this ⊢; exact this
    rw [this]; exact hSinv_r
  have hPs : ((swapBlocks S)⁻¹ + swapBlocks B).PosDef :=
    posDef_add_posSemidef (posDef_inv hSs) hkkt_s.1.2.1
  have hE_r : HasRankLeOne ((swapBlocks S)⁻¹ + swapBlocks B)⁻¹.toBlocks₁₂ :=
    hasRankLeOne_inv_toBlocks₁₂ hPs hP_r
  have hC_r : HasRankLeOne nk.C := by
    have hC_eq : nk.C = T₁ * ((swapBlocks S)⁻¹ + swapBlocks B)⁻¹.toBlocks₁₂ * T₂ᵀ := by
      have h1 := congrArg Matrix.toBlocks₁₂ hTET
      conv_lhs at h1 => rw [← Matrix.fromBlocks_toBlocks (((swapBlocks S)⁻¹ + swapBlocks B)⁻¹)]
      simpa [NormalizedKKT.E, normE, blockDiag, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply] using h1.symm
    rw [hC_eq]
    exact hasRankLeOne_mul_right (hasRankLeOne_mul_left _ hE_r) _
  have hM2_zero : (swapBlocks M).toBlocks₂₂ = 0 := by
    have hMB : (swapBlocks M).toBlocks₂₂ * (swapBlocks B).toBlocks₂₂ = 0 := hkkt_s.2.2.2.2.2.2.2.2.2
    have hBs2 : (swapBlocks B).toBlocks₂₂.PosDef := hB1
    calc (swapBlocks M).toBlocks₂₂ =
          ((swapBlocks M).toBlocks₂₂ * (swapBlocks B).toBlocks₂₂) * (swapBlocks B).toBlocks₂₂⁻¹ := by
          rw [Matrix.mul_assoc, posDef_mul_inv_cancel hBs2, Matrix.mul_one]
      _ = 0 := by rw [hMB, Matrix.zero_mul]
  have hnkM2_zero : nk.M₂ = 0 := by
    have h1 := congrArg Matrix.toBlocks₂₂ hTM
    have h2 : (blockDiag T₁ T₂ * swapBlocks M * (blockDiag T₁ T₂)ᵀ).toBlocks₂₂ =
        T₂ * (swapBlocks M).toBlocks₂₂ * T₂ᵀ := by
      conv_lhs => rw [hkkt_s.2.2.2.1.eq_blockDiag]
      simp [blockDiag, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    rw [h2, hM2_zero, Matrix.mul_zero, Matrix.zero_mul] at h1
    simpa [NormalizedKKT.M, blockDiag] using h1.symm
  obtain ⟨M'_n, G_n, hcert_n⟩ := exists_dualCert_rankOne_normalized nk hC_r hnkM2_zero
  obtain ⟨hM'psd, hbdM', hGbd, hGpd, hEGpd, hCertPsd⟩ := hpull M'_n G_n hcert_n
  have hcert : IsDualCert (S⁻¹ + B)⁻¹ L M
      (swapBlocks ((blockDiag T₁ T₂)⁻¹ * M'_n * (blockDiag T₁ T₂)⁻¹ᵀ))
      (swapBlocks ((blockDiag T₁ T₂)⁻¹ * G_n * (blockDiag T₁ T₂)⁻¹ᵀ)) := by
    refine ⟨swapBlocks_posSemidef hM'psd, ?_, swapBlocks_isBlockDiag hGbd,
      swapBlocks_posDef hGpd, ?_, ?_⟩
    · rw [← swapBlocks_bd, hbdM', swapBlocks_involutive]
    · have h1 : (S⁻¹ + B)⁻¹ - swapBlocks ((blockDiag T₁ T₂)⁻¹ * G_n * (blockDiag T₁ T₂)⁻¹ᵀ) =
          swapBlocks (((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ -
            (blockDiag T₁ T₂)⁻¹ * G_n * (blockDiag T₁ T₂)⁻¹ᵀ) := by
        rw [hEs_eq, swapBlocks_sub, swapBlocks_involutive]
      rw [h1]; exact swapBlocks_posDef hEGpd
    · have h1 : (S⁻¹ + B)⁻¹ * L * (S⁻¹ + B)⁻¹ +
            swapBlocks ((blockDiag T₁ T₂)⁻¹ * M'_n * (blockDiag T₁ T₂)⁻¹ᵀ) -
            (S⁻¹ + B)⁻¹ + swapBlocks ((blockDiag T₁ T₂)⁻¹ * G_n * (blockDiag T₁ T₂)⁻¹ᵀ) =
          swapBlocks (((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ * swapBlocks L *
            ((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ +
            (blockDiag T₁ T₂)⁻¹ * M'_n * (blockDiag T₁ T₂)⁻¹ᵀ -
            ((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ +
            (blockDiag T₁ T₂)⁻¹ * G_n * (blockDiag T₁ T₂)⁻¹ᵀ) := by
        rw [hEs_eq, swapBlocks_add, swapBlocks_sub, swapBlocks_add, swapBlocks_involutive]
        congr 3
        rw [swapBlocks_mul, swapBlocks_mul, swapBlocks_involutive, swapBlocks_involutive]
      rw [h1]; exact swapBlocks_posSemidef hCertPsd
  have hBdd : BddBelow (gaussianObj S '' {B' | IsGaussianFeasible S D₁ D₂ B'}) := by
    refine ⟨0, ?_⟩; rintro v ⟨B', hB', rfl⟩; exact gaussianObj_nonneg hS hB'.2.1
  exact dualCert_sumRate_optimal hS hkktW hcert (RBT_strict_eq_RBT hS hD₁ hD₂) hBdd hop

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
