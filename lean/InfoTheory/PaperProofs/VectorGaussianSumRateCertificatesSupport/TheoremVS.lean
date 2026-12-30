import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.MatrixHelpers
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaCube
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaC1
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaSandwich
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaDist
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.PropCert
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaGauss

/-!
# Theorem 1 (`thm:vs`): Vector–scalar Gaussian two-terminal sum-rate optimality

Matches Theorem 1 of `paper/vector-gaussian-sum-rate-certificates/main.tex`:
Whenever `d₂ = 1` (or symmetrically `d₁ = 1`), for every `S ≻ 0`, `D₁ ≻ 0`, `D₂ ≻ 0`,
`R_sum(D₁, D₂) = R_BT(D₁, D₂)` and every KKT point of (1) is a global minimizer.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

/-- Triangle inequality for `vecNorm`. -/
lemma vecNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    vecNorm (x + y) ≤ vecNorm x + vecNorm y := by
  unfold vecNorm
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have hxy : 0 ≤ (x + y) ⬝ᵥ (x + y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hcs : x ⬝ᵥ y ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
    have hsq : (x ⬝ᵥ y) ^ 2 ≤ (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
      exact dotProduct_sq_le_mul x y
    nlinarith [mul_nonneg (Real.sqrt_nonneg (x ⬝ᵥ x)) (Real.sqrt_nonneg (y ⬝ᵥ y))]
  have hsq : (x + y) ⬝ᵥ (x + y) ≤ (Real.sqrt (x ⬝ᵥ x) + Real.sqrt (y ⬝ᵥ y)) ^ 2 := by
    have hexp : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
      simp only [dotProduct_add, add_dotProduct, dotProduct_comm y x]; ring
    rw [hexp]
    have h1 : (Real.sqrt (x ⬝ᵥ x) + Real.sqrt (y ⬝ᵥ y)) ^ 2 =
        x ⬝ᵥ x + 2 * (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) + y ⬝ᵥ y := by
      have := Real.sq_sqrt hx; have := Real.sq_sqrt hy; nlinarith
    linarith
  nlinarith [Real.sq_sqrt hxy, Real.sqrt_nonneg ((x + y) ⬝ᵥ (x + y)),
    Real.sqrt_nonneg (x ⬝ᵥ x), Real.sqrt_nonneg (y ⬝ᵥ y)]

lemma vecNorm_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin d → ℝ) :
    vecNorm (c • x) = c * vecNorm x := by
  unfold vecNorm
  have h1 : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
    simp [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Every `Y ∈ nk.VSet` satisfies `‖Y‖ ≤ 1` when `d₂ = 1`. -/
lemma vecNorm_le_one_of_mem_VSet {d₁ : ℕ} (nk : NormalizedKKT d₁ 1)
    {Y : Matrix (Fin d₁) (Fin 1) ℝ} (hY : Y ∈ nk.VSet) :
    vecNorm (fun i => Y i 0) ≤ 1 := by
  -- Q(Y) = E L E + M' ≽ 0, so (y, -1)ᵀ Q(Y) (y, -1) = 1 - yᵀ y + ... ≥ 0!
  -- Even simpler: (y, -1)ᵀ Q(Y) (y, -1) = yᵀ y - 2 yᵀ y + 1 = 1 - yᵀ y ≥ 0!
  have hQ_psd : (normQ Y).PosSemidef := by
    have hELE : (nk.E * nk.L * nk.E).PosSemidef := by
      have hLpsd : nk.L.PosSemidef := blockDiag_posSemidef_iff.mpr ⟨nk.hL₁, nk.hL₂⟩
      have h := posSemidef_congr hLpsd nk.E
      have hEt : nk.Eᵀ = nk.E := posDef_isSymm nk.hE
      rwa [hEt] at h
    have hsum : normQ Y = nk.E * nk.L * nk.E +
        Matrix.fromBlocks nk.M₁ (Y - nk.c1) (Y - nk.c1)ᵀ nk.M₂ := by
      have hELE_eq : nk.E * nk.L * nk.E = Matrix.fromBlocks
          (nk.L₁ + nk.C * nk.L₂ * nk.Cᵀ) nk.c1 nk.c1ᵀ (nk.L₂ + nk.Cᵀ * nk.L₁ * nk.C) := by
        have hL1t : nk.L₁ᵀ = nk.L₁ := posSemidef_isSymm nk.hL₁
        have hL2t : nk.L₂ᵀ = nk.L₂ := posSemidef_isSymm nk.hL₂
        simp only [NormalizedKKT.E, normE, NormalizedKKT.L, blockDiag, Matrix.fromBlocks_multiply,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
        congr 1
        · simp [NormalizedKKT.c1, hL1t, hL2t]
        · simp [Matrix.mul_assoc, add_comm]
      rw [hELE_eq]
      ext i j; cases i <;> cases j <;>
        simp [normQ, NormalizedKKT.M₁, NormalizedKKT.M₂]
    rw [hsum]
    exact hELE.add hY
  set y : Fin d₁ → ℝ := fun i => Y i 0
  have hq := hQ_psd.dotProduct_mulVec_nonneg (Sum.elim y (fun _ => (-1 : ℝ)))
  have hexp : (Sum.elim y (fun _ => (-1 : ℝ))) ⬝ᵥ (normQ Y *ᵥ Sum.elim y (fun _ => (-1 : ℝ))) =
      1 - y ⬝ᵥ y := by
    simp only [normQ, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.transpose_apply]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_neg, mul_one, neg_mul, neg_neg, y]
    have hsum1 : ∑ i : Fin d₁, Y i 0 * (Y i 0 + -Y i 0) = 0 := by simp
    rw [hsum1, zero_add]
    have hsum2 : -(∑ x : Fin d₁, Y x 0 * Y x 0 + -1) = 1 - ∑ x : Fin d₁, Y x 0 * Y x 0 := by ring
    exact hsum2
  have hle : y ⬝ᵥ y ≤ 1 := by
    have : 0 ≤ 1 - y ⬝ᵥ y := by simpa [star_trivial, hexp] using hq
    linarith
  unfold vecNorm
  exact (Real.sqrt_le_iff).mpr ⟨zero_le_one, by simpa using hle⟩

/-- Existence of a dual certificate at every KKT point when `d₂ = 1`. -/
theorem exists_dualCert_of_isKKT_d2_eq_one {d₁ : ℕ}
    {S : Matrix (Fin d₁ ⊕ Fin 1) (Fin d₁ ⊕ Fin 1) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin 1) (Fin 1) ℝ}
    {B L M : Matrix (Fin d₁ ⊕ Fin 1) (Fin d₁ ⊕ Fin 1) ℝ}
    (hS : S.PosDef) (hkkt : IsKKTWith S D₁ D₂ B L M) :
    ∃ M' G, IsDualCert (S⁻¹ + B)⁻¹ L M M' G := by
  obtain ⟨T₁, T₂, nk, _, _, _, _, _, hpull⟩ := exists_normalized_kkt_and_cert_pullback hS hkkt
  obtain ⟨hσ1, Y₁, hY₁_mem, hY₁_dist⟩ := exists_mem_VSet_dist_le_deltaSigma nk
  set c : Fin d₁ → ℝ := fun i => nk.C i 0
  set σ : ℝ := vecNorm c
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hδ_lt : deltaSigma σ < 1 := deltaSigma_lt_one hσ0 hσ1
  have hY₁_d_lt : vecNorm (fun i => Y₁ i 0 - 2 * c i) < 1 := lt_of_le_of_lt hY₁_dist hδ_lt
  have hY₁_n_le : vecNorm (fun i => Y₁ i 0) ≤ 1 := vecNorm_le_one_of_mem_VSet nk hY₁_mem
  have hc1_n_lt : vecNorm (fun i => nk.c1 i 0) < 1 := vecNorm_c1_lt_one nk
  have hc1_mem : nk.c1 ∈ nk.VSet := by
    unfold NormalizedKKT.VSet
    rw [Set.mem_setOf_eq, sub_self, Matrix.transpose_zero]
    exact blockDiag_posSemidef_iff.mpr ⟨nk.hM₁, nk.hM₂⟩
  -- Pick small θ ∈ (0, 1) so Y_θ = (1 - θ) • Y₁ + θ • c₁ satisfies ‖Y_θ‖ < 1 and ‖Y_θ - 2C‖ < 1
  set d1 := vecNorm (fun i => Y₁ i 0 - 2 * c i)
  set d2 := vecNorm (fun i => nk.c1 i 0 - 2 * c i)
  have hd2_nn : 0 ≤ d2 := Real.sqrt_nonneg _
  set θ := min (1 / 2 : ℝ) ((1 - d1) / (2 * (d2 + 1)))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set Yθ : Matrix (Fin d₁) (Fin 1) ℝ := (1 - θ) • Y₁ + θ • nk.c1
  have hYθ_mem : Yθ ∈ nk.VSet := by
    unfold NormalizedKKT.VSet
    rw [Set.mem_setOf_eq]
    have hsplit : Matrix.fromBlocks nk.M₁ (Yθ - nk.c1) (Yθ - nk.c1)ᵀ nk.M₂ =
        (1 - θ) • Matrix.fromBlocks nk.M₁ (Y₁ - nk.c1) (Y₁ - nk.c1)ᵀ nk.M₂ +
        θ • Matrix.fromBlocks nk.M₁ (nk.c1 - nk.c1) (nk.c1 - nk.c1)ᵀ nk.M₂ := by
      ext i j; cases i <;> cases j <;>
        simp only [Yθ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] <;> ring
    rw [hsplit]
    exact (hY₁_mem.smul (by linarith)).add (hc1_mem.smul hθ0.le)
  have hYθ_1 : vecNorm (fun i => Yθ i 0) < 1 := by
    have heq : (fun i => Yθ i 0) = (1 - θ) • (fun i => Y₁ i 0) + θ • (fun i => nk.c1 i 0) := by
      ext i; simp [Yθ]
    rw [heq]
    have htri := vecNorm_add_le ((1 - θ) • (fun i => Y₁ i 0)) (θ • (fun i => nk.c1 i 0))
    rw [vecNorm_smul (by linarith), vecNorm_smul hθ0.le] at htri
    nlinarith
  have hYθ_2 : vecNorm (fun i => Yθ i 0 - 2 * nk.C i 0) < 1 := by
    have heq : (fun i => Yθ i 0 - 2 * nk.C i 0) =
        (1 - θ) • (fun i => Y₁ i 0 - 2 * c i) + θ • (fun i => nk.c1 i 0 - 2 * c i) := by
      ext i; simp [Yθ, c]; ring
    rw [heq]
    have htri := vecNorm_add_le ((1 - θ) • (fun i => Y₁ i 0 - 2 * c i))
      (θ • (fun i => nk.c1 i 0 - 2 * c i))
    rw [vecNorm_smul (by linarith), vecNorm_smul hθ0.le] at htri
    have hd1_nn : 0 ≤ d1 := Real.sqrt_nonneg _
    have hd2_nn : 0 ≤ d2 := Real.sqrt_nonneg _
    have hθd2 : θ * d2 ≤ (1 - d1) / 2 := by
      calc θ * d2 ≤ ((1 - d1) / (2 * (d2 + 1))) * d2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hd2_nn
        _ ≤ ((1 - d1) / (2 * (d2 + 1))) * (d2 + 1) := by
            apply mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
        _ = (1 - d1) / 2 := by field_simp [show d2 + 1 ≠ 0 by linarith]
    nlinarith
  obtain ⟨M'_n, G_n, hcert_n⟩ := exists_dualCert_of_lens nk hYθ_mem hYθ_1 hYθ_2
  exact ⟨_, _, hpull M'_n G_n hcert_n⟩

/-- Theorem 1 (`thm:vs`), `d₂ = 1`:
For every `S ≻ 0`, `D₁ ≻ 0`, `D₂ ≻ 0`:
1. `Rsum = RBT S D₁ D₂` (Gaussian Berger–Tung coding achieves the minimum sum rate);
2. Every KKT point `B` of the Gaussian program (1) is a global minimizer with `(1/2) f(B) = RBT`. -/
theorem theorem_vector_scalar_d2 {d₁ : ℕ}
    {S : Matrix (Fin d₁ ⊕ Fin 1) (Fin d₁ ⊕ Fin 1) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin 1) (Fin 1) ℝ}
    {Rsum : ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hop : OperationalSumRate S D₁ D₂ Rsum) :
    Rsum = RBT S D₁ D₂ ∧
    ∀ B, IsKKT S D₁ D₂ B →
      IsGlobalMinimizer S D₁ D₂ B ∧ RBT S D₁ D₂ = (1 / 2 : ℝ) * gaussianObj S B := by
  have hBdd : BddBelow (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B}) := by
    refine ⟨0, ?_⟩; rintro v ⟨B, hB, rfl⟩; exact gaussianObj_nonneg hS hB.2.1
  have hRBT_eq := RBT_strict_eq_RBT hS hD₁ hD₂
  have hKKT_global : ∀ B, IsKKT S D₁ D₂ B →
      Rsum = RBT S D₁ D₂ ∧ RBT S D₁ D₂ = (1 / 2 : ℝ) * gaussianObj S B ∧
      IsGlobalMinimizer S D₁ D₂ B := by
    rintro B ⟨L, M, hkkt⟩
    obtain ⟨M', G, hcert⟩ := exists_dualCert_of_isKKT_d2_eq_one hS hkkt
    exact dualCert_sumRate_optimal hS hkkt hcert hRBT_eq hBdd hop
  obtain ⟨Bopt, hBopt_feas, hBopt_min⟩ := gaussianProgram_exists_globalMinimizer hS hD₁ hD₂
  have hBopt_loc : IsLocalMinimizer S D₁ D₂ Bopt :=
    ⟨hBopt_feas, Set.univ, Filter.univ_mem, fun B' _ hB' => hBopt_min B' hB'⟩
  have hBopt_kkt : IsKKT S D₁ D₂ Bopt := isKKT_of_isLocalMinimizer hS hD₁ hD₂ hBopt_loc
  exact ⟨(hKKT_global Bopt hBopt_kkt).1, fun B hB =>
    ⟨(hKKT_global B hB).2.2, (hKKT_global B hB).2.1⟩⟩

/-- Swap equivalence on block matrices `Fin d₁ ⊕ Fin d₂ → Fin d₂ ⊕ Fin d₁`. -/
def swapBlocks {d₁ d₂ : ℕ} (X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    Matrix (Fin d₂ ⊕ Fin d₁) (Fin d₂ ⊕ Fin d₁) ℝ :=
  X.submatrix (Equiv.sumComm (Fin d₂) (Fin d₁)) (Equiv.sumComm (Fin d₂) (Fin d₁))

lemma swapBlocks_involutive {d₁ d₂ : ℕ} (X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    swapBlocks (swapBlocks X) = X := by
  ext i j; cases i <;> cases j <;> rfl

lemma swapBlocks_mul {d₁ d₂ : ℕ} (X Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    swapBlocks (X * Y) = swapBlocks X * swapBlocks Y := by
  ext i j
  simp only [swapBlocks, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
  cases i <;> cases j <;> simp [add_comm]

lemma swapBlocks_add {d₁ d₂ : ℕ} (X Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    swapBlocks (X + Y) = swapBlocks X + swapBlocks Y := by
  ext i j; rfl

lemma swapBlocks_sub {d₁ d₂ : ℕ} (X Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    swapBlocks (X - Y) = swapBlocks X - swapBlocks Y := by
  ext i j; rfl

lemma swapBlocks_posDef {d₁ d₂ : ℕ} {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : X.PosDef) : (swapBlocks X).PosDef :=
  hX.submatrix (Equiv.sumComm (Fin d₂) (Fin d₁)).injective

lemma swapBlocks_posSemidef {d₁ d₂ : ℕ} {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : X.PosSemidef) : (swapBlocks X).PosSemidef :=
  hX.submatrix (Equiv.sumComm (Fin d₂) (Fin d₁))

lemma swapBlocks_inv {d₁ d₂ : ℕ} {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : X.PosDef) : swapBlocks X⁻¹ = (swapBlocks X)⁻¹ := by
  have hXs : (swapBlocks X).PosDef := swapBlocks_posDef hX
  have hmul : swapBlocks X * swapBlocks X⁻¹ = 1 := by
    rw [← swapBlocks_mul, posDef_mul_inv_cancel hX]
    ext i j; cases i <;> cases j <;> simp [swapBlocks, Matrix.one_apply]
  calc swapBlocks X⁻¹ = (swapBlocks X)⁻¹ * (swapBlocks X * swapBlocks X⁻¹) := by
        rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hXs, Matrix.one_mul]
    _ = (swapBlocks X)⁻¹ := by rw [hmul, Matrix.mul_one]

lemma swapBlocks_isBlockDiag {d₁ d₂ : ℕ} {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : IsBlockDiag X) : IsBlockDiag (swapBlocks X) := by
  constructor <;> ext i j
  · have := congrFun (congrFun hX.2 i) j; simpa [swapBlocks, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using this
  · have := congrFun (congrFun hX.1 i) j; simpa [swapBlocks, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using this

lemma swapBlocks_bd {d₁ d₂ : ℕ} (X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    swapBlocks (bd X) = bd (swapBlocks X) := by
  ext i j; cases i <;> cases j <;> simp [swapBlocks, bd, blockDiag, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

/-- Existence of a dual certificate at every KKT point when `d₁ = 1` (by terminal symmetry). -/
theorem exists_dualCert_of_isKKT_d1_eq_one {d₂ : ℕ}
    {S : Matrix (Fin 1 ⊕ Fin d₂) (Fin 1 ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin 1) (Fin 1) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {B L M : Matrix (Fin 1 ⊕ Fin d₂) (Fin 1 ⊕ Fin d₂) ℝ}
    (hS : S.PosDef) (hkkt : IsKKTWith S D₁ D₂ B L M) :
    ∃ M' G, IsDualCert (S⁻¹ + B)⁻¹ L M M' G := by
  have hSs : (swapBlocks S).PosDef := swapBlocks_posDef hS
  have hP : (S⁻¹ + B).PosDef := posDef_add_posSemidef (posDef_inv hS) hkkt.1.2.1
  have hPs_eq : (swapBlocks S)⁻¹ + swapBlocks B = swapBlocks (S⁻¹ + B) := by
    rw [← swapBlocks_inv hS, ← swapBlocks_add]
  have hEs_eq : ((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ = swapBlocks (S⁻¹ + B)⁻¹ := by
    rw [hPs_eq, ← swapBlocks_inv hP]
  have hkkt_s : IsKKTWith (swapBlocks S) D₂ D₁ (swapBlocks B) (swapBlocks L) (swapBlocks M) := by
    obtain ⟨⟨hBbd, hBpsd, hD1, hD2⟩, hLbd, hLpsd, hMbd, hMpsd, hstat, hL1c, hL2c, hM1c, hM2c⟩ := hkkt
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
  obtain ⟨M'_s, G_s, hM'psd, hbdM', hGbd, hGpd, hEGpd, hCertPsd⟩ :=
    exists_dualCert_of_isKKT_d2_eq_one hSs hkkt_s
  refine ⟨swapBlocks M'_s, swapBlocks G_s, swapBlocks_posSemidef hM'psd, ?_,
    swapBlocks_isBlockDiag hGbd, swapBlocks_posDef hGpd, ?_, ?_⟩
  · rw [← swapBlocks_bd, hbdM', swapBlocks_involutive]
  · have : (S⁻¹ + B)⁻¹ - swapBlocks G_s = swapBlocks (((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ - G_s) := by
      rw [hEs_eq, swapBlocks_sub, swapBlocks_involutive]
    rw [this]; exact swapBlocks_posDef hEGpd
  · have : (S⁻¹ + B)⁻¹ * L * (S⁻¹ + B)⁻¹ + swapBlocks M'_s - (S⁻¹ + B)⁻¹ + swapBlocks G_s =
        swapBlocks (((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ * swapBlocks L *
          ((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ + M'_s - ((swapBlocks S)⁻¹ + swapBlocks B)⁻¹ + G_s) := by
      rw [hEs_eq, swapBlocks_add, swapBlocks_sub, swapBlocks_add, swapBlocks_mul, swapBlocks_mul,
        swapBlocks_involutive, swapBlocks_involutive]
    rw [this]; exact swapBlocks_posSemidef hCertPsd

/-- Theorem 1 (`thm:vs`), `d₁ = 1` (symmetric case):
For every `S ≻ 0`, `D₁ ≻ 0`, `D₂ ≻ 0`, `Rsum = RBT S D₁ D₂` and every KKT point is global. -/
theorem theorem_vector_scalar_d1 {d₂ : ℕ}
    {S : Matrix (Fin 1 ⊕ Fin d₂) (Fin 1 ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin 1) (Fin 1) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {Rsum : ℝ}
    (hS : S.PosDef) (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hop : OperationalSumRate S D₁ D₂ Rsum) :
    Rsum = RBT S D₁ D₂ ∧
    ∀ B, IsKKT S D₁ D₂ B →
      IsGlobalMinimizer S D₁ D₂ B ∧ RBT S D₁ D₂ = (1 / 2 : ℝ) * gaussianObj S B := by
  have hBdd : BddBelow (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B}) := by
    refine ⟨0, ?_⟩; rintro v ⟨B, hB, rfl⟩; exact gaussianObj_nonneg hS hB.2.1
  have hRBT_eq := RBT_strict_eq_RBT hS hD₁ hD₂
  have hKKT_global : ∀ B, IsKKT S D₁ D₂ B →
      Rsum = RBT S D₁ D₂ ∧ RBT S D₁ D₂ = (1 / 2 : ℝ) * gaussianObj S B ∧
      IsGlobalMinimizer S D₁ D₂ B := by
    rintro B ⟨L, M, hkkt⟩
    obtain ⟨M', G, hcert⟩ := exists_dualCert_of_isKKT_d1_eq_one hS hkkt
    exact dualCert_sumRate_optimal hS hkkt hcert hRBT_eq hBdd hop
  obtain ⟨Bopt, hBopt_feas, hBopt_min⟩ := gaussianProgram_exists_globalMinimizer hS hD₁ hD₂
  have hBopt_loc : IsLocalMinimizer S D₁ D₂ Bopt :=
    ⟨hBopt_feas, Set.univ, Filter.univ_mem, fun B' _ hB' => hBopt_min B' hB'⟩
  have hBopt_kkt : IsKKT S D₁ D₂ Bopt := isKKT_of_isLocalMinimizer hS hD₁ hD₂ hBopt_loc
  exact ⟨(hKKT_global Bopt hBopt_kkt).1, fun B hB =>
    ⟨(hKKT_global B hB).2.2, (hKKT_global B hB).2.1⟩⟩

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
