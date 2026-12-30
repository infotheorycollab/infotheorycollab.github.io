import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.MatrixHelpers

/-!
# Lemma 4 (`lem:c1`): Strict contraction `‖c₁‖ < 1` for normalized KKT data

Matches Lemma 4 of `paper/vector-gaussian-sum-rate-certificates/main.tex`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

/-- For normalized KKT data `(C, L, M)` and any unit vectors `x ∈ ℝ^{d₁}`, `y ∈ ℝ^{d₂}`,
`xᵀ c₁ y < 1`. -/
theorem dotProduct_c1_lt_one {d₁ d₂ : ℕ} (nk : NormalizedKKT d₁ d₂)
    {x : Fin d₁ → ℝ} {y : Fin d₂ → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    x ⬝ᵥ (nk.c1 *ᵥ y) < 1 := by
  set J := normJ nk.C
  set L := nk.L
  set M := nk.M
  set z : Fin d₁ ⊕ Fin d₂ → ℝ := Sum.elim x y
  have hz_sq : z ⬝ᵥ z = 2 := by
    simp [z, dotProduct, Fintype.sum_sum_type]
    have hx' : ∑ i, x i * x i = 1 := hx
    have hy' : ∑ j, y j * y j = 1 := hy
    linarith
  have hJt : Jᵀ = J := by
    ext i j; cases i <;> cases j <;> simp [J, normJ]
  have hLpsd : L.PosSemidef := blockDiag_posSemidef_iff.mpr ⟨nk.hL₁, nk.hL₂⟩
  have hLt : Lᵀ = L := posSemidef_isSymm hLpsd
  have hMpsd : M.PosSemidef := blockDiag_posSemidef_iff.mpr ⟨nk.hM₁, nk.hM₂⟩
  -- Key identities: L + J L J = 1 - M and zᵀ L J z = xᵀ c₁ y
  have hLJLJ : L + J * L * J = 1 - M := by
    have h1 : J * L * J = blockDiag (nk.C * nk.L₂ * nk.Cᵀ) (nk.Cᵀ * nk.L₁ * nk.C) := by
      simp [J, normJ, L, NormalizedKKT.L, blockDiag, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    rw [h1]
    ext i j; cases i <;> cases j <;>
      simp [L, M, NormalizedKKT.L, NormalizedKKT.M, NormalizedKKT.M₁, NormalizedKKT.M₂, blockDiag,
        Matrix.one_apply] <;>
      ring
  have hzLJz : z ⬝ᵥ ((L * J) *ᵥ z) = x ⬝ᵥ (nk.c1 *ᵥ y) := by
    have hLJ : L * J = Matrix.fromBlocks 0 (nk.L₁ * nk.C) (nk.L₂ * nk.Cᵀ) 0 := by
      simp [L, NormalizedKKT.L, J, normJ, blockDiag, Matrix.fromBlocks_multiply]
    rw [hLJ]
    have h1 : z ⬝ᵥ (Matrix.fromBlocks 0 (nk.L₁ * nk.C) (nk.L₂ * nk.Cᵀ) 0 *ᵥ z) =
        x ⬝ᵥ ((nk.L₁ * nk.C) *ᵥ y) + y ⬝ᵥ ((nk.L₂ * nk.Cᵀ) *ᵥ x) := by
      simp [z, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
    have h2 : y ⬝ᵥ ((nk.L₂ * nk.Cᵀ) *ᵥ x) = x ⬝ᵥ ((nk.C * nk.L₂) *ᵥ y) := by
      have hL2t : nk.L₂ᵀ = nk.L₂ := posSemidef_isSymm nk.hL₂
      calc y ⬝ᵥ ((nk.L₂ * nk.Cᵀ) *ᵥ x)
          = (nk.L₂ * nk.Cᵀ)ᵀ *ᵥ y ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ((nk.C * nk.L₂) *ᵥ y) ⬝ᵥ x := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hL2t]
        _ = x ⬝ᵥ ((nk.C * nk.L₂) *ᵥ y) := dotProduct_comm _ _
    rw [h1, h2, NormalizedKKT.c1, Matrix.add_mulVec, dotProduct_add]
  -- Quadratic inequality: 0 ≤ ((1 - J) z)ᵀ L ((1 - J) z) = zᵀ (1 - M) z - 2 zᵀ L J z
  have hquad : ((1 - J) *ᵥ z) ⬝ᵥ (L *ᵥ ((1 - J) *ᵥ z)) =
      2 - z ⬝ᵥ (M *ᵥ z) - 2 * (x ⬝ᵥ (nk.c1 *ᵥ y)) := by
    have hJzLz : (J *ᵥ z) ⬝ᵥ (L *ᵥ z) = z ⬝ᵥ ((L * J) *ᵥ z) := by
      calc (J *ᵥ z) ⬝ᵥ (L *ᵥ z) = (L *ᵥ z) ⬝ᵥ (J *ᵥ z) := dotProduct_comm _ _
        _ = (Jᵀ *ᵥ (L *ᵥ z)) ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ((J * L) *ᵥ z) ⬝ᵥ z := by rw [hJt, Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ ((J * L) *ᵥ z) := dotProduct_comm _ _
        _ = ((J * L)ᵀ *ᵥ z) ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = z ⬝ᵥ ((L * J) *ᵥ z) := by
            rw [Matrix.transpose_mul, hLt, hJt, dotProduct_comm]
    have hJzLJz : (J *ᵥ z) ⬝ᵥ (L *ᵥ (J *ᵥ z)) = z ⬝ᵥ ((J * L * J) *ᵥ z) := by
      calc (J *ᵥ z) ⬝ᵥ (L *ᵥ (J *ᵥ z)) = (L *ᵥ (J *ᵥ z)) ⬝ᵥ (J *ᵥ z) := dotProduct_comm _ _
        _ = (Jᵀ *ᵥ (L *ᵥ (J *ᵥ z))) ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ((J * L * J) *ᵥ z) ⬝ᵥ z := by rw [hJt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ ((J * L * J) *ᵥ z) := dotProduct_comm _ _
    have hexp : ((1 - J) *ᵥ z) ⬝ᵥ (L *ᵥ ((1 - J) *ᵥ z)) =
        z ⬝ᵥ ((L + J * L * J) *ᵥ z) - 2 * (z ⬝ᵥ ((L * J) *ᵥ z)) := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
        dotProduct_sub, sub_dotProduct, Matrix.add_mulVec, dotProduct_add,
        ← Matrix.mulVec_mulVec, hJzLz, hJzLJz]
      have h1 : z ⬝ᵥ (L *ᵥ (J *ᵥ z)) = z ⬝ᵥ ((L * J) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      rw [h1]; ring
    rw [hexp, hLJLJ, hzLJz, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hz_sq]
  have hLnn : 0 ≤ ((1 - J) *ᵥ z) ⬝ᵥ (L *ᵥ ((1 - J) *ᵥ z)) := by
    simpa using hLpsd.dotProduct_mulVec_nonneg ((1 - J) *ᵥ z)
  have hMnn : 0 ≤ z ⬝ᵥ (M *ᵥ z) := by
    simpa using hMpsd.dotProduct_mulVec_nonneg z
  have hle : x ⬝ᵥ (nk.c1 *ᵥ y) ≤ 1 := by linarith
  by_contra hnot
  have heq : x ⬝ᵥ (nk.c1 *ᵥ y) = 1 := le_antisymm hle (not_lt.mp hnot)
  have hM0 : z ⬝ᵥ (M *ᵥ z) = 0 := by linarith
  have hL0 : ((1 - J) *ᵥ z) ⬝ᵥ (L *ᵥ ((1 - J) *ᵥ z)) = 0 := by linarith
  have hMz : M *ᵥ z = 0 := (hMpsd.dotProduct_mulVec_zero_iff).mp (by simpa using hM0)
  have hL1Jz : L *ᵥ ((1 - J) *ᵥ z) = 0 :=
    (hLpsd.dotProduct_mulVec_zero_iff).mp (by simpa using hL0)
  set q := L *ᵥ z
  have hLJz_eq : L *ᵥ (J *ᵥ z) = q := by
    have : L *ᵥ z - L *ᵥ (J *ᵥ z) = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub] using hL1Jz
    exact (sub_eq_zero.mp this).symm
  have hz_eq : z = (1 + J) *ᵥ q := by
    have h1 : (L + J * L * J) *ᵥ z = z := by
      rw [hLJLJ, Matrix.sub_mulVec, Matrix.one_mulVec, hMz, sub_zero]
    calc z = (L + J * L * J) *ᵥ z := h1.symm
      _ = L *ᵥ z + J *ᵥ (L *ᵥ (J *ᵥ z)) := by
          simp [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      _ = q + J *ᵥ q := by rw [hLJz_eq]
      _ = (1 + J) *ᵥ q := by simp [Matrix.add_mulVec]
  have hL1J2q : L *ᵥ ((1 - J * J) *ᵥ q) = 0 := by
    have hprod : (1 - J) * (1 + J) = 1 - J * J := by
      simp [Matrix.sub_mul, Matrix.mul_add]
    calc L *ᵥ ((1 - J * J) *ᵥ q)
        = L *ᵥ (((1 - J) * (1 + J)) *ᵥ q) := by rw [hprod]
      _ = L *ᵥ ((1 - J) *ᵥ ((1 + J) *ᵥ q)) := by rw [← Matrix.mulVec_mulVec]
      _ = L *ᵥ ((1 - J) *ᵥ z) := by rw [← hz_eq]
      _ = 0 := hL1Jz
  have hq_quad : q ⬝ᵥ ((1 - J * J) *ᵥ q) = 0 := by
    calc q ⬝ᵥ ((1 - J * J) *ᵥ q)
        = ((1 - J * J) *ᵥ q) ⬝ᵥ (L *ᵥ z) := dotProduct_comm _ _
      _ = (Lᵀ *ᵥ ((1 - J * J) *ᵥ q)) ⬝ᵥ z := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (L *ᵥ ((1 - J * J) *ᵥ q)) ⬝ᵥ z := by rw [hLt]
      _ = 0 := by rw [hL1J2q, zero_dotProduct]
  -- 1 - J * J = blockDiag (1 - C Cᵀ) (1 - Cᵀ C) is PosDef because normE C = fromBlocks 1 C Cᵀ 1 is PosDef
  have h1J2_eq : 1 - J * J = blockDiag (1 - nk.C * nk.Cᵀ) (1 - nk.Cᵀ * nk.C) := by
    have hJ2 : J * J = blockDiag (nk.C * nk.Cᵀ) (nk.Cᵀ * nk.C) := by
      simp [J, normJ, blockDiag, Matrix.fromBlocks_multiply]
    rw [hJ2]
    ext i j; cases i <;> cases j <;> simp [blockDiag, Matrix.one_apply]
  have h1CCt : (1 - nk.C * nk.Cᵀ).PosDef := by
    have hpd := (posDef_fromBlocks₂₂_iff (A := (1 : Matrix (Fin d₁) (Fin d₁) ℝ))
      (B := nk.C) (D := (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) (by
        simpa using (posDef_smul_one (n := Fin d₂) one_pos))).mp nk.hE
    simpa [inv_one] using hpd
  have h1CtC : (1 - nk.Cᵀ * nk.C).PosDef := by
    have hpd := (posDef_fromBlocks₁₁_iff (A := (1 : Matrix (Fin d₁) (Fin d₁) ℝ))
      (B := nk.C) (D := (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) (by
        simpa using (posDef_smul_one (n := Fin d₁) one_pos))).mp nk.hE
    simpa [inv_one] using hpd
  have h1J2_pd : (1 - J * J).PosDef := by
    rw [h1J2_eq]
    exact blockDiag_posDef_iff.mpr ⟨h1CCt, h1CtC⟩
  have hq0 : q = 0 := by
    by_contra hqne
    have hpos : 0 < q ⬝ᵥ ((1 - J * J) *ᵥ q) := by simpa using h1J2_pd.dotProduct_mulVec_pos hqne
    linarith
  have hz0 : z = 0 := by rw [hz_eq, hq0, Matrix.mulVec_zero]
  have : z ⬝ᵥ z = 0 := by rw [hz0, dotProduct_zero]
  linarith

/-- Lemma 4 (`lem:c1`): `specNorm nk.c1 < 1` for all normalized KKT data. -/
theorem specNorm_c1_lt_one {d₁ d₂ : ℕ} (nk : NormalizedKKT d₁ d₂) :
    specNorm nk.c1 < 1 := by
  unfold specNorm
  set S : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :=
    {p | vecNorm p.1 ≤ 1 ∧ vecNorm p.2 ≤ 1}
  have hS_ne : S.Nonempty := ⟨(0, 0), by simp [S, vecNorm]⟩
  have hS_comp : IsCompact S := by
    have h1 : IsCompact {x : Fin d₁ → ℝ | vecNorm x ≤ 1} := by
      have hclosed : IsClosed {x : Fin d₁ → ℝ | vecNorm x ≤ 1} :=
        isClosed_le (Continuous.sqrt (by fun_prop)) continuous_const
      have hbdd : Bornology.IsBounded {x : Fin d₁ → ℝ | vecNorm x ≤ 1} := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, fun x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hsq : x ⬝ᵥ x ≤ 1 := by
          have := Real.sqrt_le_iff.mp hx
          linarith
        have hi : (x i) ^ 2 ≤ 1 := by
          calc (x i) ^ 2 = x i * x i := sq (x i)
            _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
            _ = x ⬝ᵥ x := rfl
            _ ≤ 1 := hsq
        rw [Real.norm_eq_abs]
        nlinarith [sq_abs (x i)]
      exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    have h2 : IsCompact {y : Fin d₂ → ℝ | vecNorm y ≤ 1} := by
      have hclosed : IsClosed {y : Fin d₂ → ℝ | vecNorm y ≤ 1} :=
        isClosed_le (Continuous.sqrt (by fun_prop)) continuous_const
      have hbdd : Bornology.IsBounded {y : Fin d₂ → ℝ | vecNorm y ≤ 1} := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, fun y hy => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hsq : y ⬝ᵥ y ≤ 1 := by
          have := Real.sqrt_le_iff.mp hy
          linarith
        have hi : (y i) ^ 2 ≤ 1 := by
          calc (y i) ^ 2 = y i * y i := sq (y i)
            _ ≤ ∑ j, y j * y j := Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
            _ = y ⬝ᵥ y := rfl
            _ ≤ 1 := hsq
        rw [Real.norm_eq_abs]
        nlinarith [sq_abs (y i)]
      exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    exact h1.prod h2
  set φ : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) → ℝ := fun p => p.1 ⬝ᵥ (nk.c1 *ᵥ p.2)
  have hφ_cont : ContinuousOn φ S := by
    refine Continuous.continuousOn ?_
    unfold φ
    fun_prop
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hφ_cont
  have hset_eq : {r : ℝ | ∃ (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ),
      vecNorm x ≤ 1 ∧ vecNorm y ≤ 1 ∧ r = x ⬝ᵥ (nk.c1 *ᵥ y)} = φ '' S := by
    ext r; constructor
    · rintro ⟨x, y, hx, hy, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨x, y, hx, hy, rfl⟩
  rw [hset_eq]
  have hsup_le : sSup (φ '' S) ≤ φ (x₀, y₀) := by
    refine csSup_le (hS_ne.image φ) ?_
    rintro r ⟨p, hp, rfl⟩
    exact hmax hp
  have hlt : φ (x₀, y₀) < 1 := by
    change x₀ ⬝ᵥ (nk.c1 *ᵥ y₀) < 1
    by_cases hx0 : x₀ ⬝ᵥ x₀ = 0
    · have : x₀ = 0 := by
        ext i
        have hle : x₀ i * x₀ i ≤ ∑ j, x₀ j * x₀ j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x₀ j)) (Finset.mem_univ i)
        have h0 : x₀ i * x₀ i = 0 := le_antisymm (by change ∑ j, x₀ j * x₀ j = 0 at hx0; linarith) (mul_self_nonneg _)
        exact mul_self_eq_zero.mp h0
      simp [this]
    · by_cases hy0 : y₀ ⬝ᵥ y₀ = 0
      · have : y₀ = 0 := by
          ext i
          have hle : y₀ i * y₀ i ≤ ∑ j, y₀ j * y₀ j :=
            Finset.single_le_sum (fun j _ => mul_self_nonneg (y₀ j)) (Finset.mem_univ i)
          have h0 : y₀ i * y₀ i = 0 := le_antisymm (by change ∑ j, y₀ j * y₀ j = 0 at hy0; linarith) (mul_self_nonneg _)
          exact mul_self_eq_zero.mp h0
        simp [this]
      · have hxpos : 0 < x₀ ⬝ᵥ x₀ :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x₀ i)) (Ne.symm hx0)
        have hypos : 0 < y₀ ⬝ᵥ y₀ :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y₀ i)) (Ne.symm hy0)
        have hnx_pos : 0 < vecNorm x₀ := Real.sqrt_pos.mpr hxpos
        have hny_pos : 0 < vecNorm y₀ := Real.sqrt_pos.mpr hypos
        set ux := (vecNorm x₀)⁻¹ • x₀
        set uy := (vecNorm y₀)⁻¹ • y₀
        have hux : ux ⬝ᵥ ux = 1 := by
          simp only [ux, dotProduct_smul, smul_dotProduct, smul_eq_mul, vecNorm]
          have hsq : Real.sqrt (x₀ ⬝ᵥ x₀) * Real.sqrt (x₀ ⬝ᵥ x₀) = x₀ ⬝ᵥ x₀ :=
            Real.mul_self_sqrt hxpos.le
          field_simp [hnx_pos.ne']
          linarith
        have huy : uy ⬝ᵥ uy = 1 := by
          simp only [uy, dotProduct_smul, smul_dotProduct, smul_eq_mul, vecNorm]
          have hsq : Real.sqrt (y₀ ⬝ᵥ y₀) * Real.sqrt (y₀ ⬝ᵥ y₀) = y₀ ⬝ᵥ y₀ :=
            Real.mul_self_sqrt hypos.le
          field_simp [hny_pos.ne']
          linarith
        have hunit := dotProduct_c1_lt_one nk hux huy
        have hscale : x₀ ⬝ᵥ (nk.c1 *ᵥ y₀) = (vecNorm x₀ * vecNorm y₀) * (ux ⬝ᵥ (nk.c1 *ᵥ uy)) := by
          simp only [ux, uy, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          field_simp [hnx_pos.ne', hny_pos.ne']
        rw [hscale]
        have hprod_le : vecNorm x₀ * vecNorm y₀ ≤ 1 := by nlinarith
        have hprod_pos : 0 < vecNorm x₀ * vecNorm y₀ := mul_pos hnx_pos hny_pos
        by_cases hval : 0 ≤ ux ⬝ᵥ (nk.c1 *ᵥ uy)
        · calc (vecNorm x₀ * vecNorm y₀) * (ux ⬝ᵥ (nk.c1 *ᵥ uy))
              ≤ 1 * (ux ⬝ᵥ (nk.c1 *ᵥ uy)) := by nlinarith
            _ < 1 := by linarith
        · nlinarith
  exact lt_of_le_of_lt hsup_le hlt

/-- Scalar `d₂ = 1` specialization of Lemma 4: the vector `c₁` has Euclidean norm `< 1`. -/
theorem vecNorm_c1_lt_one {d₁ : ℕ} (nk : NormalizedKKT d₁ 1) :
    vecNorm (fun i => nk.c1 i 0) < 1 := by
  set v : Fin d₁ → ℝ := fun i => nk.c1 i 0
  by_cases hv : v ⬝ᵥ v = 0
  · simp [vecNorm, hv]
  · have hvpos : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Ne.symm hv)
    have hnv : 0 < vecNorm v := Real.sqrt_pos.mpr hvpos
    set x := (vecNorm v)⁻¹ • v
    set y : Fin 1 → ℝ := fun _ => 1
    have hx : x ⬝ᵥ x = 1 := by
      simp only [x, dotProduct_smul, smul_dotProduct, smul_eq_mul, vecNorm]
      have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v :=
        Real.mul_self_sqrt hvpos.le
      field_simp [hnv.ne']
      linarith
    have hy : y ⬝ᵥ y = 1 := by simp [y, dotProduct]
    have hlt := dotProduct_c1_lt_one nk hx hy
    have heq : x ⬝ᵥ (nk.c1 *ᵥ y) = vecNorm v := by
      have hmv : nk.c1 *ᵥ y = v := by
        ext i; simp [Matrix.mulVec, dotProduct, y, v]
      rw [hmv]
      simp only [x, smul_dotProduct, smul_eq_mul, vecNorm]
      have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v :=
        Real.mul_self_sqrt hvpos.le
      field_simp [hnv.ne']
      linarith
    rwa [heq] at hlt

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
