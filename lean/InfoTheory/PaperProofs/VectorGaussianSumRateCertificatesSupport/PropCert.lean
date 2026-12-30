import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.MatrixHelpers
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.CitedInputs

/-!
# Proposition 1 (`prop:cert`): Full-multiplier dual certificate implies sum-rate tightness

Matches Proposition 1 of `paper/vector-gaussian-sum-rate-certificates/main.tex`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

/-- Proposition 1 (`prop:cert`), part 1: From a KKT point `(B, L, M)` and dual certificate
`(M', G)` satisfying (3), `Z = (G⁻¹ - (S⁻¹ + B))⁻¹ ∈ 𝓩(S)` and for every `ε ≥ 0`,
every Wang–Chen feasible `(Y, H)` for `(D₁ + ε I, D₂ + ε I)` satisfies
`F_Z(Y, H) ≥ f(B) - ε tr(L)`, and `(E, G)` is itself Wang–Chen feasible, hence
`Ψ_Z(D₁ + ε I, D₂ + ε I) ≥ f(B) - ε tr(L)`. -/
theorem dualCert_psiZ_ge {d₁ d₂ : ℕ}
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {B L M M' G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hS : S.PosDef)
    (hkkt : IsKKTWith S D₁ D₂ B L M)
    (hcert : IsDualCert (S⁻¹ + B)⁻¹ L M M' G) :
    let P := S⁻¹ + B
    let Z := (G⁻¹ - P)⁻¹
    InWCZ S Z ∧
    ∀ ε : ℝ, 0 ≤ ε →
      gaussianObj S B - ε * L.trace ≤
        PsiZ S (D₁ + ε • (1 : Matrix (Fin d₁) (Fin d₁) ℝ))
             (D₂ + ε • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) Z := by
  obtain ⟨⟨hBbd, hBpsd, hD1, hD2⟩, hLbd, hLpsd, hMbd, hMpsd, hstat, hL1c, hL2c, hM1c, hM2c⟩ := hkkt
  obtain ⟨hM'psd, hbdM', hGbd, hGpd, hEGpd, hCertPsd⟩ := hcert
  set P := S⁻¹ + B
  have hP : P.PosDef := posDef_add_posSemidef (posDef_inv hS) hBpsd
  set E := P⁻¹
  have hE : E.PosDef := posDef_inv hP
  have hGinv_sub_P : (G⁻¹ - P).PosDef := by
    have hEinv : E⁻¹ = P := posDef_inv_inv hP
    rw [← hEinv]
    exact posDef_inv_lt_inv_of_lt hGpd hE hEGpd
  set Z := (G⁻¹ - P)⁻¹
  have hZpd : Z.PosDef := posDef_inv hGinv_sub_P
  have hZinv : Z⁻¹ = G⁻¹ - P := posDef_inv_inv hGinv_sub_P
  have hAZinv_eq : S⁻¹ + Z⁻¹ = G⁻¹ - B := by
    rw [hZinv]; simp only [P]; abel
  have hGinv_bd : IsBlockDiag G⁻¹ := hGbd.inv_of_posDef hGpd
  have hAZinv_bd : IsBlockDiag (S⁻¹ + Z⁻¹) := by
    rw [hAZinv_eq]; exact hGinv_bd.sub hBbd
  have hInWCZ : InWCZ S Z := ⟨hZpd, hAZinv_bd⟩
  -- Key identities for Z, E, G, K
  have hEZ : (E + Z).PosDef := posDef_add_posDef hE hZpd
  have hSZ : (S + Z).PosDef := posDef_add_posDef hS hZpd
  have hAZinv_pd : (S⁻¹ + Z⁻¹).PosDef := posDef_add_posDef (posDef_inv hS) (posDef_inv hZpd)
  set K := (S⁻¹ + Z⁻¹)⁻¹
  have hK : K.PosDef := posDef_inv hAZinv_pd
  have hKbd : IsBlockDiag K := hAZinv_bd.inv_of_posDef hAZinv_pd
  have hEinv_Zinv : P + Z⁻¹ = G⁻¹ := by rw [hZinv]; abel
  have hGP_eq : Z * (E + Z)⁻¹ = G * P := by
    have hmul : (E + Z) * (P * G) = Z := by
      have hEP : E * P = 1 := posDef_inv_mul_cancel hP
      have hZP : Z * P = Z * G⁻¹ - 1 := by
        have h1 : Z * Z⁻¹ = 1 := posDef_mul_inv_cancel hZpd
        rw [hZinv, Matrix.mul_sub] at h1
        exact (eq_sub_of_add_eq' (eq_add_of_sub_eq h1).symm)
      calc (E + Z) * (P * G) = (E * P) * G + (Z * P) * G := by simp [Matrix.add_mul, Matrix.mul_assoc]
        _ = G + (Z * G⁻¹ - 1) * G := by rw [hEP, Matrix.one_mul, hZP]
        _ = G + (Z * (G⁻¹ * G) - G) := by simp [Matrix.sub_mul, Matrix.mul_assoc]
        _ = Z := by rw [posDef_inv_mul_cancel hGpd, Matrix.mul_one]; abel
    have h1 : P * G = (E + Z)⁻¹ * Z := by
      calc P * G = (E + Z)⁻¹ * ((E + Z) * (P * G)) := by
            rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hEZ, Matrix.one_mul]
        _ = (E + Z)⁻¹ * Z := by rw [hmul]
    have ht := congrArg Matrix.transpose h1
    simp only [Matrix.transpose_mul, posDef_isSymm hP, posDef_isSymm hGpd,
      posDef_isSymm (posDef_inv hEZ), posDef_isSymm hZpd] at ht
    exact ht.symm
  have hPG_eq : (E + Z)⁻¹ * Z = P * G := by
    have ht := congrArg Matrix.transpose hGP_eq
    simp only [Matrix.transpose_mul, posDef_isSymm hP, posDef_isSymm hGpd,
      posDef_isSymm (posDef_inv hEZ), posDef_isSymm hZpd] at ht
    exact ht
  have hhZE : hZ Z E = G := by
    unfold hZ
    rw [Matrix.mul_assoc, hPG_eq]
    have h1 : Z * Z⁻¹ = 1 := posDef_mul_inv_cancel hZpd
    rw [hZinv, Matrix.mul_sub] at h1
    have hZP : Z * P = Z * G⁻¹ - 1 := eq_sub_of_add_eq' (eq_add_of_sub_eq h1).symm
    calc Z - Z * (P * G) = Z - (Z * P) * G := by rw [Matrix.mul_assoc]
      _ = Z - (Z * G⁻¹ - 1) * G := by rw [hZP]
      _ = Z - (Z * (G⁻¹ * G) - G) := by simp [Matrix.sub_mul, Matrix.mul_assoc]
      _ = G := by rw [posDef_inv_mul_cancel hGpd, Matrix.mul_one]; abel
  -- Woodbury identity: (E + Z)⁻¹ = P - P * G * P
  have hWoodbury : (E + Z)⁻¹ = P - P * G * P := by
    have hmul : (E + Z) * (P - P * G * P) = 1 := by
      have hEP : E * P = 1 := posDef_inv_mul_cancel hP
      have h1 : Z * Z⁻¹ = 1 := posDef_mul_inv_cancel hZpd
      rw [hZinv, Matrix.mul_sub] at h1
      have hZP : Z * P = Z * G⁻¹ - 1 := eq_sub_of_add_eq' (eq_add_of_sub_eq h1).symm
      calc (E + Z) * (P - P * G * P)
          = (E * P - (E * P) * G * P) + (Z * P - (Z * P) * G * P) := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = (1 - G * P) + (Z * P - (Z * G⁻¹ - 1) * G * P) := by rw [hEP, Matrix.one_mul, hZP]
        _ = (1 - G * P) + (Z * P - (Z * (G⁻¹ * G) - G) * P) := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by rw [posDef_inv_mul_cancel hGpd, Matrix.mul_one, Matrix.sub_mul]; abel
    calc (E + Z)⁻¹ = (E + Z)⁻¹ * 1 := by simp
      _ = (E + Z)⁻¹ * ((E + Z) * (P - P * G * P)) := by rw [hmul]
      _ = ((E + Z)⁻¹ * (E + Z)) * (P - P * G * P) := by rw [← Matrix.mul_assoc]
      _ = P - P * G * P := by rw [posDef_inv_mul_cancel hEZ, Matrix.one_mul]
  -- Value identity: FZ S Z E G = gaussianObj S B
  have hFZ_EG : FZ S Z E G = gaussianObj S B := by
    have hSZ_fac : S + Z = S * (S⁻¹ + Z⁻¹) * Z := Eq.symm <| by
      calc S * (S⁻¹ + Z⁻¹) * Z = (S * S⁻¹) * Z + S * (Z⁻¹ * Z) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Z + S := by rw [posDef_mul_inv_cancel hS, posDef_inv_mul_cancel hZpd, Matrix.one_mul, Matrix.mul_one]
        _ = S + Z := add_comm _ _
    have hEZ_fac : E + Z = E * G⁻¹ * Z := Eq.symm <| by
      calc E * G⁻¹ * Z = E * (P + Z⁻¹) * Z := by rw [hEinv_Zinv]
        _ = (E * P) * Z + E * (Z⁻¹ * Z) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Z + E := by rw [posDef_inv_mul_cancel hP, posDef_inv_mul_cancel hZpd, Matrix.one_mul, Matrix.mul_one]
        _ = E + Z := add_comm _ _
    have hSZ_det : (S + Z).det = S.det * (S⁻¹ + Z⁻¹).det * Z.det := by
      rw [hSZ_fac, Matrix.det_mul, Matrix.det_mul]
    have hEZ_det : (E + Z).det = E.det * G⁻¹.det * Z.det := by
      rw [hEZ_fac, Matrix.det_mul, Matrix.det_mul]
    have hK_det : K.det = K.toBlocks₁₁.det * K.toBlocks₂₂.det := by
      conv_lhs => rw [hKbd.eq_blockDiag]
      exact blockDiag_det _ _
    have hG_det : G.det = G.toBlocks₁₁.det * G.toBlocks₂₂.det := by
      conv_lhs => rw [hGbd.eq_blockDiag]
      exact blockDiag_det _ _
    have hK_det_inv : K.det = ((S⁻¹ + Z⁻¹).det)⁻¹ := by
      simp [K, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hGinv_det : G⁻¹.det = (G.det)⁻¹ := by
      simp [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hE_det : E.det = (P.det)⁻¹ := by
      simp [E, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hSpos : 0 < S.det := hS.det_pos
    have hPpos : 0 < P.det := hP.det_pos
    have hEpos : 0 < E.det := hE.det_pos
    have hZpos : 0 < Z.det := hZpd.det_pos
    have hGpos : 0 < G.det := hGpd.det_pos
    have hG1pos : 0 < G.toBlocks₁₁.det := (posDef_toBlocks₁₁ hGpd).det_pos
    have hG2pos : 0 < G.toBlocks₂₂.det := (posDef_toBlocks₂₂ hGpd).det_pos
    have hK1pos : 0 < K.toBlocks₁₁.det := (posDef_toBlocks₁₁ hK).det_pos
    have hK2pos : 0 < K.toBlocks₂₂.det := (posDef_toBlocks₂₂ hK).det_pos
    have hAZpos : 0 < (S⁻¹ + Z⁻¹).det := hAZinv_pd.det_pos
    unfold FZ gaussianObj
    rw [Real.log_div hSZ.det_pos.ne' hEZ.det_pos.ne',
        Real.log_div hK1pos.ne' hG1pos.ne',
        Real.log_div hK2pos.ne' hG2pos.ne',
        hSZ_det, hEZ_det, hGinv_det, hE_det]
    have hlogK : Real.log K.toBlocks₁₁.det + Real.log K.toBlocks₂₂.det = -Real.log (S⁻¹ + Z⁻¹).det := by
      rw [← Real.log_mul hK1pos.ne' hK2pos.ne', ← hK_det, hK_det_inv, Real.log_inv]
    have hlogG : Real.log G.toBlocks₁₁.det + Real.log G.toBlocks₂₂.det = Real.log G.det := by
      rw [← Real.log_mul hG1pos.ne' hG2pos.ne', ← hG_det]
    rw [Real.log_mul (mul_pos hSpos hAZpos).ne' hZpos.ne',
        Real.log_mul hSpos.ne' hAZpos.ne',
        Real.log_mul (mul_pos (inv_pos.mpr hPpos) (inv_pos.mpr hGpos)).ne' hZpos.ne',
        Real.log_mul (inv_pos.mpr hPpos).ne' (inv_pos.mpr hGpos).ne',
        Real.log_inv, Real.log_inv]
    linarith
  -- Multipliers W and Λ
  set W := P * M' * P
  have hWpsd : W.PosSemidef := by
    simpa [posDef_isSymm hP] using posSemidef_congr hM'psd P
  set Λ := G⁻¹ * (E * L * E + M' - E + G) * G⁻¹
  have hΛpsd : Λ.PosSemidef := by
    simpa [posDef_isSymm (posDef_inv hGpd)] using posSemidef_congr hCertPsd G⁻¹
  -- Stationarity in Y: -(E + Z)⁻¹ = -L - W + P * G * Λ * G * P
  have hstatY : -(E + Z)⁻¹ = -L - W + P * G * Λ * G * P := by
    have hPGLGP : P * G * Λ * G * P = L + W - P + P * G * P := by
      have hGG : G * G⁻¹ = 1 := posDef_mul_inv_cancel hGpd
      have hGG' : G⁻¹ * G = 1 := posDef_inv_mul_cancel hGpd
      have hPE : P * E = 1 := posDef_mul_inv_cancel hP
      have hEP : E * P = 1 := posDef_inv_mul_cancel hP
      calc P * G * Λ * G * P
          = P * (G * G⁻¹) * (E * L * E + M' - E + G) * (G⁻¹ * G) * P := by
            simp only [Λ, Matrix.mul_assoc]
        _ = P * (E * L * E + M' - E + G) * P := by rw [hGG, hGG', Matrix.mul_one, Matrix.mul_one]
        _ = (P * E) * L * (E * P) + P * M' * P - (P * E) * P + P * G * P := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = L + W - P + P * G * P := by rw [hPE, hEP, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hWoodbury, hPGLGP]; abel
  -- Stationarity in H: bd Λ = G⁻¹
  have hstatH : bd Λ = G⁻¹ := by
    have h1 : bd (E * L * E + M' - E + G) = G := by
      rw [bd_add, bd_sub, bd_add, hbdM', hstat, hGbd.bd_eq]
      abel
    have h2 : bd Λ = G⁻¹ * bd (E * L * E + M' - E + G) * G⁻¹ := by
      rw [bd_mul_right_of_blockDiag hGinv_bd, bd_mul_left_of_blockDiag hGinv_bd]
    rw [h2, h1, posDef_inv_mul_cancel hGpd, Matrix.one_mul]
  -- Complementarity: (W * (S - E)).trace = 0
  have hcompl : (W * (S - E)).trace = 0 := by
    have hM'11 : M'.toBlocks₁₁ = M.toBlocks₁₁ := by
      have := congrArg Matrix.toBlocks₁₁ hbdM'; simpa [bd, blockDiag] using this
    have hM'22 : M'.toBlocks₂₂ = M.toBlocks₂₂ := by
      have := congrArg Matrix.toBlocks₂₂ hbdM'; simpa [bd, blockDiag] using this
    have hM'B : M' * B = 0 :=
      posSemidef_mul_eq_zero_of_bd_mul hM'psd hBbd (by rwa [hM'11]) (by rwa [hM'22])
    have hPSE : P * (S - E) = B * S := by
      rw [Matrix.mul_sub, posDef_mul_inv_cancel hP]
      simp only [P, Matrix.add_mul, posDef_inv_mul_cancel hS]
      abel
    calc (W * (S - E)).trace
        = (P * M' * (P * (S - E))).trace := by simp only [W, Matrix.mul_assoc]
      _ = (P * M' * (B * S)).trace := by rw [hPSE]
      _ = (P * (M' * B) * S).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hM'B]; simp
  refine ⟨hInWCZ, fun ε hε => ?_⟩
  set D1e := D₁ + ε • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)
  set D2e := D₂ + ε • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)
  -- (E, G) is WC-feasible for (D1e, D2e), so the feasible set is nonempty
  have hEG_feas : IsWCFeasible S D1e D2e Z E G := by
    refine ⟨hE.posSemidef, ?_, ?_, ?_, hGbd, hGpd, ?_⟩
    · have hSinv_le_P : (P - S⁻¹).PosSemidef := by simpa [P] using hBpsd
      have h1 := posDef_inv_le_inv_of_le (posDef_inv hS) hP hSinv_le_P
      simpa [posDef_inv_inv hS, E] using h1
    · have : D1e - E.toBlocks₁₁ = (D₁ - E.toBlocks₁₁) + ε • 1 := by simp only [D1e]; abel
      rw [this]; exact hD1.add (posSemidef_smul_one hε)
    · have : D2e - E.toBlocks₂₂ = (D₂ - E.toBlocks₂₂) + ε • 1 := by simp only [D2e]; abel
      rw [this]; exact hD2.add (posSemidef_smul_one hε)
    · rw [hhZE, sub_self]; exact Matrix.PosSemidef.zero
  have hne : {v : ℝ | ∃ Y H, IsWCFeasible S D1e D2e Z Y H ∧ v = FZ S Z Y H}.Nonempty :=
    ⟨FZ S Z E G, E, G, hEG_feas, rfl⟩
  refine le_csInf hne ?_
  rintro v ⟨Y, H, ⟨hYpsd, hSY, hYD1, hYD2, hHbd, hHpd, hHhZ⟩, rfl⟩
  -- Pointwise lower bound: FZ S Z Y H ≥ gaussianObj S B - ε * L.trace
  have hYZ : (Y + Z).PosDef := posSemidef_add_posDef hYpsd hZpd
  have hH1pd : H.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hHpd
  have hH2pd : H.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hHpd
  have hG1pd : G.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hGpd
  have hG2pd : G.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hGpd
  have hK1pd : K.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hK
  have hK2pd : K.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hK
  have hH_det : H.det = H.toBlocks₁₁.det * H.toBlocks₂₂.det := by
    conv_lhs => rw [hHbd.eq_blockDiag]; exact blockDiag_det _ _
  have hG_det : G.det = G.toBlocks₁₁.det * G.toBlocks₂₂.det := by
    conv_lhs => rw [hGbd.eq_blockDiag]; exact blockDiag_det _ _
  -- Step A: express FZ S Z Y H - FZ S Z E G in terms of log-det differences
  have hdiff_FZ : FZ S Z Y H - FZ S Z E G =
      -(Real.log (Y + Z).det - Real.log (E + Z).det) - (Real.log H.det - Real.log G.det) := by
    unfold FZ
    rw [Real.log_div hSZ.det_pos.ne' hYZ.det_pos.ne',
        Real.log_div hSZ.det_pos.ne' hEZ.det_pos.ne',
        Real.log_div hK1pd.det_pos.ne' hH1pd.det_pos.ne',
        Real.log_div hK2pd.det_pos.ne' hH2pd.det_pos.ne',
        Real.log_div hK1pd.det_pos.ne' hG1pd.det_pos.ne',
        Real.log_div hK2pd.det_pos.ne' hG2pd.det_pos.ne',
        hH_det, hG_det,
        Real.log_mul hH1pd.det_pos.ne' hH2pd.det_pos.ne',
        Real.log_mul hG1pd.det_pos.ne' hG2pd.det_pos.ne']
    ring
  have hlog1 : -(Real.log (Y + Z).det - Real.log (E + Z).det) ≥
      -((E + Z)⁻¹ * (Y - E)).trace := by
    have h := log_det_sub_le_trace hYZ hEZ
    have : Y + Z - (E + Z) = Y - E := by abel
    rw [this] at h
    linarith
  have hlog2 : -(Real.log H.det - Real.log G.det) ≥ -(G⁻¹ * (H - G)).trace := by
    linarith [log_det_sub_le_trace hHpd hGpd]
  -- Step B: split -((E + Z)⁻¹ * (Y - E)).trace using hstatY
  have hsplit : -((E + Z)⁻¹ * (Y - E)).trace =
      (L * (E - Y)).trace + (W * (E - Y)).trace + (Λ * (G * P * (Y - E) * P * G)).trace := by
    have hneg : -((E + Z)⁻¹ * (Y - E)).trace = ((-(E + Z)⁻¹) * (Y - E)).trace := by
      rw [Matrix.neg_mul, Matrix.trace_neg]
    rw [hneg, hstatY]
    have h1 : ((-L - W + P * G * Λ * G * P) * (Y - E)).trace =
        (L * (E - Y)).trace + (W * (E - Y)).trace + (P * G * Λ * G * P * (Y - E)).trace := by
      have hL_eq : (-L) * (Y - E) = L * (E - Y) := by
        simp [Matrix.mul_sub]
      have hW_eq : (-W) * (Y - E) = W * (E - Y) := by
        simp [Matrix.mul_sub]
      have : (-L - W + P * G * Λ * G * P) * (Y - E) =
          (-L) * (Y - E) + (-W) * (Y - E) + (P * G * Λ * G * P) * (Y - E) := by
        simp [sub_eq_add_neg, Matrix.add_mul]
      rw [this, Matrix.trace_add, Matrix.trace_add, hL_eq, hW_eq]
    rw [h1]
    apply congrArg ((L * (E - Y)).trace + (W * (E - Y)).trace + ·)
    calc (P * G * Λ * G * P * (Y - E)).trace
        = ((P * G) * (Λ * (G * P * (Y - E)))).trace := by simp only [Matrix.mul_assoc]
      _ = (Λ * (G * P * (Y - E)) * (P * G)).trace := Matrix.trace_mul_comm _ _
      _ = (Λ * (G * P * (Y - E) * P * G)).trace := by simp only [Matrix.mul_assoc]
  -- Term (i): (L * (E - Y)).trace ≥ -ε * L.trace
  have hterm1 : -ε * L.trace ≤ (L * (E - Y)).trace := by
    have hL_split : (L * (E - Y)).trace =
        (L.toBlocks₁₁ * (E.toBlocks₁₁ - Y.toBlocks₁₁)).trace +
        (L.toBlocks₂₂ * (E.toBlocks₂₂ - Y.toBlocks₂₂)).trace := by
      conv_lhs => rw [hLbd.eq_blockDiag, ← Matrix.fromBlocks_toBlocks (E - Y)]
      simp only [blockDiag, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
      rfl
    have hL_tr : L.trace = L.toBlocks₁₁.trace + L.toBlocks₂₂.trace := by
      conv_lhs => rw [hLbd.eq_blockDiag]
      simp [blockDiag, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    have h1 : -ε * L.toBlocks₁₁.trace ≤ (L.toBlocks₁₁ * (E.toBlocks₁₁ - Y.toBlocks₁₁)).trace := by
      have heq : L.toBlocks₁₁ * (E.toBlocks₁₁ - Y.toBlocks₁₁) =
          -(L.toBlocks₁₁ * (D₁ - E.toBlocks₁₁)) + L.toBlocks₁₁ * (D1e - Y.toBlocks₁₁) -
          ε • L.toBlocks₁₁ := by
        simp only [D1e, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        abel
      rw [heq, hL1c, neg_zero, zero_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have hnn : 0 ≤ (L.toBlocks₁₁ * (D1e - Y.toBlocks₁₁)).trace :=
        trace_mul_nonneg (posSemidef_toBlocks₁₁ hLpsd) hYD1
      linarith
    have h2 : -ε * L.toBlocks₂₂.trace ≤ (L.toBlocks₂₂ * (E.toBlocks₂₂ - Y.toBlocks₂₂)).trace := by
      have heq : L.toBlocks₂₂ * (E.toBlocks₂₂ - Y.toBlocks₂₂) =
          -(L.toBlocks₂₂ * (D₂ - E.toBlocks₂₂)) + L.toBlocks₂₂ * (D2e - Y.toBlocks₂₂) -
          ε • L.toBlocks₂₂ := by
        simp only [D2e, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        abel
      rw [heq, hL2c, neg_zero, zero_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have hnn : 0 ≤ (L.toBlocks₂₂ * (D2e - Y.toBlocks₂₂)).trace :=
        trace_mul_nonneg (posSemidef_toBlocks₂₂ hLpsd) hYD2
      linarith
    rw [hL_split, hL_tr]
    linarith
  -- Term (ii): (W * (E - Y)).trace ≥ 0
  have hterm2 : 0 ≤ (W * (E - Y)).trace := by
    have heq : W * (E - Y) = W * (S - Y) - W * (S - E) := by
      simp [Matrix.mul_sub]
    rw [heq, Matrix.trace_sub, hcompl, sub_zero]
    exact trace_mul_nonneg hWpsd hSY
  -- Term (iii): exact algebraic concavity of hZ: G + G P (Y - E) P G - hZ Z Y ≽ 0
  have hhZ_conc : (G + G * P * (Y - E) * P * G - hZ Z Y).PosSemidef := by
    set U := E + Z
    set V := Y + Z
    have hUV : Y - E = V - U := by simp only [U, V]; abel
    have hid : G + G * P * (Y - E) * P * G - hZ Z Y =
        Z * ((V⁻¹ - U⁻¹) * V * (V⁻¹ - U⁻¹)) * Z := by
      have hV1 : V⁻¹ * V = 1 := posDef_inv_mul_cancel hYZ
      have hV2 : V * V⁻¹ = 1 := posDef_mul_inv_cancel hYZ
      have hmid : (V⁻¹ - U⁻¹) * V * (V⁻¹ - U⁻¹) = V⁻¹ - U⁻¹ + U⁻¹ * (V - U) * U⁻¹ := by
        have hUU : U⁻¹ * U * U⁻¹ = U⁻¹ := by rw [posDef_inv_mul_cancel hEZ, Matrix.one_mul]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hV1, hV2,
          Matrix.one_mul, Matrix.mul_one]
        rw [← Matrix.mul_assoc U⁻¹ U U⁻¹, hUU]
        abel
      rw [hmid, ← hUV]
      have h1 : Z * (U⁻¹ * (Y - E) * U⁻¹) * Z = G * P * (Y - E) * P * G := by
        calc Z * (U⁻¹ * (Y - E) * U⁻¹) * Z
            = (Z * U⁻¹) * (Y - E) * (U⁻¹ * Z) := by simp only [Matrix.mul_assoc]
          _ = G * P * (Y - E) * P * G := by rw [hGP_eq, hPG_eq]; simp only [Matrix.mul_assoc]
      calc G + G * P * (Y - E) * P * G - hZ Z Y
          = hZ Z E + Z * (U⁻¹ * (Y - E) * U⁻¹) * Z - hZ Z Y := by rw [hhZE, h1]
        _ = (Z - Z * U⁻¹ * Z) + Z * (U⁻¹ * (Y - E) * U⁻¹) * Z - (Z - Z * V⁻¹ * Z) := rfl
        _ = Z * V⁻¹ * Z - Z * U⁻¹ * Z + Z * (U⁻¹ * (Y - E) * U⁻¹) * Z := by abel
        _ = Z * (V⁻¹ - U⁻¹ + U⁻¹ * (Y - E) * U⁻¹) * Z := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [hid]
    have hinner : ((V⁻¹ - U⁻¹) * V * (V⁻¹ - U⁻¹)).PosSemidef := by
      have hT : (V⁻¹ - U⁻¹)ᵀ = V⁻¹ - U⁻¹ := by
        rw [Matrix.transpose_sub, posDef_isSymm (posDef_inv hYZ), posDef_isSymm (posDef_inv hEZ)]
      simpa [hT] using posSemidef_congr hYZ.posSemidef (V⁻¹ - U⁻¹)
    simpa [posDef_isSymm hZpd] using posSemidef_congr hinner Z
  have hterm3 : (Λ * (H - G)).trace ≤ (Λ * (G * P * (Y - E) * P * G)).trace := by
    have h1 : (Λ * (G * P * (Y - E) * P * G - (hZ Z Y - G))).trace ≥ 0 := by
      have : G * P * (Y - E) * P * G - (hZ Z Y - G) = G + G * P * (Y - E) * P * G - hZ Z Y := by
        abel
      rw [this]
      exact trace_mul_nonneg hΛpsd hhZ_conc
    have h2 : (Λ * (hZ Z Y - H)).trace ≥ 0 := trace_mul_nonneg hΛpsd hHhZ
    have hdiff1 : (Λ * (G * P * (Y - E) * P * G - (hZ Z Y - G))).trace =
        (Λ * (G * P * (Y - E) * P * G)).trace - (Λ * (hZ Z Y - G)).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    have hdiff2 : (Λ * (hZ Z Y - H)).trace =
        (Λ * (hZ Z Y - G)).trace - (Λ * (H - G)).trace := by
      have : hZ Z Y - H = (hZ Z Y - G) - (H - G) := by abel
      rw [this, Matrix.mul_sub, Matrix.trace_sub]
    linarith
  -- Term (iv): (G⁻¹ * (H - G)).trace = (Λ * (H - G)).trace
  have hterm4 : (G⁻¹ * (H - G)).trace = (Λ * (H - G)).trace := by
    rw [← hstatH]
    exact trace_mul_bd_eq (hHbd.sub hGbd)
  linarith

/-- Proposition 1 (`prop:cert`), part 2: Under the operational hypotheses (Berger–Tung
achievability + Wang–Chen outer bound, Lemma 2 `CITED`) and `RBT_strict = RBT`, the existence
of a dual certificate at a KKT point `B` implies `Rsum = RBT = (1/2) f(B)` and `B` is a global
minimizer of the Gaussian program (1). -/
theorem dualCert_sumRate_optimal {d₁ d₂ : ℕ}
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {B L M M' G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {Rsum : ℝ}
    (hS : S.PosDef)
    (hkkt : IsKKTWith S D₁ D₂ B L M)
    (hcert : IsDualCert (S⁻¹ + B)⁻¹ L M M' G)
    (hRBT_eq : RBT_strict S D₁ D₂ = RBT S D₁ D₂)
    (hBddBelow : BddBelow (gaussianObj S '' {B' | IsGaussianFeasible S D₁ D₂ B'}))
    (hop : OperationalSumRate S D₁ D₂ Rsum) :
    Rsum = RBT S D₁ D₂ ∧ RBT S D₁ D₂ = (1 / 2 : ℝ) * gaussianObj S B ∧
      IsGlobalMinimizer S D₁ D₂ B := by
  obtain ⟨hInWCZ, hPsi⟩ := dualCert_psiZ_ge hS hkkt hcert
  set Z := (G⁻¹ - (S⁻¹ + B))⁻¹
  -- From Wang–Chen outer bound for all ε > 0: gaussianObj S B ≤ 2 * Rsum
  have hlower : gaussianObj S B ≤ 2 * Rsum := by
    by_contra hlt
    push Not at hlt
    set gap := gaussianObj S B - 2 * Rsum
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hLtr : 0 ≤ L.trace := hkkt.2.2.1.trace_nonneg
    set ε := gap / (2 * (L.trace + 1))
    have hε : 0 < ε := div_pos hgap (by linarith)
    have h1 := hPsi ε hε.le
    have h2 := hop.wc_outer Z hInWCZ ε hε
    have h3 : ε * L.trace < gap := by
      calc ε * L.trace = gap * L.trace / (2 * (L.trace + 1)) := by simp only [ε]; ring
        _ < gap * (2 * (L.trace + 1)) / (2 * (L.trace + 1)) := by
          apply div_lt_div_of_pos_right _ (by linarith)
          nlinarith
        _ = gap := by field_simp
    linarith
  have hRsum_le_RBT : Rsum ≤ RBT S D₁ D₂ := by
    rw [← hRBT_eq]; exact hop.bt_achievable
  have hRBT_le_B : RBT S D₁ D₂ ≤ (1 / 2 : ℝ) * gaussianObj S B := by
    unfold RBT
    have hmem : gaussianObj S B ∈ gaussianObj S '' {B' | IsGaussianFeasible S D₁ D₂ B'} :=
      ⟨B, hkkt.1, rfl⟩
    have hinf := csInf_le hBddBelow hmem
    linarith
  have hRsum_eq : Rsum = RBT S D₁ D₂ := by linarith
  have hRBT_eq_B : RBT S D₁ D₂ = (1 / 2 : ℝ) * gaussianObj S B := by linarith
  refine ⟨hRsum_eq, hRBT_eq_B, hkkt.1, fun B' hB' => ?_⟩
  have hmem : gaussianObj S B' ∈ gaussianObj S '' {B' | IsGaussianFeasible S D₁ D₂ B'} :=
    ⟨B', hB', rfl⟩
  have hinf := csInf_le hBddBelow hmem
  unfold RBT at hRBT_eq_B
  linarith

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
