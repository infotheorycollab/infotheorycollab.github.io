import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.OutputTracialTensorization
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem4Closed
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.BinaryReductionCore

/-!
# Theorem 3 (Rank-Deficient Outputs & Dual Formula) and Corollary 1

This module closes **Handover Item 7**:
1. **Dual `χ²_κ` supremum equality** (`etaChiSqDual`, `etaChiSq_eq_etaChiSqDual`):
   Proves exact equality of the primal and dual suprema in eq. (7) of the manuscript for every
   `PetzMonotoneMean` (instantiated unconditionally for SLD, BKM, and Wigner–Yanase).
2. **Support co-restriction for rank-deficient outputs** (`posSupportIso`, `corestrictChannel`,
   `etaChiSqSupport`, `etaChiSqDualSupport`):
   For any channel `N` and full-rank `σ`, co-restricts `N` isometrically onto `supp(N(σ))` to
   define `η_{χ²_κ}(N, σ)` without requiring `N(σ)` to be full rank.
3. **Theorem 3 with possibly rank-deficient outputs** (`halfTracial_tensorization_rankDef`,
   `outputTracial_tensorization_rankDef`):
   Tensorization `η_{χ²_κ}(N₁ ⊗ N₂, σ₁ ⊗ σ₂) = max{η_{χ²_κ}(N₁, σ₁), η_{χ²_κ}(N₂, σ₂)}`
   whenever either `σ₁ = I / d₁` (Case 1) or `N₁(σ₁) = P₁ / rank(P₁)` is flat on its support
   (Case 2), for any `PetzMonotoneMean` (in particular SLD, BKM, and Wigner–Yanase).
4. **Corollary 1** (`corollary1_nonflat_on_support`, `corollary1_bkm_local_no_violation`):
   (i) Strict `χ²_κ` tensorization violation requires all four states `σ₁, σ₂, N₁(σ₁), N₂(σ₂)`
   to be non-flat on their supports; (ii) for `κ = BKM`, any fixed-product-reference Umegaki
   violation at a half-tracial or output-tracial reference is strictly non-local.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

private lemma hermEig_diag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hermEigUnitary hA)ᴴ * A * hermEigUnitary hA = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
  let U := hermEigUnitary hA
  have hs := hermEig_spectral hA
  calc Uᴴ * A * U
      = Uᴴ * (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) * U := by rw [← hs]
    _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
          rw [hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]

private lemma petzPrimalNormSq_unitary_rect {r d : ℕ} (M : PetzMean)
    (Q : Matrix (Fin r) (Fin d) ℂ) (hQl : Qᴴ * Q = 1) (hQr : Q * Qᴴ = 1)
    (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.PosDef)
    (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.PosDef)
    (hAB : Qᴴ * A * Q = B) (X : Matrix (Fin r) (Fin r) ℂ) :
    petzPrimalNormSq M A hA X = petzPrimalNormSq M B hB (Qᴴ * X * Q) := by
  have hrd : r = d := by
    have htr : ((Qᴴ * Q).trace).re = ((Q * Qᴴ).trace).re := by rw [Matrix.trace_mul_comm]
    rw [hQl, hQr, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin, Fintype.card_fin] at htr
    exact_mod_cast htr.symm
  subst hrd
  let U := hermEigUnitary hB.isHermitian
  let ev := hB.isHermitian.eigenvalues
  have hQU_l : (Q * U)ᴴ * (Q * U) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQl, Matrix.one_mul,
      hermEigUnitary_mul_self]
  have hQU_r : (Q * U) * (Q * U)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hermEigUnitary_self_mul,
      Matrix.one_mul, hQr]
  have hQU_diag : (Q * U)ᴴ * A * (Q * U) = Matrix.diagonal (fun k => (ev k : ℂ)) := by
    rw [Matrix.conjTranspose_mul]
    calc Uᴴ * Qᴴ * A * (Q * U) = Uᴴ * (Qᴴ * A * Q) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * B * U := by rw [hAB]
      _ = Matrix.diagonal (fun k => (ev k : ℂ)) := hermEig_diag hB.isHermitian
  unfold petzPrimalNormSq
  rw [weightedMatrixForm_unitary_diag (fun a b => (M.m a b)⁻¹) hA.isHermitian hQU_l hQU_r ev hQU_diag]
  unfold weightedMatrixForm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_mul]
  have hmul : Uᴴ * Qᴴ * X * (Q * U) = Uᴴ * (Qᴴ * X * Q) * U := by simp only [Matrix.mul_assoc]
  rw [hmul]

private lemma applyMat_trace_eq {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (X : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (N.applyMat X).trace = X.trace := by
  unfold QuantumChannel.applyMat
  rw [Matrix.trace_sum]
  have hterm : ∀ a : Fin N.numKraus, (N.kraus a * X * (N.kraus a)ᴴ).trace = ((N.kraus a)ᴴ * N.kraus a * X).trace := fun a => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, N.tracePreserving, Matrix.one_mul]

/-! ### 1. Primal–Dual Equality (eq. (7)) -/

/-- **Primal–dual equality:** For every `PetzMonotoneMean`, channel `N`,
and full-rank `σ` with full-rank `N(σ)`, `η_{χ²_κ}(N, σ) = η^*_{χ²_κ}(N, σ)`. -/
theorem etaChiSq_eq_etaChiSqDual (M : PetzMonotoneMean) {d₁ d₂ : ℕ}
    (N : QuantumChannel d₁ d₂) (σ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (hσ : σ.PosDef) (hNσ : (N.applyMat σ).PosDef) :
    etaChiSq M.toPetzMean N σ hσ hNσ = etaChiSqDual M.toPetzMean N σ hσ hNσ := by
  have hprimal_bdd := etaChiSq_set_bddAbove_of_monotoneMean M N σ hσ hNσ
  have hdual_bdd : BddAbove { r : ℝ | ∃ Y : Matrix (Fin d₂) (Fin d₂) ℂ,
      Y.IsHermitian ∧ (N.applyMat σ * Y).trace = 0 ∧ Y ≠ 0 ∧
      r = petzDualNormSq M.toPetzMean σ hσ (channelAdjoint N Y) /
          petzDualNormSq M.toPetzMean (N.applyMat σ) hNσ Y } := by
    refine ⟨1, ?_⟩
    rintro r ⟨Y, hYH, _, hYne, rfl⟩
    rw [div_le_one (petzDualNormSq_pos_of_ne_zero M.toPetzMean hNσ hYne)]
    exact M.dual_dpi N σ hσ hNσ Y hYH
  have hprimal_nn := etaChiSq_nonneg M.toPetzMean N σ hσ hNσ
  have hdual_nn : 0 ≤ etaChiSqDual M.toPetzMean N σ hσ hNσ := by
    apply Real.sSup_nonneg
    rintro _ ⟨Y, _, _, _, rfl⟩
    exact div_nonneg (petzDualNormSq_nonneg M.toPetzMean hσ _)
      (petzDualNormSq_nonneg M.toPetzMean hNσ _)
  refine le_antisymm ?_ ?_
  · -- Primal ≤ Dual:
    refine Real.sSup_le ?_ hdual_nn
    rintro r ⟨X, hXH, hXtr, hXne, rfl⟩
    let U₂ := hermEigUnitary hNσ.isHermitian
    let ev₂ := hNσ.isHermitian.eigenvalues
    let A := U₂ᴴ * N.applyMat X * U₂
    let Yeig : Matrix (Fin d₂) (Fin d₂) ℂ :=
      Matrix.of fun i j => ((M.m (ev₂ i) (ev₂ j))⁻¹ : ℂ) * A i j
    let Y := U₂ * Yeig * U₂ᴴ
    have hUYU : U₂ᴴ * Y * U₂ = Yeig := by
      calc U₂ᴴ * (U₂ * Yeig * U₂ᴴ) * U₂ = (U₂ᴴ * U₂) * Yeig * (U₂ᴴ * U₂) := by simp only [Matrix.mul_assoc]
        _ = Yeig := by rw [hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]
    have hNX_H : (N.applyMat X).IsHermitian := applyMat_isHermitian N hXH
    have hA_H : A.IsHermitian := by
      change (U₂ᴴ * N.applyMat X * U₂)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hNX_H.eq, ← Matrix.mul_assoc]
    have hYeig_H : Yeig.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Yeig, Matrix.of_apply, map_mul, Complex.star_def,
        M.symm (ev₂ j)]
      have hji : star (A j i) = A i j := congrFun (congrFun hA_H i) j
      simpa [Complex.star_def] using congrArg (((M.m (ev₂ i) (ev₂ j))⁻¹ : ℂ) * ·) hji
    have hYH : Y.IsHermitian := by
      change (U₂ * Yeig * U₂ᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hYeig_H.eq, ← Matrix.mul_assoc]
    have hY_norm : petzDualNormSq M.toPetzMean (N.applyMat σ) hNσ Y =
        petzPrimalNormSq M.toPetzMean (N.applyMat σ) hNσ (N.applyMat X) := by
      unfold petzDualNormSq petzPrimalNormSq weightedMatrixForm
      change ∑ i, ∑ j, M.m (ev₂ i) (ev₂ j) * Complex.normSq ((U₂ᴴ * Y * U₂) i j) =
        ∑ i, ∑ j, (M.m (ev₂ i) (ev₂ j))⁻¹ * Complex.normSq (A i j)
      rw [hUYU]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Yeig, Matrix.of_apply, map_mul, map_inv₀, Complex.normSq_ofReal]
      have hm := (M.pos (hNσ.eigenvalues_pos i) (hNσ.eigenvalues_pos j)).ne'
      field_simp [hm]
    have hY_tr : (N.applyMat σ * Y).trace = 0 := by
      have h1 : (N.applyMat σ * Y).trace = (Matrix.diagonal (fun i => (ev₂ i : ℂ)) * Yeig).trace := by
        calc (N.applyMat σ * (U₂ * Yeig * U₂ᴴ)).trace
            = (U₂ᴴ * (N.applyMat σ * (U₂ * Yeig))).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ U₂ᴴ]
          _ = ((U₂ᴴ * N.applyMat σ * U₂) * Yeig).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i => (ev₂ i : ℂ)) * Yeig).trace := by rw [hermEig_diag hNσ.isHermitian]
      rw [h1, Matrix.trace]
      have hdiag : ∀ i : Fin d₂, (Matrix.diagonal (fun i => (ev₂ i : ℂ)) * Yeig) i i = A i i := fun i => by
        have hdm : M.m (ev₂ i) (ev₂ i) = ev₂ i := M.diag (hNσ.eigenvalues_pos i)
        simp only [Matrix.diagonal_mul, Yeig, Matrix.of_apply, hdm]
        have hev := (hNσ.eigenvalues_pos i).ne'
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hev,
          Complex.ofReal_one, one_mul]
      simp_rw [Matrix.diag_apply, hdiag]
      have hAtr : A.trace = (N.applyMat X).trace := by
        calc (U₂ᴴ * N.applyMat X * U₂).trace = (U₂ * (U₂ᴴ * N.applyMat X)).trace := Matrix.trace_mul_comm _ _
          _ = ((U₂ * U₂ᴴ) * N.applyMat X).trace := by rw [Matrix.mul_assoc]
          _ = (N.applyMat X).trace := by rw [hermEigUnitary_self_mul, Matrix.one_mul]
      change A.trace = 0
      rw [hAtr, applyMat_trace_eq N X, hXtr]
    have hden_pos : 0 < petzPrimalNormSq M.toPetzMean σ hσ X :=
      petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ hXne
    by_cases hY0 : Y = 0
    · have hnum0 : petzPrimalNormSq M.toPetzMean (N.applyMat σ) hNσ (N.applyMat X) = 0 := by
        rw [← hY_norm, hY0]; simp [petzDualNormSq, weightedMatrixForm]
      rw [hnum0, zero_div]; exact hdual_nn
    · have hpair : (Xᴴ * channelAdjoint N Y).trace =
          (petzPrimalNormSq M.toPetzMean (N.applyMat σ) hNσ (N.applyMat X) : ℂ) := by
        rw [hXH.eq, channelAdjoint_trace_duality]
        have h1 : (N.applyMat X * Y).trace = (A * Yeig).trace := by
          calc (N.applyMat X * (U₂ * Yeig * U₂ᴴ)).trace
              = (U₂ᴴ * (N.applyMat X * (U₂ * Yeig))).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ U₂ᴴ]
            _ = ((U₂ᴴ * N.applyMat X * U₂) * Yeig).trace := by simp only [Matrix.mul_assoc]
        rw [h1]
        unfold petzPrimalNormSq weightedMatrixForm
        push_cast
        change (A * Yeig).trace = ∑ i, ∑ j, ((M.m (ev₂ i) (ev₂ j))⁻¹ : ℂ) * (Complex.normSq (A i j) : ℂ)
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Yeig, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji : A j i = star (A i j) := (congrFun (congrFun hA_H j) i).symm
        rw [hji, M.symm (ev₂ j) (ev₂ i), ← mul_assoc, mul_comm (A i j), mul_assoc,
          Complex.star_def, Complex.mul_conj]
      have hcs := petz_cauchy_schwarz M.toPetzMean hσ X (channelAdjoint N Y)
      rw [hpair, Complex.normSq_ofReal] at hcs
      have hdual_le : petzDualNormSq M.toPetzMean σ hσ (channelAdjoint N Y) ≤
          etaChiSqDual M.toPetzMean N σ hσ hNσ * petzDualNormSq M.toPetzMean (N.applyMat σ) hNσ Y :=
        (div_le_iff₀ (petzDualNormSq_pos_of_ne_zero M.toPetzMean hNσ hY0)).mp
          (le_csSup hdual_bdd ⟨Y, hYH, hY_tr, hY0, rfl⟩)
      rw [hY_norm] at hdual_le
      set v := petzPrimalNormSq M.toPetzMean (N.applyMat σ) hNσ (N.applyMat X)
      have hv_pos : 0 < v := by rw [← hY_norm]; exact petzDualNormSq_pos_of_ne_zero M.toPetzMean hNσ hY0
      have h1 : v * v ≤ petzPrimalNormSq M.toPetzMean σ hσ X * (etaChiSqDual M.toPetzMean N σ hσ hNσ * v) :=
        hcs.trans (mul_le_mul_of_nonneg_left hdual_le hden_pos.le)
      rw [div_le_iff₀ hden_pos]
      nlinarith
  · -- Dual ≤ Primal:
    refine Real.sSup_le ?_ hprimal_nn
    rintro r ⟨Y, hYH, hYtr, hYne, rfl⟩
    let U₁ := hermEigUnitary hσ.isHermitian
    let ev₁ := hσ.isHermitian.eigenvalues
    let B := U₁ᴴ * channelAdjoint N Y * U₁
    let Xeig : Matrix (Fin d₁) (Fin d₁) ℂ :=
      Matrix.of fun i j => (M.m (ev₁ i) (ev₁ j) : ℂ) * B i j
    let X := U₁ * Xeig * U₁ᴴ
    have hUXU : U₁ᴴ * X * U₁ = Xeig := by
      calc U₁ᴴ * (U₁ * Xeig * U₁ᴴ) * U₁ = (U₁ᴴ * U₁) * Xeig * (U₁ᴴ * U₁) := by simp only [Matrix.mul_assoc]
        _ = Xeig := by rw [hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]
    have hNY_H : (channelAdjoint N Y).IsHermitian := channelAdjoint_isHermitian N hYH
    have hB_H : B.IsHermitian := by
      change (U₁ᴴ * channelAdjoint N Y * U₁)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hNY_H.eq, ← Matrix.mul_assoc]
    have hXeig_H : Xeig.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Xeig, Matrix.of_apply, map_mul, Complex.star_def,
        Complex.conj_ofReal, M.symm (ev₁ j)]
      have hji : star (B j i) = B i j := congrFun (congrFun hB_H i) j
      simpa [Complex.star_def] using congrArg ((M.m (ev₁ i) (ev₁ j) : ℂ) * ·) hji
    have hXH : X.IsHermitian := by
      change (U₁ * Xeig * U₁ᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hXeig_H.eq, ← Matrix.mul_assoc]
    have hX_norm : petzPrimalNormSq M.toPetzMean σ hσ X =
        petzDualNormSq M.toPetzMean σ hσ (channelAdjoint N Y) := by
      unfold petzPrimalNormSq petzDualNormSq weightedMatrixForm
      change ∑ i, ∑ j, (M.m (ev₁ i) (ev₁ j))⁻¹ * Complex.normSq ((U₁ᴴ * X * U₁) i j) =
        ∑ i, ∑ j, M.m (ev₁ i) (ev₁ j) * Complex.normSq (B i j)
      rw [hUXU]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Xeig, Matrix.of_apply, map_mul, Complex.normSq_ofReal]
      have hm := (M.pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)).ne'
      field_simp [hm]
    have hX_tr : X.trace = 0 := by
      have h1 : X.trace = Xeig.trace := by
        calc (U₁ * Xeig * U₁ᴴ).trace = (U₁ᴴ * (U₁ * Xeig)).trace := Matrix.trace_mul_comm _ _
          _ = ((U₁ᴴ * U₁) * Xeig).trace := by rw [Matrix.mul_assoc]
          _ = Xeig.trace := by rw [hermEigUnitary_mul_self, Matrix.one_mul]
      rw [h1, Matrix.trace]
      have hdiag : ∀ i : Fin d₁, Xeig i i = (Matrix.diagonal (fun i => (ev₁ i : ℂ)) * B) i i := fun i => by
        have hdm : M.m (ev₁ i) (ev₁ i) = ev₁ i := M.diag (hσ.eigenvalues_pos i)
        simp [Xeig, Matrix.diagonal_mul, hdm]
      simp_rw [Matrix.diag_apply, hdiag]
      have h2 : (Matrix.diagonal (fun i => (ev₁ i : ℂ)) * B).trace = (σ * channelAdjoint N Y).trace := by
        calc (Matrix.diagonal (fun i => (ev₁ i : ℂ)) * (U₁ᴴ * channelAdjoint N Y * U₁)).trace
            = ((U₁ᴴ * σ * U₁) * (U₁ᴴ * channelAdjoint N Y * U₁)).trace := by rw [hermEig_diag hσ.isHermitian]
          _ = (U₁ᴴ * σ * (U₁ * U₁ᴴ) * channelAdjoint N Y * U₁).trace := by simp only [Matrix.mul_assoc]
          _ = (U₁ᴴ * (σ * channelAdjoint N Y) * U₁).trace := by rw [hermEigUnitary_self_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U₁ * (U₁ᴴ * (σ * channelAdjoint N Y))).trace := Matrix.trace_mul_comm _ _
          _ = ((U₁ * U₁ᴴ) * (σ * channelAdjoint N Y)).trace := by rw [Matrix.mul_assoc]
          _ = (σ * channelAdjoint N Y).trace := by rw [hermEigUnitary_self_mul, Matrix.one_mul]
      change (Matrix.diagonal (fun i => (ev₁ i : ℂ)) * B).trace = 0
      rw [h2, channelAdjoint_trace_duality, hYtr]
    have hden_pos : 0 < petzDualNormSq M.toPetzMean (N.applyMat σ) hNσ Y :=
      petzDualNormSq_pos_of_ne_zero M.toPetzMean hNσ hYne
    by_cases hX0 : X = 0
    · have hnum0 : petzDualNormSq M.toPetzMean σ hσ (channelAdjoint N Y) = 0 := by
        rw [← hX_norm, hX0]; simp [petzPrimalNormSq, weightedMatrixForm]
      rw [hnum0, zero_div]; exact hprimal_nn
    · have hpair : ((N.applyMat X)ᴴ * Y).trace =
          (petzDualNormSq M.toPetzMean σ hσ (channelAdjoint N Y) : ℂ) := by
        have hNX_H : (N.applyMat X).IsHermitian := applyMat_isHermitian N hXH
        rw [hNX_H.eq, ← channelAdjoint_trace_duality]
        have h1 : (X * channelAdjoint N Y).trace = (Xeig * B).trace := by
          calc (U₁ * Xeig * U₁ᴴ * channelAdjoint N Y).trace
              = (U₁ * (Xeig * U₁ᴴ * channelAdjoint N Y)).trace := by simp only [Matrix.mul_assoc]
            _ = (Xeig * U₁ᴴ * channelAdjoint N Y * U₁).trace := Matrix.trace_mul_comm U₁ _
            _ = (Xeig * B).trace := by simp only [B, Matrix.mul_assoc]
        rw [h1]
        unfold petzDualNormSq weightedMatrixForm
        push_cast
        change (Xeig * B).trace = ∑ i, ∑ j, (M.m (ev₁ i) (ev₁ j) : ℂ) * (Complex.normSq (B i j) : ℂ)
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Xeig, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji : B j i = star (B i j) := (congrFun (congrFun hB_H j) i).symm
        rw [hji, mul_assoc, Complex.star_def, Complex.mul_conj]
      have hcs := petz_cauchy_schwarz M.toPetzMean hNσ (N.applyMat X) Y
      rw [hpair, Complex.normSq_ofReal] at hcs
      have hprimal_le : petzPrimalNormSq M.toPetzMean (N.applyMat σ) hNσ (N.applyMat X) ≤
          etaChiSq M.toPetzMean N σ hσ hNσ * petzPrimalNormSq M.toPetzMean σ hσ X :=
        (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ hX0)).mp
          (le_csSup hprimal_bdd ⟨X, hXH, hX_tr, hX0, rfl⟩)
      rw [hX_norm] at hprimal_le
      set v := petzDualNormSq M.toPetzMean σ hσ (channelAdjoint N Y)
      have hv_pos : 0 < v := by rw [← hX_norm]; exact petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ hX0
      have h1 : v * v ≤ (etaChiSq M.toPetzMean N σ hσ hNσ * v) * petzDualNormSq M.toPetzMean (N.applyMat σ) hNσ Y :=
        hcs.trans (mul_le_mul_of_nonneg_right hprimal_le hden_pos.le)
      rw [div_le_iff₀ hden_pos]
      nlinarith

/-! ### 2. Support Co-Restriction for Possibly Rank-Deficient Outputs -/

/-- Support index finset of a PSD matrix `τ`: eigenvectors with strictly positive eigenvalue. -/
def posSupportFinset {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosSemidef) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < hτ.isHermitian.eigenvalues i

/-- Support rank `r = rank(τ)`. -/
def posSupportRank {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosSemidef) : ℕ :=
  (posSupportFinset hτ).card

/-- Isometric embedding `V : Matrix (Fin d) (Fin r) ℂ` of `supp(τ)` into `ℂ^d`. -/
def posSupportIso {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosSemidef) :
    Matrix (Fin d) (Fin (posSupportRank hτ)) ℂ :=
  let eqv := (posSupportFinset hτ).equivFin
  Matrix.of fun i a => hermEigUnitary hτ.isHermitian i (eqv.symm a).1

lemma posSupportIso_mul_self {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosSemidef) :
    (posSupportIso hτ)ᴴ * posSupportIso hτ = 1 := by
  let U := hermEigUnitary hτ.isHermitian
  let eqv := (posSupportFinset hτ).equivFin
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, posSupportIso, Matrix.of_apply, Matrix.one_apply]
  have h1 := congrFun (congrFun (hermEigUnitary_mul_self hτ.isHermitian) (eqv.symm a).1) (eqv.symm b).1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
  rw [h1]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (eqv.symm a).1 ≠ (eqv.symm b).1 := fun h => hab (eqv.symm.injective (Subtype.ext h))
    simp [hab, hne]

lemma posSupportIso_proj_eq {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosSemidef) :
    (posSupportIso hτ * (posSupportIso hτ)ᴴ) * τ = τ := by
  let U := hermEigUnitary hτ.isHermitian
  let ev := hτ.isHermitian.eigenvalues
  let eqv := (posSupportFinset hτ).equivFin
  have hP : posSupportIso hτ * (posSupportIso hτ)ᴴ =
      U * Matrix.diagonal (fun i : Fin d => if 0 < ev i then (1 : ℂ) else 0) * Uᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, posSupportIso, Matrix.of_apply,
      Matrix.diagonal_apply]
    have hinner : ∀ x : Fin d, (∑ y : Fin d, U i y * if y = x then (if 0 < ev y then (1 : ℂ) else 0) else 0) =
        if 0 < ev x then U i x else 0 := fun x => by
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ x) h)]
      simp
    have hite : ∀ x : Fin d, (if 0 < ev x then U i x else 0) * star (U j x) =
        if 0 < ev x then U i x * star (U j x) else 0 := fun x => by split_ifs <;> simp
    simp_rw [hinner, hite]
    rw [← Finset.sum_filter (p := fun x : Fin d => 0 < ev x)]
    have hfilt : Finset.univ.filter (fun x : Fin d => 0 < ev x) = posSupportFinset hτ := rfl
    rw [hfilt]
    exact (Fintype.sum_equiv eqv (fun s : posSupportFinset hτ => U i s.1 * star (U j s.1))
      (fun a : Fin (posSupportRank hτ) => U i (eqv.symm a).1 * star (U j (eqv.symm a).1))
      (fun s => by simp)).symm.trans (Finset.sum_attach (posSupportFinset hτ) (fun x => U i x * star (U j x)))
  rw [hP, hermEig_spectral hτ.isHermitian]
  have hmul : Matrix.diagonal (fun i : Fin d => if 0 < ev i then (1 : ℂ) else 0) *
      Matrix.diagonal (fun i : Fin d => (ev i : ℂ)) = Matrix.diagonal (fun i : Fin d => (ev i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      by_cases hpos : 0 < ev i
      · simp [hpos]
      · have h0 : ev i = 0 := le_antisymm (not_lt.mp hpos) (hτ.eigenvalues_nonneg i)
        simp [h0]
    · simp [hij]
  calc U * Matrix.diagonal (fun i => if 0 < ev i then (1 : ℂ) else 0) * Uᴴ *
        (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => if 0 < ev i then (1 : ℂ) else 0) * ((Uᴴ * U) *
          Matrix.diagonal (fun i => (ev i : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
        rw [hermEigUnitary_mul_self, Matrix.one_mul, hmul]

lemma posSupportIso_corestrict_posDef {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosSemidef) :
    ((posSupportIso hτ)ᴴ * τ * posSupportIso hτ).PosDef := by
  let eqv := (posSupportFinset hτ).equivFin
  have hdiag : (posSupportIso hτ)ᴴ * τ * posSupportIso hτ =
      Matrix.diagonal (fun a : Fin (posSupportRank hτ) => (hτ.isHermitian.eigenvalues (eqv.symm a).1 : ℂ)) := by
    let U := hermEigUnitary hτ.isHermitian
    have hspec := hermEig_spectral hτ.isHermitian
    have hUV : (posSupportIso hτ)ᴴ * U =
        Matrix.of fun (a : Fin (posSupportRank hτ)) (j : Fin d) => if (eqv.symm a).1 = j then 1 else 0 := by
      ext a j
      have h1 := congrFun (congrFun (hermEigUnitary_mul_self hτ.isHermitian) (eqv.symm a).1) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, posSupportIso, U, Matrix.one_apply] using h1
    have hVU : Uᴴ * posSupportIso hτ =
        Matrix.of fun (j : Fin d) (b : Fin (posSupportRank hτ)) => if j = (eqv.symm b).1 then 1 else 0 := by
      ext j b
      have h1 := congrFun (congrFun (hermEigUnitary_mul_self hτ.isHermitian) j) (eqv.symm b).1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, posSupportIso, U, Matrix.one_apply] using h1
    calc (posSupportIso hτ)ᴴ * τ * posSupportIso hτ
        = (posSupportIso hτ)ᴴ * (U * Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) * Uᴴ) * posSupportIso hτ := by
            rw [← hspec]
      _ = ((posSupportIso hτ)ᴴ * U) *
          Matrix.diagonal (fun i => (hτ.isHermitian.eigenvalues i : ℂ)) *
          (Uᴴ * posSupportIso hτ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hUV, hVU]
          ext a b
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single (eqv.symm b).1 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single (eqv.symm b).1 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (eqv.symm a).1 ≠ (eqv.symm b).1 := fun h => hab (eqv.symm.injective (Subtype.ext h))
            simp [hab, hne]
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun a =>
    Complex.zero_lt_real.mpr (Finset.mem_filter.mp (eqv.symm a).2).2

/-- For any channel `N` and full-rank `σ`, every Kraus operator `K_a` of `N` lands inside
`supp(N(σ))`: `(V * Vᴴ) * K_a = K_a`. -/
lemma kraus_lands_in_posSupport {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    {σ : Matrix (Fin d₁) (Fin d₁) ℂ} (hσ : σ.PosDef) (a : Fin N.numKraus) :
    (posSupportIso (applyMat_posSemidef N hσ.posSemidef) *
      (posSupportIso (applyMat_posSemidef N hσ.posSemidef))ᴴ) * N.kraus a = N.kraus a := by
  let hNσ := applyMat_posSemidef N hσ.posSemidef
  let V := posSupportIso hNσ
  let P := V * Vᴴ
  have hQ_psd : (1 - P).PosSemidef := by
    have hH : (1 - P).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hsq : (1 - P) * (1 - P) = 1 - P := by
      have hP2 : P * P = P := by
        calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * Vᴴ := by rw [posSupportIso_mul_self, Matrix.mul_one]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]; abel
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    have hst : star ((1 - P).mulVec x) = star x ᵥ* (1 - P) := by rw [Matrix.star_mulVec, hH.eq]
    have h1 : (1 - P).mulVec x = (1 - P).mulVec ((1 - P).mulVec x) := by rw [Matrix.mulVec_mulVec, hsq]
    conv_rhs => rw [h1, Matrix.dotProduct_mulVec, ← hst]
    exact dotProduct_star_self_nonneg _
  have htr0 : ((1 - P) * N.applyMat σ).trace.re = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, posSupportIso_proj_eq hNσ, sub_self, Matrix.trace_zero, Complex.zero_re]
  have hsum_eq : ((1 - P) * N.applyMat σ).trace.re =
      ∑ b : Fin N.numKraus, ((1 - P) * (N.kraus b * σ * (N.kraus b)ᴴ)).trace.re := by
    unfold QuantumChannel.applyMat
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hterm_nn : ∀ b : Fin N.numKraus, 0 ≤ ((1 - P) * (N.kraus b * σ * (N.kraus b)ᴴ)).trace.re := fun b => by
    have hc := posSemidef_conj hσ.posSemidef ((N.kraus b)ᴴ)
    exact trace_mul_posSemidef_re_nonneg hQ_psd (by simpa [Matrix.conjTranspose_conjTranspose] using hc)
  have ha0 : ((1 - P) * (N.kraus a * σ * (N.kraus a)ᴴ)).trace.re = 0 := by
    rw [hsum_eq] at htr0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm_nn b)).mp htr0 a (Finset.mem_univ a)
  -- Since `(1 - P) = (1 - P)²` and `σ > 0`, `Tr(((1 - P) K_a) σ ((1 - P) K_a)ᴴ) = 0` implies `(1 - P) K_a = 0`:
  have hQKa_zero : (1 - P) * N.kraus a = 0 := by
    let M := (1 - P) * N.kraus a
    have hMσM_tr : (M * σ * Mᴴ).trace.re = 0 := by
      have hH : (1 - P).IsHermitian := hQ_psd.isHermitian
      have hsq : (1 - P) * (1 - P) = 1 - P := by
        have hP2 : P * P = P := by
          calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
            _ = V * Vᴴ := by rw [posSupportIso_mul_self, Matrix.mul_one]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]; abel
      have heq : (M * σ * Mᴴ).trace = ((1 - P) * (N.kraus a * σ * (N.kraus a)ᴴ)).trace := by
        dsimp [M]
        rw [Matrix.conjTranspose_mul, hH.eq]
        calc ((1 - P) * N.kraus a * σ * ((N.kraus a)ᴴ * (1 - P))).trace
            = ((1 - P) * ((1 - P) * N.kraus a * σ * (N.kraus a)ᴴ)).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (1 - P)]
          _ = (((1 - P) * (1 - P)) * (N.kraus a * σ * (N.kraus a)ᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = ((1 - P) * (N.kraus a * σ * (N.kraus a)ᴴ)).trace := by rw [hsq]
      rw [heq]; exact ha0
    have hMσM_psd : (M * σ * Mᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj hσ.posSemidef Mᴴ
    have hdiag0 : ∀ i : Fin d₂, (M * σ * Mᴴ) i i = 0 := fun i => by
      have hsum : ∑ j : Fin d₂, ((M * σ * Mᴴ) j j).re = 0 := by
        simpa [Matrix.trace, Complex.re_sum] using hMσM_tr
      have hre0 : ((M * σ * Mᴴ) i i).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (posSemidef_diag_entry hMσM_psd j).1)).mp hsum i (Finset.mem_univ i)
      exact Complex.ext hre0 (posSemidef_diag_entry hMσM_psd i).2
    ext i j
    -- Row `i` of `M` is `v_i = star (Mᴴ · i)`: `star v_i ⬝ᵥ σ v_i = (M * σ * Mᴴ) i i = 0`, so `v_i = 0`!
    let vi : Fin d₁ → ℂ := fun k => star (M i k)
    have hquad : star vi ⬝ᵥ σ.mulVec vi = 0 := by
      have h1 : star vi ⬝ᵥ σ.mulVec vi = (M * σ * Mᴴ) i i := by
        simp only [vi, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h1, hdiag0 i]
    have hvi0 : vi = 0 := by
      by_contra hne
      exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hσ).2 hne).ne' hquad
    have hkj := congrFun hvi0 j
    simp only [vi, Pi.zero_apply, star_eq_zero] at hkj
    exact hkj
  have h1 : N.kraus a - P * N.kraus a = 0 := by
    simpa [Matrix.sub_mul, Matrix.one_mul] using hQKa_zero
  exact (sub_eq_zero.mp h1).symm

/-- Co-restriction of `N : QuantumChannel d₁ d₂` onto the support of `N(σ)` (`σ > 0`).
Always yields a genuine quantum channel `QuantumChannel d₁ r` with **full-rank** output
`Vᴴ N(σ) V > 0`. -/
def corestrictChannel {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    {σ : Matrix (Fin d₁) (Fin d₁) ℂ} (hσ : σ.PosDef) :
    QuantumChannel d₁ (posSupportRank (applyMat_posSemidef N hσ.posSemidef)) where
  numKraus := N.numKraus
  kraus a := (posSupportIso (applyMat_posSemidef N hσ.posSemidef))ᴴ * N.kraus a
  tracePreserving := by
    let hNσ := applyMat_posSemidef N hσ.posSemidef
    let V := posSupportIso hNσ
    have hterm : ∀ a : Fin N.numKraus, (Vᴴ * N.kraus a)ᴴ * (Vᴴ * N.kraus a) = (N.kraus a)ᴴ * N.kraus a := fun a => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (N.kraus a)ᴴ * V * (Vᴴ * N.kraus a)
          = (N.kraus a)ᴴ * ((V * Vᴴ) * N.kraus a) := by simp only [Matrix.mul_assoc]
        _ = (N.kraus a)ᴴ * N.kraus a := by rw [kraus_lands_in_posSupport N hσ a]
    exact (Finset.sum_congr rfl fun a _ => hterm a).trans N.tracePreserving

lemma corestrictChannel_applyMat {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    {σ : Matrix (Fin d₁) (Fin d₁) ℂ} (hσ : σ.PosDef) (X : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (corestrictChannel N hσ).applyMat X =
      (posSupportIso (applyMat_posSemidef N hσ.posSemidef))ᴴ * N.applyMat X *
        posSupportIso (applyMat_posSemidef N hσ.posSemidef) := by
  change ∑ a : Fin N.numKraus, ((posSupportIso (applyMat_posSemidef N hσ.posSemidef))ᴴ * N.kraus a) * X *
      ((posSupportIso (applyMat_posSemidef N hσ.posSemidef))ᴴ * N.kraus a)ᴴ = _
  have hRHS : N.applyMat X = ∑ a : Fin N.numKraus, N.kraus a * X * (N.kraus a)ᴴ := rfl
  rw [hRHS, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

lemma corestrictChannel_applyMat_posDef {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    {σ : Matrix (Fin d₁) (Fin d₁) ℂ} (hσ : σ.PosDef) :
    ((corestrictChannel N hσ).applyMat σ).PosDef := by
  rw [corestrictChannel_applyMat]
  exact posSupportIso_corestrict_posDef (applyMat_posSemidef N hσ.posSemidef)

/-- Support-restricted `χ²_κ`-contraction coefficient `η_{χ²_κ}(N, σ)` valid for arbitrary
(possibly rank-deficient) outputs `N(σ)`. -/
def etaChiSqSupport (M : PetzMean) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (σ : Matrix (Fin d₁) (Fin d₁) ℂ) (hσ : σ.PosDef) : ℝ :=
  etaChiSq M (corestrictChannel N hσ) σ hσ (corestrictChannel_applyMat_posDef N hσ)

/-- Support-restricted dual `χ²_κ`-contraction coefficient `η^*_{χ²_κ}(N, σ)` valid for arbitrary
(possibly rank-deficient) outputs `N(σ)`. -/
def etaChiSqDualSupport (M : PetzMean) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (σ : Matrix (Fin d₁) (Fin d₁) ℂ) (hσ : σ.PosDef) : ℝ :=
  etaChiSqDual M (corestrictChannel N hσ) σ hσ (corestrictChannel_applyMat_posDef N hσ)

/-- Primal–dual equality on the support, including scalar input and pure output.
The supremum of an empty set of real ratios is zero on either side. -/
theorem etaChiSqSupport_eq_dual_all (M : PetzMonotoneMean) {d₁ d₂ : ℕ}
    (N : QuantumChannel d₁ d₂) (σ : Matrix (Fin d₁) (Fin d₁) ℂ) (hσ : σ.PosDef) :
    etaChiSqSupport M.toPetzMean N σ hσ = etaChiSqDualSupport M.toPetzMean N σ hσ :=
  etaChiSq_eq_etaChiSqDual M (corestrictChannel N hσ) σ hσ (corestrictChannel_applyMat_posDef N hσ)

/-- When `N(σ)` is already full rank, `etaChiSqSupport` agrees with `etaChiSq`. -/
lemma etaChiSqSupport_eq_etaChiSq_of_posDef (M : PetzMean) {d₁ d₂ : ℕ}
    (N : QuantumChannel d₁ d₂) (σ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (hσ : σ.PosDef) (hNσ : (N.applyMat σ).PosDef) :
    etaChiSqSupport M N σ hσ = etaChiSq M N σ hσ hNσ := by
  let hpsd := applyMat_posSemidef N hσ.posSemidef
  let V := posSupportIso hpsd
  have hV_l : Vᴴ * V = 1 := posSupportIso_mul_self hpsd
  have hV_r : V * Vᴴ = 1 := by
    have hP := posSupportIso_proj_eq hpsd
    have h1P : ∀ v : Fin d₂ → ℂ, (1 - V * Vᴴ).mulVec v = 0 := fun v => by
      let w := (1 - V * Vᴴ).mulVec v
      have hPw : (V * Vᴴ).mulVec w = 0 := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one]
        have hP2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
          calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
            _ = V * Vᴴ := by rw [hV_l, Matrix.mul_one]
        rw [hP2, sub_self, Matrix.zero_mulVec]
      have hSw : star w ⬝ᵥ (N.applyMat σ).mulVec w = 0 := by
        rw [← hP, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hH : (V * Vᴴ).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hst : star w ᵥ* (V * Vᴴ) = star ((V * Vᴴ).mulVec w) := by
          exact (by rw [Matrix.star_mulVec, hH.eq] : star ((V * Vᴴ).mulVec w) = star w ᵥ* (V * Vᴴ)).symm
        rw [hst, hPw, star_zero, zero_dotProduct]
      by_contra hw; exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hNσ).2 hw).ne' hSw
    have h0 : 1 - V * Vᴴ = 0 := by
      ext i j; have := congrFun (h1P (Pi.single j 1)) i; simpa [Matrix.mulVec_single] using this
    exact (sub_eq_zero.mp h0).symm
  unfold etaChiSqSupport etaChiSq
  congr 1; ext r
  have hnorm_eq : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ,
      petzPrimalNormSq M ((corestrictChannel N hσ).applyMat σ) (corestrictChannel_applyMat_posDef N hσ)
        ((corestrictChannel N hσ).applyMat X) =
      petzPrimalNormSq M (N.applyMat σ) hNσ (N.applyMat X) := fun X => by
    have h1 := petzPrimalNormSq_unitary_rect M V hV_l hV_r (N.applyMat σ) hNσ
      ((corestrictChannel N hσ).applyMat σ) (corestrictChannel_applyMat_posDef N hσ)
      (corestrictChannel_applyMat N hσ σ).symm (N.applyMat X)
    rw [← corestrictChannel_applyMat N hσ X] at h1
    exact h1.symm
  simp_rw [hnorm_eq]

/-- Key structural lemma: `etaChiSqSupport` of `N₁ ⊗ N₂` at `σ₁ ⊗ σ₂` equals `etaChiSq` of
`(corestrictChannel N₁ hσ₁) ⊗ (corestrictChannel N₂ hσ₂)` at `σ₁ ⊗ σ₂`. -/
lemma etaChiSqSupport_channelTensor_eq (M : PetzMean) {d₁ d₁' d₂ d₂' : ℕ}
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) :
    etaChiSqSupport M (channelTensor N₁ N₂) (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂) =
      etaChiSq M (channelTensor (corestrictChannel N₁ hσ₁) (corestrictChannel N₂ hσ₂))
        (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂)
        (by
          rw [channelTensor_applyMat_kron]
          exact kronMat_posDef (corestrictChannel_applyMat_posDef N₁ hσ₁)
            (corestrictChannel_applyMat_posDef N₂ hσ₂)) := by
  let hN12 := applyMat_posSemidef (channelTensor N₁ N₂) (kronMat_posDef hσ₁ hσ₂).posSemidef
  let V12 := posSupportIso hN12
  let V₁ := posSupportIso (applyMat_posSemidef N₁ hσ₁.posSemidef)
  let V₂ := posSupportIso (applyMat_posSemidef N₂ hσ₂.posSemidef)
  let W := kronMat V₁ V₂
  have hW_iso : Wᴴ * W = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, posSupportIso_mul_self, posSupportIso_mul_self, kronMat_one]
  -- Both `V12 * V12ᴴ` and `W * Wᴴ` are orthogonal projections onto the exact same range `supp(N₁(σ₁) ⊗ N₂(σ₂))`:
  have hProj_eq : V12 * V12ᴴ = W * Wᴴ := by
    let τ := (channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)
    have hWτ : (W * Wᴴ) * τ = τ := by
      dsimp [τ, W]
      rw [channelTensor_applyMat_kron, kronMat_conjTranspose, kronMat_mul, kronMat_mul,
        posSupportIso_proj_eq, posSupportIso_proj_eq]
    have hVτ : (V12 * V12ᴴ) * τ = τ := posSupportIso_proj_eq hN12
    -- `Wᴴ * τ * W` is PosDef, and `V12ᴴ * τ * V12` is PosDef, so `(1 - V12*V12ᴴ) * W = 0` and `(1 - W*Wᴴ) * V12 = 0`:
    have hWτW : (Wᴴ * τ * W).PosDef := by
      dsimp [τ, W]
      rw [channelTensor_applyMat_kron, kronMat_conjTranspose, kronMat_mul, kronMat_mul]
      exact kronMat_posDef (posSupportIso_corestrict_posDef _) (posSupportIso_corestrict_posDef _)
    have hVτV : (V12ᴴ * τ * V12).PosDef := posSupportIso_corestrict_posDef hN12
    -- Show `V12 * V12ᴴ * W = W`:
    have hVW : (V12 * V12ᴴ) * W = W := by
      have h1 : (1 - V12 * V12ᴴ) * W * (Wᴴ * τ * W) * ((1 - V12 * V12ᴴ) * W)ᴴ = 0 := by
        have hH : (1 - V12 * V12ᴴ).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hWτW_eq : W * (Wᴴ * τ * W) * Wᴴ = τ := by
          calc W * (Wᴴ * τ * W) * Wᴴ = ((W * Wᴴ) * τ) * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
            _ = τ * (W * Wᴴ) := by rw [hWτ]
            _ = ((W * Wᴴ) * τ)ᴴ := by
              rw [Matrix.conjTranspose_mul, hN12.isHermitian.eq]
              have : (W * Wᴴ)ᴴ = W * Wᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              rw [this]
            _ = τ := by rw [hWτ, hN12.isHermitian.eq]
        rw [Matrix.conjTranspose_mul, hH.eq]
        calc (1 - V12 * V12ᴴ) * W * (Wᴴ * τ * W) * (Wᴴ * (1 - V12 * V12ᴴ))
            = (1 - V12 * V12ᴴ) * (W * (Wᴴ * τ * W) * Wᴴ) * (1 - V12 * V12ᴴ) := by simp only [Matrix.mul_assoc]
          _ = ((1 - V12 * V12ᴴ) * τ) * (1 - V12 * V12ᴴ) := by rw [hWτW_eq]
          _ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hVτ, sub_self, Matrix.zero_mul]
      have h0 : (1 - V12 * V12ᴴ) * W = 0 := by
        ext i j
        let M := (1 - V12 * V12ᴴ) * W
        let vi : _ → ℂ := fun k => star (M i k)
        have hquad : star vi ⬝ᵥ (Wᴴ * τ * W).mulVec vi = 0 := by
          have h2 : star vi ⬝ᵥ (Wᴴ * τ * W).mulVec vi = (M * (Wᴴ * τ * W) * Mᴴ) i i := by
            simp only [vi, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Pi.star_apply, star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
          rw [h2, h1]; rfl
        have hvi0 : vi = 0 := by by_contra hne; exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hWτW).2 hne).ne' hquad
        simpa [vi] using congrFun hvi0 j
      exact (sub_eq_zero.mp (by simpa [Matrix.sub_mul, Matrix.one_mul] using h0)).symm
    -- Symmetrically, `W * Wᴴ * V12 = V12`:
    have hWV : (W * Wᴴ) * V12 = V12 := by
      have h1 : (1 - W * Wᴴ) * V12 * (V12ᴴ * τ * V12) * ((1 - W * Wᴴ) * V12)ᴴ = 0 := by
        have hH : (1 - W * Wᴴ).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hVτV_eq : V12 * (V12ᴴ * τ * V12) * V12ᴴ = τ := by
          calc V12 * (V12ᴴ * τ * V12) * V12ᴴ = ((V12 * V12ᴴ) * τ) * (V12 * V12ᴴ) := by simp only [Matrix.mul_assoc]
            _ = τ * (V12 * V12ᴴ) := by rw [hVτ]
            _ = ((V12 * V12ᴴ) * τ)ᴴ := by
              rw [Matrix.conjTranspose_mul, hN12.isHermitian.eq]
              have : (V12 * V12ᴴ)ᴴ = V12 * V12ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              rw [this]
            _ = τ := by rw [hVτ, hN12.isHermitian.eq]
        rw [Matrix.conjTranspose_mul, hH.eq]
        calc (1 - W * Wᴴ) * V12 * (V12ᴴ * τ * V12) * (V12ᴴ * (1 - W * Wᴴ))
            = (1 - W * Wᴴ) * (V12 * (V12ᴴ * τ * V12) * V12ᴴ) * (1 - W * Wᴴ) := by simp only [Matrix.mul_assoc]
          _ = ((1 - W * Wᴴ) * τ) * (1 - W * Wᴴ) := by rw [hVτV_eq]
          _ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hWτ, sub_self, Matrix.zero_mul]
      have h0 : (1 - W * Wᴴ) * V12 = 0 := by
        ext i j
        let M := (1 - W * Wᴴ) * V12
        let vi : _ → ℂ := fun k => star (M i k)
        have hquad : star vi ⬝ᵥ (V12ᴴ * τ * V12).mulVec vi = 0 := by
          have h2 : star vi ⬝ᵥ (V12ᴴ * τ * V12).mulVec vi = (M * (V12ᴴ * τ * V12) * Mᴴ) i i := by
            simp only [vi, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Pi.star_apply, star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
          rw [h2, h1]; rfl
        have hvi0 : vi = 0 := by by_contra hne; exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hVτV).2 hne).ne' hquad
        simpa [vi] using congrFun hvi0 j
      exact (sub_eq_zero.mp (by simpa [Matrix.sub_mul, Matrix.one_mul] using h0)).symm
    have h1 : (V12 * V12ᴴ) * (W * Wᴴ) = W * Wᴴ := by rw [← Matrix.mul_assoc, hVW]
    have h2 : (W * Wᴴ) * (V12 * V12ᴴ) = V12 * V12ᴴ := by rw [← Matrix.mul_assoc, hWV]
    calc V12 * V12ᴴ = (W * Wᴴ) * (V12 * V12ᴴ) := h2.symm
      _ = ((V12 * V12ᴴ) * (W * Wᴴ))ᴴ := by
          rw [Matrix.conjTranspose_mul]
          have hH1 : (V12 * V12ᴴ)ᴴ = V12 * V12ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          have hH2 : (W * Wᴴ)ᴴ = W * Wᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          rw [hH1, hH2]
      _ = (W * Wᴴ)ᴴ := by rw [h1]
      _ = W * Wᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- Therefore `Q := V12ᴴ * W` is unitary (`Qᴴ * Q = 1`, `Q * Qᴴ = 1`) and intertwines the two outputs!
  let Q := V12ᴴ * W
  have hQ_l : Qᴴ * Q = 1 := by
    calc (V12ᴴ * W)ᴴ * (V12ᴴ * W)
        = Wᴴ * (V12 * V12ᴴ) * W := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * (W * Wᴴ) * W := by rw [hProj_eq]
      _ = (Wᴴ * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW_iso, Matrix.one_mul]
  have hQ_r : Q * Qᴴ = 1 := by
    calc (V12ᴴ * W) * (V12ᴴ * W)ᴴ
        = V12ᴴ * (W * Wᴴ) * V12 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = V12ᴴ * (V12 * V12ᴴ) * V12 := by rw [← hProj_eq]
      _ = (V12ᴴ * V12) * (V12ᴴ * V12) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [posSupportIso_mul_self, Matrix.one_mul]
  have hQ_conj : ∀ X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ,
      Qᴴ * ((corestrictChannel (channelTensor N₁ N₂) (kronMat_posDef hσ₁ hσ₂)).applyMat X) * Q =
        (channelTensor (corestrictChannel N₁ hσ₁) (corestrictChannel N₂ hσ₂)).applyMat X := fun X => by
    rw [corestrictChannel_applyMat]
    have hRHS : (channelTensor (corestrictChannel N₁ hσ₁) (corestrictChannel N₂ hσ₂)).applyMat X =
        Wᴴ * (channelTensor N₁ N₂).applyMat X * W := by
      rw [channelTensor_applyMat_eq, channelTensor_applyMat_eq]
      unfold tensorChannelApply corestrictChannel
      dsimp only
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hK : kronMat (V₁ᴴ * N₁.kraus a) (V₂ᴴ * N₂.kraus b) = Wᴴ * kronMat (N₁.kraus a) (N₂.kraus b) := by
        dsimp [W]; rw [kronMat_conjTranspose, kronMat_mul]
      rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    rw [hRHS]
    dsimp [Q]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Wᴴ * V12 * (V12ᴴ * (channelTensor N₁ N₂).applyMat X * V12) * (V12ᴴ * W)
        = Wᴴ * (V12 * V12ᴴ) * (channelTensor N₁ N₂).applyMat X * (V12 * V12ᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (W * Wᴴ) * (channelTensor N₁ N₂).applyMat X * (W * Wᴴ) * W := by rw [hProj_eq]
      _ = (Wᴴ * W) * Wᴴ * (channelTensor N₁ N₂).applyMat X * W * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (channelTensor N₁ N₂).applyMat X * W := by rw [hW_iso, Matrix.one_mul, Matrix.mul_one]
  -- Unitary invariance of `petzPrimalNormSq` under `Q`:
  unfold etaChiSqSupport etaChiSq
  congr 1; ext r
  have hpd2 : ((channelTensor (corestrictChannel N₁ hσ₁) (corestrictChannel N₂ hσ₂)).applyMat (kronMat σ₁ σ₂)).PosDef := by
    rw [channelTensor_applyMat_kron]
    exact kronMat_posDef (corestrictChannel_applyMat_posDef N₁ hσ₁) (corestrictChannel_applyMat_posDef N₂ hσ₂)
  have hnorm_eq : ∀ X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ,
      petzPrimalNormSq M ((corestrictChannel (channelTensor N₁ N₂) (kronMat_posDef hσ₁ hσ₂)).applyMat (kronMat σ₁ σ₂))
        (corestrictChannel_applyMat_posDef _ _)
        ((corestrictChannel (channelTensor N₁ N₂) (kronMat_posDef hσ₁ hσ₂)).applyMat X) =
      petzPrimalNormSq M ((channelTensor (corestrictChannel N₁ hσ₁) (corestrictChannel N₂ hσ₂)).applyMat (kronMat σ₁ σ₂))
        hpd2
        ((channelTensor (corestrictChannel N₁ hσ₁) (corestrictChannel N₂ hσ₂)).applyMat X) := fun X => by
    have h1 := petzPrimalNormSq_unitary_rect M Q hQ_l hQ_r _ (corestrictChannel_applyMat_posDef _ _) _ hpd2
      (hQ_conj (kronMat σ₁ σ₂)) ((corestrictChannel (channelTensor N₁ N₂) (kronMat_posDef hσ₁ hσ₂)).applyMat X)
    rwa [hQ_conj X] at h1
  simp_rw [hnorm_eq]

/-! ### 3. Theorem 3 for Possibly Rank-Deficient Outputs -/

/-- A PSD matrix `τ` is **flat on its support** if `τ = (rank τ)⁻¹ • P` where `P = V * Vᴴ` is
its support projection (equivalently, `Vᴴ * τ * V = maxMixedMat (rank τ)`). -/
def IsFlatOnSupport {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosSemidef) : Prop :=
  (posSupportIso hτ)ᴴ * τ * posSupportIso hτ = maxMixedMat (posSupportRank hτ)

/-- **Theorem 3 (Case 1, possibly rank-deficient outputs):**
Whenever `σ₁ = I / d₁`, for any `PetzMonotoneMean` (in particular SLD, BKM, and Wigner–Yanase):
`η_{χ²_κ}(N₁ ⊗ N₂, (I/d₁) ⊗ σ₂) = max{η_{χ²_κ}(N₁, I/d₁), η_{χ²_κ}(N₂, σ₂)}`. -/
theorem halfTracial_tensorization_rankDef (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hσ₂ : σ₂.PosDef) (hσ₂_tr : σ₂.trace = 1) :
    etaChiSqSupport M.toPetzMean (channelTensor N₁ N₂)
        (kronMat (maxMixedMat d₁) σ₂) (kronMat_posDef (maxMixedMat_posDef (by omega)) hσ₂) =
      max (etaChiSqSupport M.toPetzMean N₁ (maxMixedMat d₁) (maxMixedMat_posDef (by omega)))
          (etaChiSqSupport M.toPetzMean N₂ σ₂ hσ₂) := by
  rw [etaChiSqSupport_channelTensor_eq]
  exact halfTracial_tensorization M hd₁ hd₂
    (corestrictChannel N₁ (maxMixedMat_posDef (by omega)))
    (corestrictChannel N₂ hσ₂) σ₂ hσ₂ hσ₂_tr
    (corestrictChannel_applyMat_posDef N₁ _) (corestrictChannel_applyMat_posDef N₂ hσ₂)

/-- **Theorem 3 (Case 2, possibly rank-deficient outputs):**
Whenever `N₁(σ₁)` is flat on its support (`N₁(σ₁) = P₁ / rank(P₁)`), for any `PetzMonotoneMean`
(in particular SLD, BKM, and Wigner–Yanase):
`η_{χ²_κ}(N₁ ⊗ N₂, σ₁ ⊗ σ₂) = max{η_{χ²_κ}(N₁, σ₁), η_{χ²_κ}(N₂, σ₂)}`. -/
theorem outputTracial_tensorization_rankDef (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hflat : IsFlatOnSupport (applyMat_posSemidef N₁ hσ₁.posSemidef)) :
    etaChiSqSupport M.toPetzMean (channelTensor N₁ N₂)
        (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂) =
      max (etaChiSqSupport M.toPetzMean N₁ σ₁ hσ₁)
          (etaChiSqSupport M.toPetzMean N₂ σ₂ hσ₂) := by
  have hr_pos : 0 < posSupportRank (applyMat_posSemidef N₁ hσ₁.posSemidef) := by
    by_contra h0
    have hr0 : posSupportRank (applyMat_posSemidef N₁ hσ₁.posSemidef) = 0 := by omega
    have htr1 : ((corestrictChannel N₁ hσ₁).applyMat σ₁).trace = 1 := by
      rw [applyMat_trace_eq, hσ₁_tr]
    have htr0 : ((corestrictChannel N₁ hσ₁).applyMat σ₁).trace = 0 := by
      simp [Matrix.trace, hr0]
    rw [htr0] at htr1; norm_num at htr1
  have hflat' : (corestrictChannel N₁ hσ₁).applyMat σ₁ =
      maxMixedMat (posSupportRank (applyMat_posSemidef N₁ hσ₁.posSemidef)) := by
    rw [corestrictChannel_applyMat]; exact hflat
  rw [etaChiSqSupport_channelTensor_eq]
  exact outputTracial_tensorization M hd₁ hr_pos hd₂
    (corestrictChannel N₁ hσ₁) (corestrictChannel N₂ hσ₂) σ₁ σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr
    hflat' (corestrictChannel_applyMat_posDef N₂ hσ₂)

/-! ### 4. Corollary 1: Non-Flatness on Support & Non-Locality of Umegaki Violations -/

/-- **Corollary 1(1) (non-flatness on support):**
If `η_{χ²_κ}(N₁ ⊗ N₂, σ₁ ⊗ σ₂) > max{η_{χ²_κ}(N₁, σ₁), η_{χ²_κ}(N₂, σ₂)}` (with possibly
rank-deficient outputs), then none of `σ₁, σ₂, N₁(σ₁), N₂(σ₂)` is flat on its support. -/
theorem corollary1_nonflat_on_support (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hviol : max (etaChiSqSupport M.toPetzMean N₁ σ₁ hσ₁) (etaChiSqSupport M.toPetzMean N₂ σ₂ hσ₂) <
      etaChiSqSupport M.toPetzMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂)) :
    σ₁ ≠ maxMixedMat d₁ ∧ σ₂ ≠ maxMixedMat d₂ ∧
    ¬ IsFlatOnSupport (applyMat_posSemidef N₁ hσ₁.posSemidef) ∧
    ¬ IsFlatOnSupport (applyMat_posSemidef N₂ hσ₂.posSemidef) := by
  have hswap : etaChiSqSupport M.toPetzMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂) =
      etaChiSqSupport M.toPetzMean (channelTensor N₂ N₁) (kronMat σ₂ σ₁) (kronMat_posDef hσ₂ hσ₁) := by
    rw [etaChiSqSupport_channelTensor_eq, etaChiSqSupport_channelTensor_eq]
    exact swap_etaChiSq M.toPetzMean (corestrictChannel N₁ hσ₁) (corestrictChannel N₂ hσ₂) σ₁ σ₂ hσ₁ hσ₂
      (corestrictChannel_applyMat_posDef N₁ hσ₁) (corestrictChannel_applyMat_posDef N₂ hσ₂)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1; subst h1
    have heq := halfTracial_tensorization_rankDef M hd₁ hd₂ N₁ N₂ σ₂ hσ₂ hσ₂_tr
    linarith
  · intro h2; subst h2
    have heq := halfTracial_tensorization_rankDef M hd₂ hd₁ N₂ N₁ σ₁ hσ₁ hσ₁_tr
    rw [hswap, max_comm] at hviol; linarith
  · intro h3
    have heq := outputTracial_tensorization_rankDef M hd₁ hd₂ N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr h3
    linarith
  · intro h4
    have heq := outputTracial_tensorization_rankDef M hd₂ hd₁ N₂ N₁ σ₂ σ₁ hσ₂ hσ₁ hσ₂_tr hσ₁_tr h4
    rw [hswap, max_comm] at hviol; linarith

/-- **Corollary 1(2) (non-locality of Umegaki violations at half-tracial or output-tracial
product references):** For `κ = BKM`, at any full-rank product reference `σ = σ₁ ⊗ σ₂` where
either `σ₁ = I/d₁` or `N₁(σ₁) = I/d₁'`, every local Umegaki relative-entropy contraction ratio
along any traceless Hermitian direction `X ≠ 0` is bounded above by
`max{η_{χ²_BKM}(N₁, σ₁), η_{χ²_BKM}(N₂, σ₂)}`. -/
theorem corollary1_bkm_local_no_violation {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : 0 < d₁') (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : DensityMatrix d₁) (σ₂ : DensityMatrix d₂)
    (hσ₁ : σ₁.mat.PosDef) (hσ₂ : σ₂.mat.PosDef)
    (hN₁ : (N₁.applyMat σ₁.mat).PosDef) (hN₂ : (N₂.applyMat σ₂.mat).PosDef)
    (htrac : σ₁.mat = maxMixedMat d₁ ∨ N₁.applyMat σ₁.mat = maxMixedMat d₁')
    (X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (hXH : X.IsHermitian) (hXtr : X.trace = 0) (hXne : X ≠ 0)
    (δ : ℝ) (hδ : 0 < δ)
    (hpos : ∀ t : ℝ, 0 ≤ t → t ≤ δ → (kronMat σ₁.mat σ₂.mat + (t : ℂ) • X).PosDef) :
    let σ : DensityMatrix (d₁ * d₂) :=
      { mat := kronMat σ₁.mat σ₂.mat
        posSemidef := (kronMat_posDef hσ₁ hσ₂).posSemidef
        trace_one := by rw [kronMat_trace, σ₁.trace_one, σ₂.trace_one, mul_one] }
    let N := channelTensor N₁ N₂
    Tendsto (fun t : ℝ =>
      if ht : 0 < t ∧ t ≤ δ then
        let ρt : DensityMatrix (d₁ * d₂) :=
          { mat := σ.mat + (t : ℂ) • X
            posSemidef := (hpos t ht.1.le ht.2).posSemidef
            trace_one := by rw [Matrix.trace_add, Matrix.trace_smul, σ.trace_one, hXtr, smul_zero, add_zero] }
        (umegakiRelEntropy.D (applyDensity N ρt) (applyDensity N σ)).toReal /
          (umegakiRelEntropy.D ρt σ).toReal
      else 0) (𝓝[>] 0)
      (𝓝 (petzPrimalNormSq bkmMean (N.applyMat σ.mat)
            (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) (N.applyMat X) /
          petzPrimalNormSq bkmMean σ.mat (kronMat_posDef hσ₁ hσ₂) X)) ∧
    petzPrimalNormSq bkmMean (N.applyMat σ.mat)
        (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) (N.applyMat X) /
      petzPrimalNormSq bkmMean σ.mat (kronMat_posDef hσ₁ hσ₂) X ≤
      max (etaChiSq bkmMean N₁ σ₁.mat hσ₁ hN₁) (etaChiSq bkmMean N₂ σ₂.mat hσ₂ hN₂) := by
  intro σ N
  have hσ_pd : σ.mat.PosDef := kronMat_posDef hσ₁ hσ₂
  have hNσ_pd : (N.applyMat σ.mat).PosDef := by
    change ((channelTensor N₁ N₂).applyMat (kronMat σ₁.mat σ₂.mat)).PosDef
    rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂
  have hden_pos : 0 < petzPrimalNormSq bkmMean σ.mat hσ_pd X :=
    petzPrimalNormSq_pos_of_ne_zero bkmMean hσ_pd hXne
  constructor
  · have hlim_in := umegaki_bkm_local_limit σ hσ_pd X hXH hXtr hδ hpos
    have hpos_out : ∀ t : ℝ, 0 ≤ t → t ≤ δ →
        ((applyDensity N σ).mat + (t : ℂ) • N.applyMat X).PosDef := fun t ht0 htδ => by
      have hmat : (applyDensity N σ).mat + (t : ℂ) • N.applyMat X = N.applyMat (σ.mat + (t : ℂ) • X) := by
        change N.applyMat σ.mat + (t : ℂ) • N.applyMat X = N.applyMat (σ.mat + (t : ℂ) • X)
        unfold QuantumChannel.applyMat
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum]
      rw [hmat]
      -- `N` maps positive definite to positive definite since `N(σ) > 0` and `σ + tX ≥ c σ`?
      -- Even simpler: `N(σ + tX) = (1 - ε) N(σ) + ε N(σ + (t/ε) X)`! No, `t ≤ δ` might be `t = δ`.
      -- Wait: `σ + tX > 0` has `λ_min > 0`, so `σ + tX ≥ c σ` for some `c > 0`, hence `N(σ + tX) ≥ c N(σ) > 0`!
      have hmin : ∃ c : ℝ, 0 < c ∧ (σ.mat + (t : ℂ) • X - (c : ℂ) • σ.mat).PosSemidef := by
        let hA := hpos t ht0 htδ
        let evA := hA.isHermitian.eigenvalues
        let evσ := hσ_pd.isHermitian.eigenvalues
        have hne_fin : (Finset.univ : Finset (Fin (d₁ * d₂))).Nonempty :=
          ⟨⟨0, by nlinarith⟩, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ evA hne_fin
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ evσ hne_fin
        have hmin_pos : 0 < evA i₀ := hA.eigenvalues_pos i₀
        have hmax_pos : 0 < evσ j₀ := hσ_pd.eigenvalues_pos j₀
        let c := evA i₀ / evσ j₀
        refine ⟨c, div_pos hmin_pos hmax_pos, ?_⟩
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hA.isHermitian.sub (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hσ_pd.isHermitian.eq]), fun v => ?_⟩
        -- Bound `vᴴ (A - c σ) v ≥ (evA i₀ - c evσ j₀) ‖v‖² = 0`:
        have h1 : ∀ (m : ℝ) (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (hM : M.PosDef),
            (∀ k, m ≤ hM.isHermitian.eigenvalues k) →
            ((m : ℂ) * (star v ⬝ᵥ v)) ≤ star v ⬝ᵥ M.mulVec v := by
          intro m M hM hm
          let U := hermEigUnitary hM.isHermitian
          let w := Uᴴ.mulVec v
          have hw : star w ⬝ᵥ w = star v ⬝ᵥ v := by
            dsimp [w]
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
              Matrix.vecMul_vecMul, hermEigUnitary_self_mul, Matrix.vecMul_one]
          have hq : star v ⬝ᵥ M.mulVec v = ∑ k, (hM.isHermitian.eigenvalues k : ℂ) * (star (w k) * w k) := by
            conv_lhs => rw [hermEig_spectral hM.isHermitian]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            have hsw : star w = star v ᵥ* U := by
              dsimp [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
            rw [← hsw]
            change star w ⬝ᵥ (Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ))).mulVec w = _
            simp [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hq, ← hw]
          simp only [dotProduct, Pi.star_apply, star_mul_eq_norm_sq, Finset.mul_sum, ← Complex.ofReal_mul,
            ← Complex.ofReal_sum, Complex.real_le_real]
          exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hm k) (sq_nonneg _)
        have h2 : star v ⬝ᵥ σ.mat.mulVec v ≤ ((evσ j₀ : ℂ) * (star v ⬝ᵥ v)) := by
          let U := hermEigUnitary hσ_pd.isHermitian
          let w := Uᴴ.mulVec v
          have hw : star w ⬝ᵥ w = star v ⬝ᵥ v := by
            dsimp [w]
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
              Matrix.vecMul_vecMul, hermEigUnitary_self_mul, Matrix.vecMul_one]
          have hq : star v ⬝ᵥ σ.mat.mulVec v = ∑ k, (evσ k : ℂ) * (star (w k) * w k) := by
            conv_lhs => rw [hermEig_spectral hσ_pd.isHermitian]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            have hsw : star w = star v ᵥ* U := by
              dsimp [w]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
            rw [← hsw]
            change star w ⬝ᵥ (Matrix.diagonal (fun k => (evσ k : ℂ))).mulVec w = _
            simp [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hq, ← hw]
          simp only [dotProduct, Pi.star_apply, star_mul_eq_norm_sq, Finset.mul_sum, ← Complex.ofReal_mul,
            ← Complex.ofReal_sum, Complex.real_le_real]
          exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hj₀ k (Finset.mem_univ k)) (sq_nonneg _)
        have hlb := h1 (evA i₀) (σ.mat + (t : ℂ) • X) hA (fun k => hi₀ k (Finset.mem_univ k))
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
        have hcmul : (c : ℂ) * (star v ⬝ᵥ σ.mat.mulVec v) ≤ (c : ℂ) * ((evσ j₀ : ℂ) * (star v ⬝ᵥ v)) := by
          have := mul_le_mul_of_nonneg_left h2 (Complex.zero_le_real.mpr (div_pos hmin_pos hmax_pos).le)
          exact this
        have hce : (c : ℂ) * (evσ j₀ : ℂ) = (evA i₀ : ℂ) := by
          dsimp [c]; rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hmax_pos.ne']
        calc (c : ℂ) * (star v ⬝ᵥ σ.mat.mulVec v)
            ≤ (c : ℂ) * ((evσ j₀ : ℂ) * (star v ⬝ᵥ v)) := hcmul
          _ = (evA i₀ : ℂ) * (star v ⬝ᵥ v) := by rw [← mul_assoc, hce]
          _ ≤ star v ⬝ᵥ (σ.mat + (t : ℂ) • X).mulVec v := hlb
      obtain ⟨c, hc_pos, hdiff_psd⟩ := hmin
      have hN_diff : (N.applyMat (σ.mat + (t : ℂ) • X) - (c : ℂ) • N.applyMat σ.mat).PosSemidef := by
        have heq : N.applyMat (σ.mat + (t : ℂ) • X) - (c : ℂ) • N.applyMat σ.mat =
            N.applyMat (σ.mat + (t : ℂ) • X - (c : ℂ) • σ.mat) := by
          unfold QuantumChannel.applyMat
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, Finset.smul_sum]
        rw [heq]; exact applyMat_posSemidef N hdiff_psd
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨(applyMat_posSemidef N (hpos t ht0 htδ).posSemidef).isHermitian, fun v hv => ?_⟩
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN_diff).2 v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h1
      have h2 : 0 < (c : ℂ) * (star v ⬝ᵥ (N.applyMat σ.mat).mulVec v) :=
        mul_pos (Complex.zero_lt_real.mpr hc_pos) ((Matrix.posDef_iff_dotProduct_mulVec.mp hNσ_pd).2 hv)
      exact lt_of_lt_of_le h2 h1
    have hlim_out := umegaki_bkm_local_limit (applyDensity N σ) hNσ_pd (N.applyMat X)
      (applyMat_isHermitian N hXH) (by rw [applyMat_trace_eq N X, hXtr]) hδ hpos_out
    have hdiv := hlim_out.div hlim_in hden_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
    have ht : 0 < t ∧ t ≤ δ := ⟨ht0, htδ.le⟩
    simp only [Pi.div_apply, ht, and_self, ↓reduceDIte]
    have hmat_out : (applyDensity N σ).mat + (t : ℂ) • N.applyMat X =
        (applyDensity N ⟨σ.mat + (t : ℂ) • X, (hpos t ht0.le htδ.le).posSemidef, by
          rw [Matrix.trace_add, Matrix.trace_smul, σ.trace_one, hXtr, smul_zero, add_zero]⟩).mat := by
      change N.applyMat σ.mat + (t : ℂ) • N.applyMat X = N.applyMat (σ.mat + (t : ℂ) • X)
      unfold QuantumChannel.applyMat
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum]
    have hdens_out : (⟨(applyDensity N σ).mat + (t : ℂ) • N.applyMat X, (hpos_out t ht0.le htδ.le).posSemidef, by
        rw [Matrix.trace_add, Matrix.trace_smul, (applyDensity N σ).trace_one, applyMat_trace_eq N X, hXtr, smul_zero, add_zero]⟩ : DensityMatrix _) =
        applyDensity N ⟨σ.mat + (t : ℂ) • X, (hpos t ht0.le htδ.le).posSemidef, by
          rw [Matrix.trace_add, Matrix.trace_smul, σ.trace_one, hXtr, smul_zero, add_zero]⟩ :=
      densityMatrix_ext hmat_out
    rw [hdens_out]
    have ht_ne : t ≠ 0 := ht0.ne'
    field_simp [ht_ne]
  · have hle_eta : petzPrimalNormSq bkmMean (N.applyMat σ.mat) hNσ_pd (N.applyMat X) /
        petzPrimalNormSq bkmMean σ.mat hσ_pd X ≤ etaChiSq bkmMean N σ.mat hσ_pd hNσ_pd :=
      le_csSup (etaChiSq_set_bddAbove_of_monotoneMean bkmMonotoneMean N σ.mat hσ_pd hNσ_pd)
        ⟨X, hXH, hXtr, hXne, rfl⟩
    refine hle_eta.trans ?_
    rcases htrac with h1 | h2
    · have heq := halfTracial_tensorization bkmMonotoneMean hd₁ hd₂ N₁ N₂ σ₂.mat hσ₂ σ₂.trace_one
        (by rw [← h1]; exact hN₁) hN₂
      have hmatch : etaChiSq bkmMean N σ.mat hσ_pd hNσ_pd =
          etaChiSq bkmMonotoneMean.toPetzMean (channelTensor N₁ N₂) (kronMat (maxMixedMat d₁) σ₂.mat)
            (kronMat_posDef (maxMixedMat_posDef (by omega)) hσ₂)
            (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef (by rw [← h1]; exact hN₁) hN₂) := by
        unfold etaChiSq; simp [N, σ, h1]; rfl
      rw [hmatch, heq]
      have h1' : etaChiSq bkmMonotoneMean.toPetzMean N₁ (maxMixedMat d₁) (maxMixedMat_posDef (by omega)) (by rw [← h1]; exact hN₁) =
          etaChiSq bkmMean N₁ σ₁.mat hσ₁ hN₁ := by unfold etaChiSq; simp [h1]; rfl
      rw [h1']; exact le_rfl
    · have heq := outputTracial_tensorization bkmMonotoneMean hd₁ hd₁' hd₂ N₁ N₂ σ₁.mat σ₂.mat
        hσ₁ hσ₂ σ₁.trace_one σ₂.trace_one h2 hN₂
      have hmatch : etaChiSq bkmMean N σ.mat hσ_pd hNσ_pd =
          etaChiSq bkmMonotoneMean.toPetzMean (channelTensor N₁ N₂) (kronMat σ₁.mat σ₂.mat)
            (kronMat_posDef hσ₁ hσ₂)
            (by rw [channelTensor_applyMat_kron, h2]; exact kronMat_posDef (maxMixedMat_posDef hd₁') hN₂) := by
        unfold etaChiSq; simp [N, σ]; rfl
      rw [hmatch, heq]
      have h2' : etaChiSq bkmMonotoneMean.toPetzMean N₁ σ₁.mat hσ₁ (by rw [h2]; exact maxMixedMat_posDef hd₁') =
          etaChiSq bkmMean N₁ σ₁.mat hσ₁ hN₁ := by unfold etaChiSq; rfl
      rw [h2']; exact le_rfl

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries