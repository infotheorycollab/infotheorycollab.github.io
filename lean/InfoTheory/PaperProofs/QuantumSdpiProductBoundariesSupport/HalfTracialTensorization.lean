import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.TensorPowerCoherence

/-! Theorem 3 (Case 1: Half-tracial input Petz `χ²_κ`-tensorization) and shared
bipartite Petz `χ²_κ` infrastructure (`kronMat_posDef`, `petzPrimalNormSq_kron`,
`petzDualNormSq_kron`, `petzPrimalNormSq_pythagoras`, `partialTraceB_channelTensor`). -/

open scoped Matrix BigOperators Topology ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- A symmetric Petz monotone mean satisfying Petz's data-processing inequality
(Petz 1996, Thm. 5; eq. (6) of the manuscript). -/
structure PetzMonotoneMean extends PetzMean where
  dpi : ∀ {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂)
    (σ : Matrix (Fin d₁) (Fin d₁) ℂ) (hσ : σ.PosDef) (hΦσ : (Φ.applyMat σ).PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ), X.IsHermitian →
    petzPrimalNormSq toPetzMean (Φ.applyMat σ) hΦσ (Φ.applyMat X) ≤
      petzPrimalNormSq toPetzMean σ hσ X

/-- Dual Petz DPI follows immediately from primal Petz DPI via Cauchy-Schwarz. -/
theorem PetzMonotoneMean.dual_dpi (M : PetzMonotoneMean) {d₁ d₂ : ℕ}
    (Φ : QuantumChannel d₁ d₂) (σ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (hσ : σ.PosDef) (hΦσ : (Φ.applyMat σ).PosDef)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) (hY : Y.IsHermitian) :
    petzDualNormSq M.toPetzMean σ hσ (channelAdjoint Φ Y) ≤
      petzDualNormSq M.toPetzMean (Φ.applyMat σ) hΦσ Y := by
  let Uσ := hermEigUnitary hσ.isHermitian
  have hUσ_l : Uσᴴ * Uσ = 1 := hermEigUnitary_mul_self hσ.isHermitian
  let B : Matrix (Fin d₁) (Fin d₁) ℂ := Uσᴴ * channelAdjoint Φ Y * Uσ
  let Xeig : Matrix (Fin d₁) (Fin d₁) ℂ :=
    Matrix.of fun i j => (M.m (hσ.isHermitian.eigenvalues i) (hσ.isHermitian.eigenvalues j) : ℂ) * B i j
  let X : Matrix (Fin d₁) (Fin d₁) ℂ := Uσ * Xeig * Uσᴴ
  have hUXU : Uσᴴ * X * Uσ = Xeig := by
    dsimp [X]; simp only [Matrix.mul_assoc, hUσ_l, Matrix.mul_one]
    rw [← Matrix.mul_assoc Uσᴴ Uσ, hUσ_l, Matrix.one_mul]
  have hΦY : (channelAdjoint Φ Y).IsHermitian := channelAdjoint_isHermitian Φ hY
  have hB : B.IsHermitian := by
    change (Uσᴴ * channelAdjoint Φ Y * Uσ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hΦY.eq, ← Matrix.mul_assoc]
  have hXeig_H : Xeig.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Xeig, Matrix.of_apply, map_mul, Complex.star_def,
      Complex.conj_ofReal, M.symm (hσ.isHermitian.eigenvalues j)]
    have hji : star (B j i) = B i j := congrFun (congrFun hB i) j
    simpa [Complex.star_def] using
      congrArg ((M.m (hσ.isHermitian.eigenvalues i) (hσ.isHermitian.eigenvalues j) : ℂ) * ·) hji
  have hX_H : X.IsHermitian := by
    change (Uσ * Xeig * Uσᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hXeig_H.eq, ← Matrix.mul_assoc]
  have hX_norm : petzPrimalNormSq M.toPetzMean σ hσ X =
      petzDualNormSq M.toPetzMean σ hσ (channelAdjoint Φ Y) := by
    unfold petzPrimalNormSq petzDualNormSq weightedMatrixForm
    change ∑ i, ∑ j, (M.m _ _)⁻¹ * Complex.normSq ((Uσᴴ * X * Uσ) i j) =
      ∑ i, ∑ j, M.m _ _ * Complex.normSq (B i j)
    rw [hUXU]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Xeig, Matrix.of_apply, map_mul, Complex.normSq_ofReal]
    have hm := (M.pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)).ne'
    field_simp [hm]
  have hpair : ((Φ.applyMat X)ᴴ * Y).trace =
      (petzDualNormSq M.toPetzMean σ hσ (channelAdjoint Φ Y) : ℂ) := by
    have hΦX_H : (Φ.applyMat X).IsHermitian := applyMat_isHermitian Φ hX_H
    rw [hΦX_H.eq, ← channelAdjoint_trace_duality]
    have h1 : (X * channelAdjoint Φ Y).trace = (Xeig * B).trace := by
      dsimp [X, B]
      calc (Uσ * Xeig * Uσᴴ * channelAdjoint Φ Y).trace
          = (Uσ * (Xeig * Uσᴴ * channelAdjoint Φ Y)).trace := by simp only [Matrix.mul_assoc]
        _ = (Xeig * Uσᴴ * channelAdjoint Φ Y * Uσ).trace := Matrix.trace_mul_comm Uσ _
        _ = (Xeig * (Uσᴴ * channelAdjoint Φ Y * Uσ)).trace := by simp only [Matrix.mul_assoc]
    rw [h1]
    unfold petzDualNormSq weightedMatrixForm
    push_cast
    change (Xeig * B).trace = ∑ i, ∑ j, (M.m _ _ : ℂ) * (Complex.normSq (B i j) : ℂ)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Xeig, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : B j i = star (B i j) := (congrFun (congrFun hB j) i).symm
    rw [hji, mul_assoc, Complex.star_def, Complex.mul_conj]
  have hcs := petz_cauchy_schwarz M.toPetzMean hΦσ (Φ.applyMat X) Y
  rw [hpair, Complex.normSq_ofReal] at hcs
  have hdpi := M.dpi Φ σ hσ hΦσ X hX_H
  rw [hX_norm] at hdpi
  set v := petzDualNormSq M.toPetzMean σ hσ (channelAdjoint Φ Y)
  have hv : 0 ≤ v := petzDualNormSq_nonneg M.toPetzMean hσ _
  rcases eq_or_lt_of_le hv with hv0 | hvpos
  · rw [← hv0]; exact petzDualNormSq_nonneg M.toPetzMean hΦσ Y
  · have h1 : v * v ≤ v * petzDualNormSq M.toPetzMean (Φ.applyMat σ) hΦσ Y :=
      hcs.trans (mul_le_mul_of_nonneg_right hdpi (petzDualNormSq_nonneg M.toPetzMean hΦσ Y))
    nlinarith

/-- Evaluation of `kronMat` at `finProdFinEquiv` indices. -/
theorem kronMat_finProdFinEquiv {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (i₁ : Fin m₁) (i₂ : Fin m₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    kronMat A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = A i₁ j₁ * B i₂ j₂ := by
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i₂)
  have hn₂ : 0 < n₂ := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j₂)
  unfold kronMat
  simp only [Matrix.of_apply]
  have hval_i : (finProdFinEquiv (i₁, i₂)).1 = i₂.1 + m₂ * i₁.1 := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  have hval_j : (finProdFinEquiv (j₁, j₂)).1 = j₂.1 + n₂ * j₁.1 := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  have hi_div : (finProdFinEquiv (i₁, i₂)).1 / m₂ = i₁.1 := by
    rw [hval_i, Nat.add_mul_div_left _ _ hm₂, Nat.div_eq_of_lt i₂.2, zero_add]
  have hj_div : (finProdFinEquiv (j₁, j₂)).1 / n₂ = j₁.1 := by
    rw [hval_j, Nat.add_mul_div_left _ _ hn₂, Nat.div_eq_of_lt j₂.2, zero_add]
  have hi_mod : (finProdFinEquiv (i₁, i₂)).1 % m₂ = i₂.1 := by
    rw [hval_i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₂.2]
  have hj_mod : (finProdFinEquiv (j₁, j₂)).1 % n₂ = j₂.1 := by
    rw [hval_j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₂.2]
  have h1 : (⟨(finProdFinEquiv (i₁, i₂)).1 / m₂,
      Nat.div_lt_of_lt_mul (by have := (finProdFinEquiv (i₁, i₂)).2; nlinarith)⟩ : Fin m₁) = i₁ :=
    Fin.ext hi_div
  have h2 : (⟨(finProdFinEquiv (j₁, j₂)).1 / n₂,
      Nat.div_lt_of_lt_mul (by have := (finProdFinEquiv (j₁, j₂)).2; nlinarith)⟩ : Fin n₁) = j₁ :=
    Fin.ext hj_div
  have h3 : (⟨(finProdFinEquiv (i₁, i₂)).1 % m₂, Nat.mod_lt _ hm₂⟩ : Fin m₂) = i₂ := Fin.ext hi_mod
  have h4 : (⟨(finProdFinEquiv (j₁, j₂)).1 % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) = j₂ := Fin.ext hj_mod
  rw [h1, h2, h3, h4]

/-- Kronecker product of two diagonal matrices is diagonal. -/
theorem kronMat_diagonal {d₁ d₂ : ℕ} (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ) :
    kronMat (Matrix.diagonal u) (Matrix.diagonal v) =
      Matrix.diagonal (fun p : Fin (d₁ * d₂) =>
        u (finProdFinEquiv.symm p).1 * v (finProdFinEquiv.symm p).2) := by
  ext p q
  rcases finProdFinEquiv.surjective p with ⟨⟨i₁, i₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨j₁, j₂⟩, rfl⟩
  rw [kronMat_finProdFinEquiv, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp only [Equiv.symm_apply_apply]
  by_cases h1 : i₁ = j₁
  · subst h1
    by_cases h2 : i₂ = j₂
    · subst h2; simp
    · have hne : finProdFinEquiv (i₁, i₂) ≠ finProdFinEquiv (i₁, j₂) :=
        fun h => h2 (congrArg Prod.snd (finProdFinEquiv.injective h))
      simp [h2, hne]
  · have hne : finProdFinEquiv (i₁, i₂) ≠ finProdFinEquiv (j₁, j₂) :=
      fun h => h1 (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [h1, hne]

/-- Helper: `kronMat` of two positive-definite matrices is positive definite. -/
theorem kronMat_posDef {d₁ d₂ : ℕ} {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ} (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) :
    (kronMat ρ₁ ρ₂).PosDef := by
  let U₁ := hermEigUnitary hρ₁.isHermitian
  let U₂ := hermEigUnitary hρ₂.isHermitian
  let V := kronMat U₁ U₂
  have hV_l : Vᴴ * V = 1 := by
    dsimp [V]
    rw [kronMat_conjTranspose, kronMat_mul, hermEigUnitary_mul_self, hermEigUnitary_mul_self,
      kronMat_one]
  have hV_r : V * Vᴴ = 1 := by
    dsimp [V]
    rw [kronMat_conjTranspose, kronMat_mul, hermEigUnitary_self_mul, hermEigUnitary_self_mul,
      kronMat_one]
  let D : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
    Matrix.diagonal (fun p : Fin (d₁ * d₂) =>
      ((hρ₁.isHermitian.eigenvalues (finProdFinEquiv.symm p).1 *
        hρ₂.isHermitian.eigenvalues (finProdFinEquiv.symm p).2 : ℝ) : ℂ))
  have hdiag : Vᴴ * kronMat ρ₁ ρ₂ * V = D := by
    dsimp [V, D]
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul, hermEigUnitary_diag, hermEigUnitary_diag,
      kronMat_diagonal]
    congr 1; funext p; push_cast; rfl
  have hD_pos : D.PosDef := by
    dsimp [D]
    rw [Matrix.posDef_diagonal_iff]
    intro p
    exact Complex.zero_lt_real.mpr (mul_pos (hρ₁.eigenvalues_pos _) (hρ₂.eigenvalues_pos _))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨kronMat_isHermitian hρ₁.isHermitian hρ₂.isHermitian, fun x hx => ?_⟩
  let y := Vᴴ *ᵥ x
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    calc x = (V * Vᴴ) *ᵥ x := by rw [hV_r, Matrix.one_mulVec]
      _ = V *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ (kronMat ρ₁ ρ₂) *ᵥ x = star y ⬝ᵥ D *ᵥ y := by
    have hV_mul : Vᴴ *ᵥ (kronMat ρ₁ ρ₂ *ᵥ x) = D *ᵥ y := by
      calc Vᴴ *ᵥ (kronMat ρ₁ ρ₂ *ᵥ x)
          = (Vᴴ * kronMat ρ₁ ρ₂ * (V * Vᴴ)) *ᵥ x := by rw [hV_r, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = ((Vᴴ * kronMat ρ₁ ρ₂ * V) * Vᴴ) *ᵥ x := by simp only [Matrix.mul_assoc]
        _ = (D * Vᴴ) *ᵥ x := by rw [hdiag]
        _ = D *ᵥ y := by rw [Matrix.mulVec_mulVec]
    calc star x ⬝ᵥ (kronMat ρ₁ ρ₂) *ᵥ x
        = star x ⬝ᵥ ((V * Vᴴ) *ᵥ (kronMat ρ₁ ρ₂ *ᵥ x)) := by rw [hV_r, Matrix.one_mulVec]
      _ = star x ⬝ᵥ (V *ᵥ (Vᴴ *ᵥ (kronMat ρ₁ ρ₂ *ᵥ x))) := by rw [← Matrix.mulVec_mulVec]
      _ = (star x ᵥ* V) ⬝ᵥ (D *ᵥ y) := by rw [hV_mul, Matrix.dotProduct_mulVec]
      _ = star y ⬝ᵥ D *ᵥ y := by
          congr 1; ext j
          simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pos).2 hy

/-- Product-eigenbasis evaluation of `petzPrimalNormSq` on `kronMat ρ₁ ρ₂`. -/
theorem petzPrimalNormSq_kron {d₁ d₂ : ℕ} (M : PetzMean)
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    petzPrimalNormSq M (kronMat ρ₁ ρ₂) (kronMat_posDef hρ₁ hρ₂) X =
      ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₂, ∑ j₁ : Fin d₁, ∑ j₂ : Fin d₂,
        (M.m (hρ₁.isHermitian.eigenvalues i₁ * hρ₂.isHermitian.eigenvalues i₂)
             (hρ₁.isHermitian.eigenvalues j₁ * hρ₂.isHermitian.eigenvalues j₂))⁻¹ *
        Complex.normSq (((kronMat (hermEigUnitary hρ₁.isHermitian) (hermEigUnitary hρ₂.isHermitian))ᴴ *
          X * kronMat (hermEigUnitary hρ₁.isHermitian) (hermEigUnitary hρ₂.isHermitian))
          (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) := by
  let U₁ := hermEigUnitary hρ₁.isHermitian
  let U₂ := hermEigUnitary hρ₂.isHermitian
  let V := kronMat U₁ U₂
  have hV_l : Vᴴ * V = 1 := by
    dsimp [V]; rw [kronMat_conjTranspose, kronMat_mul, hermEigUnitary_mul_self,
      hermEigUnitary_mul_self, kronMat_one]
  have hV_r : V * Vᴴ = 1 := by
    dsimp [V]; rw [kronMat_conjTranspose, kronMat_mul, hermEigUnitary_self_mul,
      hermEigUnitary_self_mul, kronMat_one]
  let μ : Fin (d₁ * d₂) → ℝ := fun p =>
    hρ₁.isHermitian.eigenvalues (finProdFinEquiv.symm p).1 *
    hρ₂.isHermitian.eigenvalues (finProdFinEquiv.symm p).2
  have hdiag : Vᴴ * kronMat ρ₁ ρ₂ * V = Matrix.diagonal (fun p => (μ p : ℂ)) := by
    dsimp [V]
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul, hermEigUnitary_diag, hermEigUnitary_diag,
      kronMat_diagonal]
    congr 1; funext p; simp [μ]
  rw [petzPrimalNormSq_of_unitary_diag M (kronMat_posDef hρ₁ hρ₂) hV_l hV_r μ hdiag X]
  unfold weightedMatrixForm
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [μ, V, U₁, U₂, Equiv.symm_apply_apply]

/-- Product-eigenbasis evaluation of `petzDualNormSq` on `kronMat ρ₁ ρ₂`. -/
theorem petzDualNormSq_kron {d₁ d₂ : ℕ} (M : PetzMean)
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (Y : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    petzDualNormSq M (kronMat ρ₁ ρ₂) (kronMat_posDef hρ₁ hρ₂) Y =
      ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₂, ∑ j₁ : Fin d₁, ∑ j₂ : Fin d₂,
        M.m (hρ₁.isHermitian.eigenvalues i₁ * hρ₂.isHermitian.eigenvalues i₂)
            (hρ₁.isHermitian.eigenvalues j₁ * hρ₂.isHermitian.eigenvalues j₂) *
        Complex.normSq (((kronMat (hermEigUnitary hρ₁.isHermitian) (hermEigUnitary hρ₂.isHermitian))ᴴ *
          Y * kronMat (hermEigUnitary hρ₁.isHermitian) (hermEigUnitary hρ₂.isHermitian))
          (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) := by
  let U₁ := hermEigUnitary hρ₁.isHermitian
  let U₂ := hermEigUnitary hρ₂.isHermitian
  let V := kronMat U₁ U₂
  have hV_l : Vᴴ * V = 1 := by
    dsimp [V]; rw [kronMat_conjTranspose, kronMat_mul, hermEigUnitary_mul_self,
      hermEigUnitary_mul_self, kronMat_one]
  have hV_r : V * Vᴴ = 1 := by
    dsimp [V]; rw [kronMat_conjTranspose, kronMat_mul, hermEigUnitary_self_mul,
      hermEigUnitary_self_mul, kronMat_one]
  let μ : Fin (d₁ * d₂) → ℝ := fun p =>
    hρ₁.isHermitian.eigenvalues (finProdFinEquiv.symm p).1 *
    hρ₂.isHermitian.eigenvalues (finProdFinEquiv.symm p).2
  have hdiag : Vᴴ * kronMat ρ₁ ρ₂ * V = Matrix.diagonal (fun p => (μ p : ℂ)) := by
    dsimp [V]
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul, hermEigUnitary_diag, hermEigUnitary_diag,
      kronMat_diagonal]
    congr 1; funext p; simp [μ]
  rw [petzDualNormSq_of_unitary_diag M (kronMat_posDef hρ₁ hρ₂) hV_l hV_r μ hdiag Y]
  unfold weightedMatrixForm
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [μ, V, U₁, U₂, Equiv.symm_apply_apply]

/-- Partial trace over the second factor written with `finProdFinEquiv`. -/
theorem partialTraceB_apply_equiv {d₁ d₂ : ℕ}
    (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (r s : Fin d₁) :
    partialTraceB (dA := d₁) (dB := d₂) M r s =
      ∑ k : Fin d₂, M (finProdFinEquiv (r, k)) (finProdFinEquiv (s, k)) := by
  unfold partialTraceB
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1 <;> ext <;> simp [finProdFinEquiv] <;> ring

/-- Partial trace over the second factor commutes with local unitary conjugation `U₁ ⊗ U₂`. -/
theorem partialTraceB_conj_kron {d₁ d₂ : ℕ}
    (U₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hU₂ : U₂ * U₂ᴴ = 1) (X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    partialTraceB (dA := d₁) (dB := d₂) ((kronMat U₁ U₂)ᴴ * X * kronMat U₁ U₂) =
      U₁ᴴ * partialTraceB (dA := d₁) (dB := d₂) X * U₁ := by
  ext r s
  rw [partialTraceB_apply_equiv]
  have hcol : ∀ p₂ q₂ : Fin d₂, ∑ k : Fin d₂, star (U₂ p₂ k) * U₂ q₂ k = if p₂ = q₂ then 1 else 0 := by
    intro p₂ q₂
    have h := congrFun (congrFun hU₂ q₂) p₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm, eq_comm] using h
  have hentry (k : Fin d₂) :
      ((kronMat U₁ U₂)ᴴ * X * kronMat U₁ U₂) (finProdFinEquiv (r, k)) (finProdFinEquiv (s, k)) =
      ∑ p₁ : Fin d₁, ∑ p₂ : Fin d₂, ∑ q₁ : Fin d₁, ∑ q₂ : Fin d₂,
        star (U₁ p₁ r) * X (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) * U₁ q₁ s *
          (star (U₂ p₂ k) * U₂ q₂ k) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, star_mul]; ring
  simp_rw [hentry]
  trans ∑ p₁ : Fin d₁, ∑ p₂ : Fin d₂, ∑ q₁ : Fin d₁, ∑ q₂ : Fin d₂,
      star (U₁ p₁ r) * X (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) * U₁ q₁ s *
        (if p₂ = q₂ then 1 else 0)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [← Finset.mul_sum, hcol p₂ q₂]
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, partialTraceB_apply_equiv,
      Finset.mul_sum, Finset.sum_mul]
    have hsw : ∀ f : Fin d₁ → Fin d₂ → Fin d₁ → ℂ,
        (∑ p₁, ∑ p₂, ∑ q₁, f p₁ p₂ q₁) = ∑ q₁, ∑ p₁, ∑ p₂, f p₁ p₂ q₁ := by
      intro f
      calc ∑ p₁, ∑ p₂, ∑ q₁, f p₁ p₂ q₁
          = ∑ p₁, ∑ q₁, ∑ p₂, f p₁ p₂ q₁ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ q₁, ∑ p₁, ∑ p₂, f p₁ p₂ q₁ := Finset.sum_comm
    rw [hsw]

/-- Trace of eigenvalues equals trace of a Hermitian matrix. -/
theorem sum_eigenvalues_eq_trace {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsHermitian) :
    (∑ i : Fin d, (hρ.eigenvalues i : ℂ)) = ρ.trace := by
  have h1 : (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))).trace = ρ.trace := by
    rw [← hermEigUnitary_diag hρ]
    calc ((hermEigUnitary hρ)ᴴ * ρ * hermEigUnitary hρ).trace
        = (hermEigUnitary hρ * ((hermEigUnitary hρ)ᴴ * ρ)).trace :=
            Matrix.trace_mul_comm _ (hermEigUnitary hρ)
      _ = ((hermEigUnitary hρ * (hermEigUnitary hρ)ᴴ) * ρ).trace := by rw [Matrix.mul_assoc]
      _ = ρ.trace := by rw [hermEigUnitary_self_mul, Matrix.one_mul]
  simpa [Matrix.trace, Matrix.diag_apply] using h1

/-- Primal `χ²_κ`-Pythagorean identity (eq. (14) in Theorem 3). -/
theorem petzPrimalNormSq_pythagoras {d₁ d₂ : ℕ} (M : PetzMean)
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hρ₂_tr : ρ₂.trace = 1)
    (X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    petzPrimalNormSq M (kronMat ρ₁ ρ₂) (kronMat_posDef hρ₁ hρ₂) X =
      petzPrimalNormSq M ρ₁ hρ₁ (partialTraceB (dA := d₁) (dB := d₂) X) +
      petzPrimalNormSq M (kronMat ρ₁ ρ₂) (kronMat_posDef hρ₁ hρ₂)
        (X - kronMat (partialTraceB (dA := d₁) (dB := d₂) X) ρ₂) := by
  let U₁ := hermEigUnitary hρ₁.isHermitian
  let U₂ := hermEigUnitary hρ₂.isHermitian
  let V := kronMat U₁ U₂
  let X₁ := partialTraceB (dA := d₁) (dB := d₂) X
  let B := X - kronMat X₁ ρ₂
  let A := Vᴴ * X * V
  let A₁ := U₁ᴴ * X₁ * U₁
  let A_B := Vᴴ * B * V
  have htr_μ : ∑ a : Fin d₂, hρ₂.isHermitian.eigenvalues a = 1 := by
    have h := sum_eigenvalues_eq_trace hρ₂.isHermitian
    rw [hρ₂_tr] at h
    exact Complex.ofReal_injective (by simpa using h)
  have hkron_rot : Vᴴ * kronMat X₁ ρ₂ * V =
      kronMat A₁ (Matrix.diagonal (fun a => (hρ₂.isHermitian.eigenvalues a : ℂ))) := by
    dsimp [V, A₁]
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul, hermEigUnitary_diag]
  have hAB_eq : A_B = A - kronMat A₁ (Matrix.diagonal (fun a => (hρ₂.isHermitian.eigenvalues a : ℂ))) := by
    dsimp [A_B, B, A]
    rw [Matrix.mul_sub, Matrix.sub_mul, hkron_rot]
  have htrB_A : ∀ i₁ j₁ : Fin d₁,
      ∑ a : Fin d₂, A (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, a)) = A₁ i₁ j₁ := by
    intro i₁ j₁
    have hpt := partialTraceB_conj_kron U₁ U₂ (hermEigUnitary_self_mul hρ₂.isHermitian) X
    rw [← partialTraceB_apply_equiv]
    exact congrFun (congrFun hpt i₁) j₁
  have htrB_AB : ∀ i₁ j₁ : Fin d₁,
      ∑ a : Fin d₂, A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, a)) = 0 := by
    intro i₁ j₁
    rw [hAB_eq]
    have hdiag_ent (a : Fin d₂) :
        (kronMat A₁ (Matrix.diagonal (fun b => (hρ₂.isHermitian.eigenvalues b : ℂ))))
          (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, a)) =
        A₁ i₁ j₁ * (hρ₂.isHermitian.eigenvalues a : ℂ) := by
      rw [kronMat_finProdFinEquiv, Matrix.diagonal_apply_eq]
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hdiag_ent, ← Finset.mul_sum]
    rw [htrB_A i₁ j₁, sum_eigenvalues_eq_trace hρ₂.isHermitian, hρ₂_tr, mul_one, sub_self]
  rw [petzPrimalNormSq_kron M hρ₁ hρ₂ X, petzPrimalNormSq_kron M hρ₁ hρ₂ B]
  unfold petzPrimalNormSq weightedMatrixForm
  have hA_entry (i₁ j₁ : Fin d₁) (a b : Fin d₂) :
      A (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, b)) =
      A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, b)) +
        if a = b then A₁ i₁ j₁ * (hρ₂.isHermitian.eigenvalues a : ℂ) else 0 := by
    rw [hAB_eq, Matrix.sub_apply]
    have hk : (kronMat A₁ (Matrix.diagonal (fun c => (hρ₂.isHermitian.eigenvalues c : ℂ))))
        (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, b)) =
        if a = b then A₁ i₁ j₁ * (hρ₂.isHermitian.eigenvalues a : ℂ) else 0 := by
      rw [kronMat_finProdFinEquiv, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hk]; ring
  have hswap (f : Fin d₁ → Fin d₂ → Fin d₁ → Fin d₂ → ℝ) :
      ∑ i₁, ∑ a, ∑ j₁, ∑ b, f i₁ a j₁ b = ∑ i₁, ∑ j₁, ∑ a, ∑ b, f i₁ a j₁ b := by
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
  rw [hswap, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  let m₁ := M.m (hρ₁.isHermitian.eigenvalues i₁) (hρ₁.isHermitian.eigenvalues j₁)
  have hdiff (a b : Fin d₂) :
      (M.m (hρ₁.isHermitian.eigenvalues i₁ * hρ₂.isHermitian.eigenvalues a)
           (hρ₁.isHermitian.eigenvalues j₁ * hρ₂.isHermitian.eigenvalues b))⁻¹ *
        Complex.normSq (A (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, b))) -
      (M.m (hρ₁.isHermitian.eigenvalues i₁ * hρ₂.isHermitian.eigenvalues a)
           (hρ₁.isHermitian.eigenvalues j₁ * hρ₂.isHermitian.eigenvalues b))⁻¹ *
        Complex.normSq (A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, b))) =
      if a = b then
        m₁⁻¹ * (hρ₂.isHermitian.eigenvalues a * Complex.normSq (A₁ i₁ j₁)) +
        2 * m₁⁻¹ * (star (A₁ i₁ j₁) * A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, a))).re
      else 0 := by
    rw [hA_entry i₁ j₁ a b]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
      have hhom : M.m (hρ₁.isHermitian.eigenvalues i₁ * hρ₂.isHermitian.eigenvalues a)
          (hρ₁.isHermitian.eigenvalues j₁ * hρ₂.isHermitian.eigenvalues a) =
          hρ₂.isHermitian.eigenvalues a * m₁ := by
        rw [mul_comm (hρ₁.isHermitian.eigenvalues i₁), mul_comm (hρ₁.isHermitian.eigenvalues j₁)]
        exact M.homog (hρ₂.eigenvalues_pos a) (hρ₁.eigenvalues_pos i₁) (hρ₁.eigenvalues_pos j₁)
      rw [hhom, mul_inv]
      have hnsq_add (z w : ℂ) : Complex.normSq (z + w) - Complex.normSq z =
          Complex.normSq w + 2 * (star w * z).re := by
        simp [Complex.normSq_apply, Complex.mul_re]; ring
      have hsub := hnsq_add (A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, a)))
        (A₁ i₁ j₁ * (hρ₂.isHermitian.eigenvalues a : ℂ))
      rw [← mul_sub, hsub, map_mul, Complex.normSq_ofReal]
      have hcross : (star (A₁ i₁ j₁ * (hρ₂.isHermitian.eigenvalues a : ℂ)) *
          A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, a))).re =
          hρ₂.isHermitian.eigenvalues a *
            (star (A₁ i₁ j₁) * A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, a))).re := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
      rw [hcross]
      have hμ := (hρ₂.eigenvalues_pos a).ne'
      field_simp [hμ]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hab),
        ite_eq_right_iff.mpr (fun h => absurd h hab), add_zero, sub_self]
  have hsum_diff :
      (∑ a : Fin d₂, ∑ b : Fin d₂,
        (M.m (hρ₁.isHermitian.eigenvalues i₁ * hρ₂.isHermitian.eigenvalues a)
             (hρ₁.isHermitian.eigenvalues j₁ * hρ₂.isHermitian.eigenvalues b))⁻¹ *
          Complex.normSq (A (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, b)))) -
      (∑ a : Fin d₂, ∑ b : Fin d₂,
        (M.m (hρ₁.isHermitian.eigenvalues i₁ * hρ₂.isHermitian.eigenvalues a)
             (hρ₁.isHermitian.eigenvalues j₁ * hρ₂.isHermitian.eigenvalues b))⁻¹ *
          Complex.normSq (A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, b)))) =
      m₁⁻¹ * Complex.normSq (A₁ i₁ j₁) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hdiff]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htr_μ, one_mul]
    have hzero : ∑ a : Fin d₂,
        (star (A₁ i₁ j₁) * A_B (finProdFinEquiv (i₁, a)) (finProdFinEquiv (j₁, a))).re = 0 := by
      rw [← Complex.re_sum, ← Finset.mul_sum, htrB_AB i₁ j₁, mul_zero, Complex.zero_re]
    rw [hzero, mul_zero, add_zero]
  change (∑ a, ∑ b, _) = m₁⁻¹ * Complex.normSq (A₁ i₁ j₁) + (∑ a, ∑ b, _)
  linarith

/-- Partial trace over the second factor commutes with `N₁ ⊗ N₂`. -/
theorem partialTraceB_channelTensor {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (X : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) :
    partialTraceB (dA := d₂) (dB := e₂) ((channelTensor N₁ N₂).applyMat X) =
      N₁.applyMat (partialTraceB (dA := d₁) (dB := e₁) X) := by
  rw [channelTensor_applyMat_eq]
  unfold tensorChannelApply QuantumChannel.applyMat
  ext r s
  rw [partialTraceB_apply_equiv]
  simp only [Matrix.sum_apply]
  have htp : ∀ p₂ q₂ : Fin e₁,
      ∑ b : Fin N₂.numKraus, ∑ k : Fin e₂,
        N₂.kraus b k p₂ * star (N₂.kraus b k q₂) = if p₂ = q₂ then 1 else 0 := by
    intro p₂ q₂
    have h := congrFun (congrFun N₂.tracePreserving q₂) p₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simpa [mul_comm, eq_comm] using h
  have hterm (a : Fin N₁.numKraus) (b : Fin N₂.numKraus) (k : Fin e₂) :
      (kronMat (N₁.kraus a) (N₂.kraus b) * X * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ)
        (finProdFinEquiv (r, k)) (finProdFinEquiv (s, k)) =
      ∑ p₁ : Fin d₁, ∑ p₂ : Fin e₁, ∑ q₁ : Fin d₁, ∑ q₂ : Fin e₁,
        N₁.kraus a r p₁ * X (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
          star (N₁.kraus a s q₁) * (N₂.kraus b k p₂ * star (N₂.kraus b k q₂)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, star_mul]; ring
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [hterm]
  have hswap1 : ∀ f : Fin N₂.numKraus → Fin e₂ → Fin d₁ → Fin e₁ → Fin d₁ → Fin e₁ → ℂ,
      (∑ b, ∑ k, ∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, f b k p₁ p₂ q₁ q₂) =
      ∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, ∑ b, ∑ k, f b k p₁ p₂ q₁ q₂ := by
    intro f
    have h1 : ∀ b, (∑ k, ∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, f b k p₁ p₂ q₁ q₂) =
        ∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, ∑ k, f b k p₁ p₂ q₁ q₂ := by
      intro b
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
  rw [hswap1]
  have hcollapse : ∀ p₁ p₂ q₁ q₂,
      ∑ b : Fin N₂.numKraus, ∑ k : Fin e₂,
        N₁.kraus a r p₁ * X (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
          star (N₁.kraus a s q₁) * (N₂.kraus b k p₂ * star (N₂.kraus b k q₂)) =
      N₁.kraus a r p₁ * X (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
        star (N₁.kraus a s q₁) * (if p₂ = q₂ then 1 else 0) := by
    intro p₁ p₂ q₁ q₂
    simp_rw [← Finset.mul_sum, htp p₂ q₂]
  simp_rw [hcollapse]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, partialTraceB_apply_equiv,
    Finset.mul_sum, Finset.sum_mul]
  have hsw : ∀ f : Fin d₁ → Fin e₁ → Fin d₁ → ℂ,
      (∑ p₁, ∑ p₂, ∑ q₁, f p₁ p₂ q₁) = ∑ q₁, ∑ p₁, ∑ p₂, f p₁ p₂ q₁ := by
    intro f
    calc ∑ p₁, ∑ p₂, ∑ q₁, f p₁ p₂ q₁
        = ∑ p₁, ∑ q₁, ∑ p₂, f p₁ p₂ q₁ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q₁, ∑ p₁, ∑ p₂, f p₁ p₂ q₁ := Finset.sum_comm
  rw [hsw]

/-- The maximally mixed matrix `I_d / d`. -/
def maxMixedMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

theorem maxMixedMat_posDef {d : ℕ} (hd : 0 < d) : (maxMixedMat d).PosDef := by
  rw [maxMixedMat, Matrix.smul_one_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro _
  have h : (0 : ℂ) < (((d : ℝ)⁻¹ : ℝ) : ℂ) :=
    Complex.zero_lt_real.mpr (inv_pos.mpr (Nat.cast_pos.mpr hd))
  simpa using h

/-- Block `(i, j)` of a bipartite matrix `B` on `Fin (d₁ * d₂)`. -/
def matBlock {d₁ d₂ : ℕ} (B : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
    (i j : Fin d₁) : Matrix (Fin d₂) (Fin d₂) ℂ :=
  Matrix.of fun a b => B (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))

theorem matBlock_trace_eq_partialTraceB {d₁ d₂ : ℕ}
    (B : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (i j : Fin d₁) :
    (matBlock B i j).trace = partialTraceB (dA := d₁) (dB := d₂) B i j := by
  rw [partialTraceB_apply_equiv]
  simp [Matrix.trace, Matrix.diag_apply, matBlock]

/-- `(id ⊗ N₂)(B)` acts blockwise by `N₂` on each `(i, j)` block of `B`. -/
theorem matBlock_idTensor {d₁ e₁ e₂ : ℕ} (N₂ : QuantumChannel e₁ e₂)
    (B : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) (i j : Fin d₁) :
    matBlock ((channelTensor (idQuantumChannel d₁) N₂).applyMat B) i j =
      N₂.applyMat (matBlock B i j) := by
  rw [channelTensor_applyMat_eq]
  unfold tensorChannelApply QuantumChannel.applyMat
  ext r s
  have hsum1 : ∀ f : Fin (idQuantumChannel d₁).numKraus → ℂ,
      (∑ x, f x) = f ⟨0, by simp [idQuantumChannel]⟩ := fun f => by
    exact Fin.sum_univ_one (f := fun x : Fin 1 => f x)
  simp only [matBlock, Matrix.of_apply, Matrix.sum_apply]
  rw [hsum1]
  dsimp only [idQuantumChannel]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ q₁ : Fin d₁, ∀ q₂ : Fin e₁, ∀ p₁ : Fin d₁, ∀ p₂ : Fin e₁,
      kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (N₂.kraus b)
          (finProdFinEquiv (i, r)) (finProdFinEquiv (p₁, p₂)) *
        B (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
        star (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (N₂.kraus b)
          (finProdFinEquiv (j, s)) (finProdFinEquiv (q₁, q₂))) =
      (if i = p₁ then 1 else 0) * (if j = q₁ then 1 else 0) *
        (N₂.kraus b r p₂ * B (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
          star (N₂.kraus b s q₂)) := by
    intro q₁ q₂ p₁ p₂
    rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, star_mul]
    simp only [Matrix.one_apply]
    have hst : star (if j = q₁ then (1 : ℂ) else 0) = if j = q₁ then 1 else 0 := by
      split_ifs <;> simp
    rw [hst]; ring
  simp_rw [h1]
  trans ∑ q₁ : Fin d₁, (if j = q₁ then (1 : ℂ) else 0) *
      ∑ q₂ : Fin e₁, ∑ p₁ : Fin d₁, (if i = p₁ then (1 : ℂ) else 0) *
        ∑ p₂ : Fin e₁, N₂.kraus b r p₂ * B (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
          star (N₂.kraus b s q₂)
  · refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.of_apply]

/-- Factorization `(N₁ ⊗ N₂)(X) = (N₁ ⊗ id)((id ⊗ N₂)(X))`. -/
theorem channelTensor_comp_applyMat {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (X : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) :
    (channelTensor N₁ N₂).applyMat X =
      (channelTensor N₁ (idQuantumChannel e₂)).applyMat
        ((channelTensor (idQuantumChannel d₁) N₂).applyMat X) := by
  rw [channelTensor_applyMat_eq, channelTensor_applyMat_eq, channelTensor_applyMat_eq]
  unfold tensorChannelApply
  have hsum_e2 : ∀ f : Fin (idQuantumChannel e₂).numKraus → Matrix (Fin (d₂ * e₂)) (Fin (d₂ * e₂)) ℂ,
      (∑ x, f x) = f ⟨0, by simp [idQuantumChannel]⟩ := fun f => by
    exact Fin.sum_univ_one (f := fun x : Fin 1 => f x)
  have hsum_d1 : ∀ f : Fin (idQuantumChannel d₁).numKraus → Matrix (Fin (d₁ * e₂)) (Fin (d₁ * e₂)) ℂ,
      (∑ x, f x) = f ⟨0, by simp [idQuantumChannel]⟩ := fun f => by
    exact Fin.sum_univ_one (f := fun x : Fin 1 => f x)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsum_e2, hsum_d1]
  dsimp only [idQuantumChannel]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hL : kronMat (N₁.kraus a) (1 : Matrix (Fin e₂) (Fin e₂) ℂ) *
      kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (N₂.kraus b) =
      kronMat (N₁.kraus a) (N₂.kraus b) := by
    rw [kronMat_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← hL, Matrix.conjTranspose_mul]
  repeat rw [Matrix.mul_assoc]

/-- Half-tracial block decomposition of `petzPrimalNormSq`. -/
theorem petzPrimalNormSq_maxMixed_kron {d₁ d₂ : ℕ} (M : PetzMean) (hd₁ : 0 < d₁)
    {τ₂ : Matrix (Fin d₂) (Fin d₂) ℂ} (hτ₂ : τ₂.PosDef)
    (B : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    petzPrimalNormSq M (kronMat (maxMixedMat d₁) τ₂)
      (kronMat_posDef (maxMixedMat_posDef hd₁) hτ₂) B =
    (d₁ : ℝ) * ∑ i : Fin d₁, ∑ j : Fin d₁, petzPrimalNormSq M τ₂ hτ₂ (matBlock B i j) := by
  let U₂ := hermEigUnitary hτ₂.isHermitian
  let V := kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) U₂
  have hV_l : Vᴴ * V = 1 := by
    dsimp [V]; rw [kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      hermEigUnitary_mul_self, kronMat_one]
  have hV_r : V * Vᴴ = 1 := by
    dsimp [V]; rw [kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      hermEigUnitary_self_mul, kronMat_one]
  let μ : Fin (d₁ * d₂) → ℝ := fun p =>
    (d₁ : ℝ)⁻¹ * hτ₂.isHermitian.eigenvalues (finProdFinEquiv.symm p).2
  have hdiag : Vᴴ * kronMat (maxMixedMat d₁) τ₂ * V = Matrix.diagonal (fun p => (μ p : ℂ)) := by
    dsimp [V]
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, hermEigUnitary_diag, maxMixedMat,
      Matrix.smul_one_eq_diagonal, kronMat_diagonal]
    congr 1; funext p; simp [μ]
  rw [petzPrimalNormSq_of_unitary_diag M (kronMat_posDef (maxMixedMat_posDef hd₁) hτ₂) hV_l hV_r μ hdiag B]
  unfold petzPrimalNormSq weightedMatrixForm
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hswap : ∀ f : Fin d₁ → Fin d₂ → Fin d₁ → Fin d₂ → ℝ,
      (∑ i, ∑ a, ∑ j, ∑ b, f i a j b) = ∑ i, ∑ j, ∑ a, ∑ b, f i a j b :=
    fun f => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hhom : (M.m (μ (finProdFinEquiv (i, a))) (μ (finProdFinEquiv (j, b))))⁻¹ =
      (d₁ : ℝ) * (M.m (hτ₂.isHermitian.eigenvalues a) (hτ₂.isHermitian.eigenvalues b))⁻¹ := by
    simp only [μ, Equiv.symm_apply_apply]
    rw [M.homog (inv_pos.mpr (Nat.cast_pos.mpr hd₁)) (hτ₂.eigenvalues_pos a) (hτ₂.eigenvalues_pos b),
      mul_inv, inv_inv]
  have hentry : (Vᴴ * B * V) (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      (U₂ᴴ * matBlock B i j * U₂) a b := by
    dsimp [V]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ q₁ : Fin d₁, ∀ q₂ : Fin d₂, ∀ p₁ : Fin d₁, ∀ p₂ : Fin d₂,
        star (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) U₂
            (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (i, a))) *
          B (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
          kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) U₂
            (finProdFinEquiv (q₁, q₂)) (finProdFinEquiv (j, b)) =
        (if p₁ = i then 1 else 0) * (if q₁ = j then 1 else 0) *
          (star (U₂ p₂ a) * B (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) * U₂ q₂ b) := by
      intro q₁ q₂ p₁ p₂
      rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, star_mul]
      simp only [Matrix.one_apply]
      have hst : star (if p₁ = i then (1 : ℂ) else 0) = if p₁ = i then 1 else 0 := by
        split_ifs <;> simp
      rw [hst]; ring
    simp_rw [h1]
    trans ∑ q₁ : Fin d₁, (if q₁ = j then (1 : ℂ) else 0) *
        ∑ q₂ : Fin d₂, ∑ p₁ : Fin d₁, (if p₁ = i then (1 : ℂ) else 0) *
          ∑ p₂ : Fin d₂, star (U₂ p₂ a) * B (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) * U₂ q₂ b
    · refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        matBlock, Matrix.of_apply, Finset.sum_mul]
  rw [hhom, hentry, mul_assoc]

/-- Complex block splitting for `petzPrimalNormSq` (from Lemma 1). -/
theorem petzPrimalNormSq_hermitian_split {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef)
    {H K : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    petzPrimalNormSq M τ hτ (H + Complex.I • K) =
      petzPrimalNormSq M τ hτ H + petzPrimalNormSq M τ hτ K := by
  unfold petzPrimalNormSq
  let U := hermEigUnitary hτ.isHermitian
  have h1 : Uᴴ * (H + Complex.I • K) * U = (Uᴴ * H * U) + Complex.I • (Uᴴ * K * U) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hH' : (Uᴴ * H * U).IsHermitian := by
    change (Uᴴ * H * U)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, ← Matrix.mul_assoc]
  have hK' : (Uᴴ * K * U).IsHermitian := by
    change (Uᴴ * K * U)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hK.eq, ← Matrix.mul_assoc]
  rw [h1]
  exact (petzForms_hermitian_split M.m M.symm hτ.isHermitian.eigenvalues
    (Uᴴ * H * U) (Uᴴ * K * U) hH' hK').1

/-- Theorem 3 (Case 1 — Half-tracial input, upper bound). -/
theorem halfTracial_tensorization_upper (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 0 < d₁)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hσ₂ : σ₂.PosDef) (hσ₂_tr : σ₂.trace = 1)
    (hN₁ : (N₁.applyMat (maxMixedMat d₁)).PosDef)
    (hN₂ : (N₂.applyMat σ₂).PosDef)
    {C₁ C₂ : ℝ}
    (hC₁ : ∀ X₁ : Matrix (Fin d₁) (Fin d₁) ℂ, X₁.IsHermitian → X₁.trace = 0 →
      petzPrimalNormSq M.toPetzMean (N₁.applyMat (maxMixedMat d₁)) hN₁ (N₁.applyMat X₁) ≤
        C₁ * petzPrimalNormSq M.toPetzMean (maxMixedMat d₁) (maxMixedMat_posDef hd₁) X₁)
    (hC₂ : ∀ X₂ : Matrix (Fin d₂) (Fin d₂) ℂ, X₂.IsHermitian → X₂.trace = 0 →
      petzPrimalNormSq M.toPetzMean (N₂.applyMat σ₂) hN₂ (N₂.applyMat X₂) ≤
        C₂ * petzPrimalNormSq M.toPetzMean σ₂ hσ₂ X₂)
    (X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (hX : X.IsHermitian) (hX_tr : X.trace = 0) :
    petzPrimalNormSq M.toPetzMean
      ((channelTensor N₁ N₂).applyMat (kronMat (maxMixedMat d₁) σ₂))
      (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂)
      ((channelTensor N₁ N₂).applyMat X) ≤
    max C₁ C₂ *
      petzPrimalNormSq M.toPetzMean (kronMat (maxMixedMat d₁) σ₂)
        (kronMat_posDef (maxMixedMat_posDef hd₁) hσ₂) X := by
  have hσ₁ := maxMixedMat_posDef hd₁
  have hN₂_tr : (N₂.applyMat σ₂).trace = 1 := by rw [applyMat_trace, hσ₂_tr]
  have hout_eq : (channelTensor N₁ N₂).applyMat (kronMat (maxMixedMat d₁) σ₂) =
      kronMat (N₁.applyMat (maxMixedMat d₁)) (N₂.applyMat σ₂) :=
    channelTensor_applyMat_kron N₁ N₂ _ _
  have heq_lhs :
      petzPrimalNormSq M.toPetzMean
        ((channelTensor N₁ N₂).applyMat (kronMat (maxMixedMat d₁) σ₂))
        (by rw [hout_eq]; exact kronMat_posDef hN₁ hN₂)
        ((channelTensor N₁ N₂).applyMat X) =
      petzPrimalNormSq M.toPetzMean
        (kronMat (N₁.applyMat (maxMixedMat d₁)) (N₂.applyMat σ₂))
        (kronMat_posDef hN₁ hN₂) ((channelTensor N₁ N₂).applyMat X) := by
    congr 1
  rw [heq_lhs, petzPrimalNormSq_pythagoras M.toPetzMean hN₁ hN₂ hN₂_tr ((channelTensor N₁ N₂).applyMat X)]
  let X₁ := partialTraceB (dA := d₁) (dB := d₂) X
  let B := X - kronMat X₁ σ₂
  have hX₁_H : X₁.IsHermitian := partialTraceB_isHermitian hX
  have hX₁_tr : X₁.trace = 0 := by rw [partialTraceB_trace, hX_tr]
  have hB_H : B.IsHermitian := by
    change (X - kronMat X₁ σ₂)ᴴ = X - kronMat X₁ σ₂
    rw [Matrix.conjTranspose_sub, hX.eq, (kronMat_isHermitian hX₁_H hσ₂.isHermitian).eq]
  have hpt_out : partialTraceB (dA := d₁') (dB := d₂') ((channelTensor N₁ N₂).applyMat X) =
      N₁.applyMat X₁ := partialTraceB_channelTensor N₁ N₂ X
  have hB_out : (channelTensor N₁ N₂).applyMat X -
      kronMat (partialTraceB (dA := d₁') (dB := d₂') ((channelTensor N₁ N₂).applyMat X)) (N₂.applyMat σ₂) =
      (channelTensor N₁ N₂).applyMat B := by
    rw [hpt_out, ← channelTensor_applyMat_kron N₁ N₂ X₁ σ₂]
    dsimp [B]
    simp [QuantumChannel.applyMat, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  rw [hB_out, hpt_out]
  have hterm1 : petzPrimalNormSq M.toPetzMean (N₁.applyMat (maxMixedMat d₁)) hN₁ (N₁.applyMat X₁) ≤
      C₁ * petzPrimalNormSq M.toPetzMean (maxMixedMat d₁) hσ₁ X₁ := hC₁ X₁ hX₁_H hX₁_tr
  have hterm2_dpi :
      petzPrimalNormSq M.toPetzMean (kronMat (N₁.applyMat (maxMixedMat d₁)) (N₂.applyMat σ₂))
        (kronMat_posDef hN₁ hN₂) ((channelTensor N₁ N₂).applyMat B) ≤
      petzPrimalNormSq M.toPetzMean (kronMat (maxMixedMat d₁) (N₂.applyMat σ₂))
        (kronMat_posDef hσ₁ hN₂) ((channelTensor (idQuantumChannel d₁) N₂).applyMat B) := by
    rw [channelTensor_comp_applyMat N₁ N₂ B]
    have hst : (channelTensor N₁ (idQuantumChannel d₂')).applyMat (kronMat (maxMixedMat d₁) (N₂.applyMat σ₂)) =
        kronMat (N₁.applyMat (maxMixedMat d₁)) (N₂.applyMat σ₂) := by
      rw [channelTensor_applyMat_kron, idQuantumChannel_applyMat]
    have hpos_st : ((channelTensor N₁ (idQuantumChannel d₂')).applyMat
        (kronMat (maxMixedMat d₁) (N₂.applyMat σ₂))).PosDef := by
      rw [hst]; exact kronMat_posDef hN₁ hN₂
    have hdpi := M.dpi (channelTensor N₁ (idQuantumChannel d₂'))
      (kronMat (maxMixedMat d₁) (N₂.applyMat σ₂)) (kronMat_posDef hσ₁ hN₂) hpos_st
      ((channelTensor (idQuantumChannel d₁) N₂).applyMat B)
      (applyMat_isHermitian _ hB_H)
    have hcongr : petzPrimalNormSq M.toPetzMean
        ((channelTensor N₁ (idQuantumChannel d₂')).applyMat (kronMat (maxMixedMat d₁) (N₂.applyMat σ₂)))
        hpos_st ((channelTensor N₁ (idQuantumChannel d₂')).applyMat
          ((channelTensor (idQuantumChannel d₁) N₂).applyMat B)) =
        petzPrimalNormSq M.toPetzMean (kronMat (N₁.applyMat (maxMixedMat d₁)) (N₂.applyMat σ₂))
          (kronMat_posDef hN₁ hN₂) ((channelTensor N₁ (idQuantumChannel d₂')).applyMat
            ((channelTensor (idQuantumChannel d₁) N₂).applyMat B)) := by
      congr 1
    rwa [hcongr] at hdpi
  have hB_pt : partialTraceB (dA := d₁) (dB := d₂) B = 0 := by
    dsimp [B, X₁]
    ext i j
    rw [partialTraceB_apply_equiv]
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.zero_apply]
    have hsum : ∑ k : Fin d₂, kronMat (partialTraceB (dA := d₁) (dB := d₂) X) σ₂
        (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k)) =
        partialTraceB (dA := d₁) (dB := d₂) X i j * σ₂.trace := by
      simp_rw [kronMat_finProdFinEquiv, ← Finset.mul_sum]
      rfl
    rw [hsum, hσ₂_tr, mul_one, ← partialTraceB_apply_equiv, sub_self]
  have hterm2_block :
      petzPrimalNormSq M.toPetzMean (kronMat (maxMixedMat d₁) (N₂.applyMat σ₂))
        (kronMat_posDef hσ₁ hN₂) ((channelTensor (idQuantumChannel d₁) N₂).applyMat B) ≤
      C₂ * petzPrimalNormSq M.toPetzMean (kronMat (maxMixedMat d₁) σ₂)
        (kronMat_posDef hσ₁ hσ₂) B := by
    rw [petzPrimalNormSq_maxMixed_kron M.toPetzMean hd₁ hN₂,
      petzPrimalNormSq_maxMixed_kron M.toPetzMean hd₁ hσ₂,
      ← mul_assoc, mul_comm C₂ (d₁ : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d₁)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [matBlock_idTensor]
    let Mij := matBlock B i j
    let Hij : Matrix (Fin d₂) (Fin d₂) ℂ := ((1 / 2 : ℝ) : ℂ) • (Mij + Mijᴴ)
    let Kij : Matrix (Fin d₂) (Fin d₂) ℂ := (-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (Mij - Mijᴴ)
    have hsplit : Mij = Hij + Complex.I • Kij := by
      dsimp [Hij, Kij]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hI2 : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
      linear_combination -(Mij a b - Mijᴴ a b) * (1 / 2 : ℂ) * hI2
    have hHij_H : Hij.IsHermitian := by
      change (((1 / 2 : ℝ) : ℂ) • (Mij + Mijᴴ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_ofReal, add_comm]
    have hKij_H : Kij.IsHermitian := by
      change ((-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (Mij - Mijᴴ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg]
      dsimp [Kij]
      ext a b; simp [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
    have hMij_tr : Mij.trace = 0 := by
      dsimp [Mij]; rw [matBlock_trace_eq_partialTraceB, hB_pt]; rfl
    have hHij_tr : Hij.trace = 0 := by
      dsimp [Hij]; rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hMij_tr]
      simp
    have hKij_tr : Kij.trace = 0 := by
      dsimp [Kij]; rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, hMij_tr]
      simp
    have hN2_lin : N₂.applyMat Mij = N₂.applyMat Hij + Complex.I • N₂.applyMat Kij := by
      rw [hsplit]
      simp [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
    change petzPrimalNormSq M.toPetzMean (N₂.applyMat σ₂) hN₂ (N₂.applyMat Mij) ≤
        C₂ * petzPrimalNormSq M.toPetzMean σ₂ hσ₂ Mij
    rw [hN2_lin, petzPrimalNormSq_hermitian_split M.toPetzMean hN₂
      (applyMat_isHermitian N₂ hHij_H) (applyMat_isHermitian N₂ hKij_H)]
    rw [hsplit, petzPrimalNormSq_hermitian_split M.toPetzMean hσ₂ hHij_H hKij_H, mul_add]
    exact add_le_add (hC₂ Hij hHij_H hHij_tr) (hC₂ Kij hKij_H hKij_tr)
  rw [petzPrimalNormSq_pythagoras M.toPetzMean hσ₁ hσ₂ hσ₂_tr X, mul_add]
  have h1_le : C₁ * petzPrimalNormSq M.toPetzMean (maxMixedMat d₁) hσ₁ X₁ ≤
      max C₁ C₂ * petzPrimalNormSq M.toPetzMean (maxMixedMat d₁) hσ₁ X₁ :=
    mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (petzPrimalNormSq_nonneg M.toPetzMean hσ₁ X₁)
  have h2_le : C₂ * petzPrimalNormSq M.toPetzMean (kronMat (maxMixedMat d₁) σ₂)
      (kronMat_posDef hσ₁ hσ₂) B ≤
      max C₁ C₂ * petzPrimalNormSq M.toPetzMean (kronMat (maxMixedMat d₁) σ₂)
        (kronMat_posDef hσ₁ hσ₂) B :=
    mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (petzPrimalNormSq_nonneg M.toPetzMean (kronMat_posDef hσ₁ hσ₂) B)
  linarith

/-- Norm invariance `‖X₁ ⊗ ρ₂‖²_{κ, ρ₁ ⊗ ρ₂} = ‖X₁‖²_{κ, ρ₁}` for `Tr(ρ₂) = 1`. -/
theorem petzPrimalNormSq_kron_state_right {d₁ d₂ : ℕ} (M : PetzMean)
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hρ₂_tr : ρ₂.trace = 1)
    (X₁ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    petzPrimalNormSq M (kronMat ρ₁ ρ₂) (kronMat_posDef hρ₁ hρ₂) (kronMat X₁ ρ₂) =
      petzPrimalNormSq M ρ₁ hρ₁ X₁ := by
  have hpyth := petzPrimalNormSq_pythagoras M hρ₁ hρ₂ hρ₂_tr (kronMat X₁ ρ₂)
  have hpt : partialTraceB (dA := d₁) (dB := d₂) (kronMat X₁ ρ₂) = X₁ := by
    rw [partialTraceB_kronMat, hρ₂_tr, one_smul]
  rw [hpt, sub_self] at hpyth
  have hzero : petzPrimalNormSq M (kronMat ρ₁ ρ₂) (kronMat_posDef hρ₁ hρ₂) 0 = 0 := by
    simp [petzPrimalNormSq, weightedMatrixForm]
  rw [hzero, add_zero] at hpyth
  exact hpyth

/-- Norm invariance `‖ρ₁ ⊗ X₂‖²_{κ, ρ₁ ⊗ ρ₂} = ‖X₂‖²_{κ, ρ₂}` for `Tr(ρ₁) = 1`. -/
theorem petzPrimalNormSq_kron_state_left {d₁ d₂ : ℕ} (M : PetzMean)
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hρ₁_tr : ρ₁.trace = 1)
    (X₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    petzPrimalNormSq M (kronMat ρ₁ ρ₂) (kronMat_posDef hρ₁ hρ₂) (kronMat ρ₁ X₂) =
      petzPrimalNormSq M ρ₂ hρ₂ X₂ := by
  rw [petzPrimalNormSq_kron M hρ₁ hρ₂]
  unfold petzPrimalNormSq weightedMatrixForm
  have hrot : (kronMat (hermEigUnitary hρ₁.isHermitian) (hermEigUnitary hρ₂.isHermitian))ᴴ *
      kronMat ρ₁ X₂ * kronMat (hermEigUnitary hρ₁.isHermitian) (hermEigUnitary hρ₂.isHermitian) =
      kronMat (Matrix.diagonal (fun i => (hρ₁.isHermitian.eigenvalues i : ℂ)))
        ((hermEigUnitary hρ₂.isHermitian)ᴴ * X₂ * hermEigUnitary hρ₂.isHermitian) := by
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul, hermEigUnitary_diag]
  rw [hrot]
  have htr1 : ∑ i : Fin d₁, hρ₁.isHermitian.eigenvalues i = 1 := by
    have h := sum_eigenvalues_eq_trace hρ₁.isHermitian
    rw [hρ₁_tr] at h
    exact Complex.ofReal_injective (by simpa using h)
  have hent (i₁ j₁ : Fin d₁) (i₂ j₂ : Fin d₂) :
      (M.m (hρ₁.isHermitian.eigenvalues i₁ * hρ₂.isHermitian.eigenvalues i₂)
           (hρ₁.isHermitian.eigenvalues j₁ * hρ₂.isHermitian.eigenvalues j₂))⁻¹ *
      Complex.normSq (kronMat (Matrix.diagonal (fun i => (hρ₁.isHermitian.eigenvalues i : ℂ)))
        ((hermEigUnitary hρ₂.isHermitian)ᴴ * X₂ * hermEigUnitary hρ₂.isHermitian)
        (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) =
      if i₁ = j₁ then
        hρ₁.isHermitian.eigenvalues i₁ *
          ((M.m (hρ₂.isHermitian.eigenvalues i₂) (hρ₂.isHermitian.eigenvalues j₂))⁻¹ *
            Complex.normSq (((hermEigUnitary hρ₂.isHermitian)ᴴ * X₂ * hermEigUnitary hρ₂.isHermitian) i₂ j₂))
      else 0 := by
    rw [kronMat_finProdFinEquiv, Matrix.diagonal_apply]
    by_cases h : i₁ = j₁
    · subst h
      simp only [↓reduceIte, map_mul, Complex.normSq_ofReal]
      rw [M.homog (hρ₁.eigenvalues_pos i₁) (hρ₂.eigenvalues_pos i₂) (hρ₂.eigenvalues_pos j₂),
        mul_inv]
      have hpos := (hρ₁.eigenvalues_pos i₁).ne'
      field_simp [hpos]
    · simp [h]
  simp_rw [hent]
  have hswap : ∀ f : Fin d₁ → Fin d₂ → Fin d₁ → Fin d₂ → ℝ,
      (∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, f i₁ i₂ j₁ j₂) = ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, f i₁ i₂ j₁ j₂ :=
    fun f => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hinner (i₁ j₁ : Fin d₁) :
      ∑ i₂ : Fin d₂, ∑ j₂ : Fin d₂, (if i₁ = j₁ then
        hρ₁.isHermitian.eigenvalues i₁ *
          ((M.m (hρ₂.isHermitian.eigenvalues i₂) (hρ₂.isHermitian.eigenvalues j₂))⁻¹ *
            Complex.normSq (((hermEigUnitary hρ₂.isHermitian)ᴴ * X₂ * hermEigUnitary hρ₂.isHermitian) i₂ j₂))
        else 0) =
      if i₁ = j₁ then hρ₁.isHermitian.eigenvalues i₁ *
        ∑ i₂ : Fin d₂, ∑ j₂ : Fin d₂, (M.m (hρ₂.isHermitian.eigenvalues i₂) (hρ₂.isHermitian.eigenvalues j₂))⁻¹ *
          Complex.normSq (((hermEigUnitary hρ₂.isHermitian)ᴴ * X₂ * hermEigUnitary hρ₂.isHermitian) i₂ j₂)
      else 0 := by
    by_cases h : i₁ = j₁
    · subst h; simp only [↓reduceIte, Finset.mul_sum]
    · simp [h]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, htr1, one_mul]

/-- This holds also in dimension one, where the tangent space is zero. -/
theorem etaChiSq_nonneg (M : PetzMean) {a b : ℕ} (Φ : QuantumChannel a b)
    (σ : Matrix (Fin a) (Fin a) ℂ) (hσ : σ.PosDef) (hΦσ : (Φ.applyMat σ).PosDef) :
    0 ≤ etaChiSq M Φ σ hσ hΦσ := by
  apply Real.sSup_nonneg
  rintro _ ⟨X, _, _, _, rfl⟩
  exact div_nonneg (petzPrimalNormSq_nonneg M hΦσ _) (petzPrimalNormSq_nonneg M hσ _)

/-- Universal lower bound `max(η₁, η₂) ≤ η(N₁ ⊗ N₂, σ₁ ⊗ σ₂)` for all product channels. -/
theorem tensor_etaChiSq_lower (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hN₁ : (N₁.applyMat σ₁).PosDef) (hN₂ : (N₂.applyMat σ₂).PosDef) :
    max (etaChiSq M.toPetzMean N₁ σ₁ hσ₁ hN₁) (etaChiSq M.toPetzMean N₂ σ₂ hσ₂ hN₂) ≤
    etaChiSq M.toPetzMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
      (kronMat_posDef hσ₁ hσ₂)
      (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) := by
  have hN12 : ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)).PosDef := by
    rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂
  have hbdd12 : BddAbove { r : ℝ | ∃ X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq M.toPetzMean ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)) hN12
            ((channelTensor N₁ N₂).applyMat X) /
          petzPrimalNormSq M.toPetzMean (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂) X } := by
    refine ⟨1, ?_⟩
    rintro r ⟨X, hX, _, hne, rfl⟩
    exact (div_le_one (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean (kronMat_posDef hσ₁ hσ₂) hne)).mpr
      (M.dpi (channelTensor N₁ N₂) (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂) hN12 X hX)
  have hnn := etaChiSq_nonneg M.toPetzMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
    (kronMat_posDef hσ₁ hσ₂) hN12
  refine max_le ?_ ?_
  · refine Real.sSup_le ?_ hnn
    rintro r ⟨X₁, hX₁, htr₁, hne₁, rfl⟩
    have hX_H : (kronMat X₁ σ₂).IsHermitian := kronMat_isHermitian hX₁ hσ₂.isHermitian
    have hX_tr : (kronMat X₁ σ₂).trace = 0 := by rw [kronMat_trace, htr₁, zero_mul]
    have hX_ne : kronMat X₁ σ₂ ≠ 0 := by
      intro h0
      have hpt : partialTraceB (dA := d₁) (dB := d₂) (kronMat X₁ σ₂) = 0 := by
        rw [h0]; ext i j; simp [partialTraceB]
      rw [partialTraceB_kronMat, hσ₂_tr, one_smul] at hpt
      exact hne₁ hpt
    have hle := le_csSup hbdd12 ⟨kronMat X₁ σ₂, hX_H, hX_tr, hX_ne, rfl⟩
    have hnum_eq :
        petzPrimalNormSq M.toPetzMean ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)) hN12
          ((channelTensor N₁ N₂).applyMat (kronMat X₁ σ₂)) =
        petzPrimalNormSq M.toPetzMean (N₁.applyMat σ₁) hN₁ (N₁.applyMat X₁) := by
      have h1 : petzPrimalNormSq M.toPetzMean ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)) hN12
          ((channelTensor N₁ N₂).applyMat (kronMat X₁ σ₂)) =
          petzPrimalNormSq M.toPetzMean (kronMat (N₁.applyMat σ₁) (N₂.applyMat σ₂))
            (kronMat_posDef hN₁ hN₂) (kronMat (N₁.applyMat X₁) (N₂.applyMat σ₂)) := by
        congr 1
        · exact channelTensor_applyMat_kron N₁ N₂ _ _
        · exact channelTensor_applyMat_kron N₁ N₂ _ _
      rw [h1, petzPrimalNormSq_kron_state_right M.toPetzMean hN₁ hN₂ (by rw [applyMat_trace, hσ₂_tr])]
    rw [hnum_eq, petzPrimalNormSq_kron_state_right M.toPetzMean hσ₁ hσ₂ hσ₂_tr] at hle
    exact hle
  · refine Real.sSup_le ?_ hnn
    rintro r ⟨X₂, hX₂, htr₂, hne₂, rfl⟩
    have hX_H : (kronMat σ₁ X₂).IsHermitian := kronMat_isHermitian hσ₁.isHermitian hX₂
    have hX_tr : (kronMat σ₁ X₂).trace = 0 := by rw [kronMat_trace, htr₂, mul_zero]
    have hX_ne : kronMat σ₁ X₂ ≠ 0 := by
      intro h0
      have hpt : partialTraceA (dA := d₁) (dB := d₂) (kronMat σ₁ X₂) = 0 := by
        rw [h0]; ext i j; simp [partialTraceA]
      rw [partialTraceA_kronMat, hσ₁_tr, one_smul] at hpt
      exact hne₂ hpt
    have hle := le_csSup hbdd12 ⟨kronMat σ₁ X₂, hX_H, hX_tr, hX_ne, rfl⟩
    have hnum_eq :
        petzPrimalNormSq M.toPetzMean ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)) hN12
          ((channelTensor N₁ N₂).applyMat (kronMat σ₁ X₂)) =
        petzPrimalNormSq M.toPetzMean (N₂.applyMat σ₂) hN₂ (N₂.applyMat X₂) := by
      have h1 : petzPrimalNormSq M.toPetzMean ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)) hN12
          ((channelTensor N₁ N₂).applyMat (kronMat σ₁ X₂)) =
          petzPrimalNormSq M.toPetzMean (kronMat (N₁.applyMat σ₁) (N₂.applyMat σ₂))
            (kronMat_posDef hN₁ hN₂) (kronMat (N₁.applyMat σ₁) (N₂.applyMat X₂)) := by
        congr 1
        · exact channelTensor_applyMat_kron N₁ N₂ _ _
        · exact channelTensor_applyMat_kron N₁ N₂ _ _
      rw [h1, petzPrimalNormSq_kron_state_left M.toPetzMean hN₁ hN₂ (by rw [applyMat_trace, hσ₁_tr])]
    rw [hnum_eq, petzPrimalNormSq_kron_state_left M.toPetzMean hσ₁ hσ₂ hσ₁_tr] at hle
    exact hle

/-- Theorem 3 (Case 1 — Half-tracial input, exact equality):
`η_{χ²_κ}(N₁ ⊗ N₂, (I_{d₁}/d₁) ⊗ σ₂) = max(η_{χ²_κ}(N₁, I_{d₁}/d₁), η_{χ²_κ}(N₂, σ₂))`. -/
theorem halfTracial_tensorization (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hσ₂ : σ₂.PosDef) (hσ₂_tr : σ₂.trace = 1)
    (hN₁ : (N₁.applyMat (maxMixedMat d₁)).PosDef)
    (hN₂ : (N₂.applyMat σ₂).PosDef) :
    etaChiSq M.toPetzMean (channelTensor N₁ N₂) (kronMat (maxMixedMat d₁) σ₂)
      (kronMat_posDef (maxMixedMat_posDef (by omega)) hσ₂)
      (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) =
    max (etaChiSq M.toPetzMean N₁ (maxMixedMat d₁) (maxMixedMat_posDef (by omega)) hN₁)
        (etaChiSq M.toPetzMean N₂ σ₂ hσ₂ hN₂) := by
  have hd₁_pos : 0 < d₁ := by omega
  have hσ₁ := maxMixedMat_posDef hd₁_pos
  have hσ₁_tr : (maxMixedMat d₁).trace = 1 := by
    simp only [maxMixedMat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hd_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
    have h1 : (((d₁ : ℝ)⁻¹ : ℂ) * (d₁ : ℂ)) = (((d₁ : ℝ)⁻¹ * (d₁ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, inv_mul_cancel₀ hd_ne, Complex.ofReal_one]
  have hbdd_any : ∀ {a b : ℕ} (Φ : QuantumChannel a b) (σ : Matrix (Fin a) (Fin a) ℂ)
      (hσ : σ.PosDef) (hΦσ : (Φ.applyMat σ).PosDef),
      BddAbove { r : ℝ | ∃ X : Matrix (Fin a) (Fin a) ℂ, X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
        r = petzPrimalNormSq M.toPetzMean (Φ.applyMat σ) hΦσ (Φ.applyMat X) /
            petzPrimalNormSq M.toPetzMean σ hσ X } := by
    intro a b Φ σ hσ hΦσ
    refine ⟨1, ?_⟩
    rintro r ⟨X, hX, _, hne, rfl⟩
    exact (div_le_one (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ hne)).mpr
      (M.dpi Φ σ hσ hΦσ X hX)
  have hC₁ : ∀ X₁ : Matrix (Fin d₁) (Fin d₁) ℂ, X₁.IsHermitian → X₁.trace = 0 →
      petzPrimalNormSq M.toPetzMean (N₁.applyMat (maxMixedMat d₁)) hN₁ (N₁.applyMat X₁) ≤
        etaChiSq M.toPetzMean N₁ (maxMixedMat d₁) hσ₁ hN₁ *
          petzPrimalNormSq M.toPetzMean (maxMixedMat d₁) hσ₁ X₁ := by
    intro X₁ hX₁ htr
    by_cases hne : X₁ = 0
    · subst hne; simp [QuantumChannel.applyMat, petzPrimalNormSq, weightedMatrixForm]
    · exact (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ₁ hne)).mp
        (le_csSup (hbdd_any N₁ (maxMixedMat d₁) hσ₁ hN₁) ⟨X₁, hX₁, htr, hne, rfl⟩)
  have hC₂ : ∀ X₂ : Matrix (Fin d₂) (Fin d₂) ℂ, X₂.IsHermitian → X₂.trace = 0 →
      petzPrimalNormSq M.toPetzMean (N₂.applyMat σ₂) hN₂ (N₂.applyMat X₂) ≤
        etaChiSq M.toPetzMean N₂ σ₂ hσ₂ hN₂ * petzPrimalNormSq M.toPetzMean σ₂ hσ₂ X₂ := by
    intro X₂ hX₂ htr
    by_cases hne : X₂ = 0
    · subst hne; simp [QuantumChannel.applyMat, petzPrimalNormSq, weightedMatrixForm]
    · exact (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ₂ hne)).mp
        (le_csSup (hbdd_any N₂ σ₂ hσ₂ hN₂) ⟨X₂, hX₂, htr, hne, rfl⟩)
  have hN12 : ((channelTensor N₁ N₂).applyMat (kronMat (maxMixedMat d₁) σ₂)).PosDef := by
    rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂
  refine le_antisymm ?_ (tensor_etaChiSq_lower M hd₁ hd₂ N₁ N₂ (maxMixedMat d₁) σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr hN₁ hN₂)
  refine Real.sSup_le ?_ (le_max_of_le_left (etaChiSq_nonneg M.toPetzMean N₁ _ hσ₁ hN₁))
  rintro r ⟨X, hX, htr, hne, rfl⟩
  exact (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean (kronMat_posDef hσ₁ hσ₂) hne)).mpr
    (halfTracial_tensorization_upper M hd₁_pos N₁ N₂ σ₂ hσ₂ hσ₂_tr hN₁ hN₂ hC₁ hC₂ X hX htr)

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
