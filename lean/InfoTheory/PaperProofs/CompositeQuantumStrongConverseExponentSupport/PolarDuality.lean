import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.BasicSn
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.ArakiLiebThirring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Basic `matRpow` Identities for `1` and Effects `0 ≤ M ≤ 1` -/

lemma matRpow_one_matrix {D : ℕ} (t : ℝ) :
    matRpow (1 : Matrix (Fin D) (Fin D) ℂ) t = 1 := by
  classical
  have h1 : (1 : Matrix (Fin D) (Fin D) ℂ).IsHermitian := Matrix.isHermitian_one
  simp only [matRpow, h1, ↓reduceDIte]
  have heig : ∀ i : Fin D, h1.eigenvalues i = 1 := by
    intro i
    have hmul := h1.mulVec_eigenvectorBasis i
    have hmul' : (1 : Matrix (Fin D) (Fin D) ℂ) *ᵥ (h1.eigenvectorBasis i).ofLp =
        ((h1.eigenvalues i : ℝ) : ℂ) • (h1.eigenvectorBasis i).ofLp := hmul
    rw [Matrix.one_mulVec] at hmul'
    have hne : (h1.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      exact h1.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext (congrFun h0))
    have h1eq : ((h1.eigenvalues i : ℝ) : ℂ) • (h1.eigenvectorBasis i).ofLp =
        (1 : ℂ) • (h1.eigenvectorBasis i).ofLp := by
      rw [one_smul]; exact hmul'.symm
    have hc : ((h1.eigenvalues i : ℝ) : ℂ) = 1 := smul_left_injective ℂ hne h1eq
    exact Complex.ofReal_injective hc
  have hdiag : Matrix.diagonal (fun i : Fin D =>
      ((if h1.eigenvalues i ≤ 0 then 0 else (h1.eigenvalues i) ^ t : ℝ) : ℂ)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig i]
    · simp [hij]
  set U : Matrix (Fin D) (Fin D) ℂ := ↑h1.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self h1.eigenvectorUnitary
  rw [hdiag, Matrix.mul_one]
  exact hUU

/-- For an effect `0 ≤ M ≤ 1` and `t ∈ (0, 1)`, `M ≤ matRpow M t` (since `x ≤ x^t` on `[0, 1]`). -/
lemma le_matRpow_of_le_one {D : ℕ} {M : Matrix (Fin D) (Fin D) ℂ}
    (hM : M.PosSemidef) (hM1 : M ≤ 1) {t : ℝ} (_ht0 : 0 < t) (ht1 : t < 1) :
    M ≤ matRpow M t := by
  classical
  have heig1 : ∀ i, hM.isHermitian.eigenvalues i ≤ 1 :=
    (isHermitian_le_smul_one_iff hM.isHermitian 1).mp (by simpa using hM1)
  rw [Matrix.le_iff]
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hM.isHermitian.eigenvectorUnitary
  have hMspec : M = U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.isHermitian.spectral_theorem
  have hMt : matRpow M t = U * Matrix.diagonal (fun i =>
      ((if hM.isHermitian.eigenvalues i ≤ 0 then 0 else (hM.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) * star U := by
    simp only [matRpow, hM.isHermitian, ↓reduceDIte, U]
  have hdiff : matRpow M t - M = U * (Matrix.diagonal (fun i =>
      ((if hM.isHermitian.eigenvalues i ≤ 0 then 0 else (hM.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) -
      Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ))) * star U := by
    rw [hMt]; conv_lhs => arg 2; rw [hMspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hdiff]
  have hdiag : (Matrix.diagonal (fun i =>
      ((if hM.isHermitian.eigenvalues i ≤ 0 then 0 else (hM.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) -
      Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ))).PosSemidef := by
    have heq : Matrix.diagonal (fun i =>
        ((if hM.isHermitian.eigenvalues i ≤ 0 then 0 else (hM.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) -
        Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i =>
        (((if hM.isHermitian.eigenvalues i ≤ 0 then 0 else (hM.isHermitian.eigenvalues i) ^ t) -
          hM.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [heq, Matrix.posSemidef_diagonal_iff]
    intro i
    refine Complex.nonneg_iff.mpr ⟨?_, rfl⟩
    rw [Complex.ofReal_re, sub_nonneg]
    split_ifs with hle
    · exact hle
    · push Not at hle
      have h1 := Real.rpow_le_rpow_of_exponent_ge hle (heig1 i) ht1.le
      rwa [Real.rpow_one] at h1
  exact hdiag.mul_mul_conjTranspose_same U

lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- For any Hermitian matrix `A`, any eigenvector `A *ᵥ w = μ • w` with real `μ`, and any `s : ℝ`,
`matRpow A s *ᵥ w = (if μ ≤ 0 then 0 else μ^s) • w`. -/
lemma matRpow_mulVec_of_eigenvector {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian)
    {w : Fin D → ℂ} {μ : ℝ} (hw : A *ᵥ w = (μ : ℂ) • w) (s : ℝ) :
    matRpow A s *ᵥ w = ((if μ ≤ 0 then 0 else μ ^ s : ℝ) : ℂ) • w := by
  classical
  set V : Matrix (Fin D) (Fin D) ℂ := ↑hA.eigenvectorUnitary
  have hVV : V * star V = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVstarV : star V * V = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAspec : A = V * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star V := by
    simpa [V, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  set z : Fin D → ℂ := star V *ᵥ w
  have hz : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ z = (μ : ℂ) • z := by
    calc Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ z
        = (star V * V) *ᵥ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ (star V *ᵥ w)) := by
            rw [hVstarV, Matrix.one_mulVec]
      _ = star V *ᵥ ((V * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star V) *ᵥ w) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star V *ᵥ (A *ᵥ w) := by rw [← hAspec]
      _ = star V *ᵥ ((μ : ℂ) • w) := by rw [hw]
      _ = (μ : ℂ) • z := by rw [Matrix.mulVec_smul]
  have hz_entry : ∀ j, ((if hA.eigenvalues j ≤ 0 then 0 else (hA.eigenvalues j) ^ s : ℝ) : ℂ) * z j =
      ((if μ ≤ 0 then 0 else μ ^ s : ℝ) : ℂ) * z j := by
    intro j
    have hj := congrFun hz j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
    by_cases hzj : z j = 0
    · simp [hzj]
    · have hlam : (hA.eigenvalues j : ℂ) = (μ : ℂ) := mul_right_cancel₀ hzj hj
      have hlam' : hA.eigenvalues j = μ := Complex.ofReal_injective hlam
      rw [hlam']
  have hmat : matRpow A s = V * Matrix.diagonal (fun j =>
      ((if hA.eigenvalues j ≤ 0 then 0 else (hA.eigenvalues j) ^ s : ℝ) : ℂ)) * star V := by
    simp only [matRpow, hA, ↓reduceDIte, V]
  rw [hmat]
  calc (V * Matrix.diagonal (fun j =>
          ((if hA.eigenvalues j ≤ 0 then 0 else (hA.eigenvalues j) ^ s : ℝ) : ℂ)) * star V) *ᵥ w
      = V *ᵥ (Matrix.diagonal (fun j =>
          ((if hA.eigenvalues j ≤ 0 then 0 else (hA.eigenvalues j) ^ s : ℝ) : ℂ)) *ᵥ z) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, z]
    _ = V *ᵥ (((if μ ≤ 0 then 0 else μ ^ s : ℝ) : ℂ) • z) := by
          congr 1; ext j; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; exact hz_entry j
    _ = ((if μ ≤ 0 then 0 else μ ^ s : ℝ) : ℂ) • ((V * star V) *ᵥ w) := by
          rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
    _ = ((if μ ≤ 0 then 0 else μ ^ s : ℝ) : ℂ) • w := by rw [hVV, Matrix.one_mulVec]

/-- Unitary diagonalization uniqueness for `matRpow`: if `A = U * diag(μ) * star U` with `U` unitary
and real `μ`, then `matRpow A s = U * diag(if μ_i ≤ 0 then 0 else μ_i^s) * star U`. -/
lemma matRpow_eq_of_unitary_diag {D : ℕ} {A U : Matrix (Fin D) (Fin D) ℂ}
    (hUU : U * star U = 1) (hUstarU : star U * U = 1) (μ : Fin D → ℝ)
    (hA_eq : A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U) (s : ℝ) :
    matRpow A s = U * Matrix.diagonal (fun i =>
      ((if μ i ≤ 0 then 0 else (μ i) ^ s : ℝ) : ℂ)) * star U := by
  have hA : A.IsHermitian := by
    rw [hA_eq]
    show (U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U)ᴴ =
      U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U
    have hD : (Matrix.diagonal (fun i => (μ i : ℂ)))ᴴ = Matrix.diagonal (fun i => (μ i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
    have hstar : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
    have hU : Uᴴ = star U := rfl
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar, hD, hU, Matrix.mul_assoc]
  suffices hmul : matRpow A s * U = U * Matrix.diagonal (fun i =>
      ((if μ i ≤ 0 then 0 else (μ i) ^ s : ℝ) : ℂ)) by
    calc matRpow A s = matRpow A s * (U * star U) := by rw [hUU, Matrix.mul_one]
      _ = (matRpow A s * U) * star U := by rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i =>
          ((if μ i ≤ 0 then 0 else (μ i) ^ s : ℝ) : ℂ)) * star U := by rw [hmul]
  ext i k
  have hsingle : ∀ M : Matrix (Fin D) (Fin D) ℂ, (M *ᵥ Pi.single k 1) i = M i k := fun M => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcol : ∀ M : Matrix (Fin D) (Fin D) ℂ, (M * U) i k = (M *ᵥ (U *ᵥ Pi.single k 1)) i := by
    intro M; rw [Matrix.mulVec_mulVec, hsingle (M * U)]
  rw [hcol (matRpow A s)]
  have heig : A *ᵥ (U *ᵥ Pi.single k 1) = (μ k : ℂ) • (U *ᵥ Pi.single k 1) := by
    rw [hA_eq]
    calc (U * Matrix.diagonal (fun j => (μ j : ℂ)) * star U) *ᵥ (U *ᵥ Pi.single k 1)
        = U *ᵥ (Matrix.diagonal (fun j => (μ j : ℂ)) *ᵥ ((star U * U) *ᵥ Pi.single k 1)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ (Matrix.diagonal (fun j => (μ j : ℂ)) *ᵥ Pi.single k 1) := by
            rw [hUstarU, Matrix.one_mulVec]
      _ = U *ᵥ ((μ k : ℂ) • Pi.single k 1) := by
            congr 1; ext j; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            by_cases hjk : j = k <;> simp [hjk]
      _ = (μ k : ℂ) • (U *ᵥ Pi.single k 1) := Matrix.mulVec_smul _ _ _
  rw [matRpow_mulVec_of_eigenvector hA heig s]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  rw [hsingle U, mul_comm]

lemma unitary_diag_mul_unitary_diag {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hUstarU : star U * U = 1) (d₁ d₂ : Fin D → ℂ) :
    (U * Matrix.diagonal d₁ * star U) * (U * Matrix.diagonal d₂ * star U) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * star U := by
  calc (U * Matrix.diagonal d₁ * star U) * (U * Matrix.diagonal d₂ * star U)
      = U * (Matrix.diagonal d₁ * (star U * U) * Matrix.diagonal d₂) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * star U := by rw [hUstarU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * star U := by
          rw [Matrix.diagonal_mul_diagonal]

/-! ### 2. POVMs, Measured Rényi Divergence, and BFT Variational Representation -/

/-- A finite POVM `{M_j}_{j=1}^m` on `ℂ^D`: each `M_j ≥ 0` and `∑ M_j = 1`. -/
def IsPOVM {D m : ℕ} (M : Fin m → Matrix (Fin D) (Fin D) ℂ) : Prop :=
  (∀ j, (M j).PosSemidef) ∧ ∑ j : Fin m, M j = 1

/-- Single-outcome Rényi term `p^α * q^(1 - α)` in `EReal` (with `0^α * 0^(1-α) = 0` and
`p^α * 0^(1-α) = ⊤` for `p > 0`). -/
def renyiTerm (α p q : ℝ) : EReal :=
  if p ≤ 0 then 0
  else if q ≤ 0 then ⊤
  else ((p ^ α * q ^ (1 - α) : ℝ) : EReal)

/-- Exponential measured Rényi divergence `exp((α - 1) D_α^M(ρ ‖ σ))` in `EReal`. -/
def measuredRenyiExp {D : ℕ} (α : ℝ) (ρ σ : Matrix (Fin D) (Fin D) ℂ) : EReal :=
  ⨆ (m : ℕ) (M : Fin m → Matrix (Fin D) (Fin D) ℂ) (_ : IsPOVM M),
    ∑ j : Fin m, renyiTerm α (trReal (M j) ρ) (trReal (M j) σ)

/-- Support inclusion `supp ρ ⊆ supp σ` expressed via `Π_σ ρ Π_σ = ρ`, where `Π_σ = matRpow σ 0`. -/
def SuppIncluded {D : ℕ} (ρ σ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  σ ≠ 0 ∧ matRpow σ 0 * ρ * matRpow σ 0 = ρ

/-- Exponential sandwiched Rényi divergence `exp((α - 1) D̃_α(ρ ‖ σ))` in `EReal`. -/
def sandwichedRenyiExp {D : ℕ} (α : ℝ) (ρ σ : Matrix (Fin D) (Fin D) ℂ) : EReal := by
  classical
  exact if SuppIncluded ρ σ then
    let t := (α - 1) / α
    (((matRpow (matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2)) α).trace.re : ℝ) : EReal)
  else ⊤

/-- **BFT Variational Representation** (Appendix A, Eq. (8)):
for `α > 1`, `t = (α - 1)/α`, `ρ ∈ DensitySet D`, and `σ ∈ SubNormSet D` (including singular `σ` and `σ = 0`):
`exp((α - 1) D_α^M(ρ ‖ σ)) = sup_{ω ≥ 0} (α Tr(ρ ω^t) - (α - 1) Tr(σ ω))`. -/
theorem bft_variational {D : ℕ} {α : ℝ} (hα : 1 < α)
    {ρ σ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ ∈ DensitySet D) (hσ : σ ∈ SubNormSet D) :
    let t := (α - 1) / α
    measuredRenyiExp α ρ σ =
      ⨆ (ω : Matrix (Fin D) (Fin D) ℂ) (_ : ω.PosSemidef),
        ((α * trReal ρ (matRpow ω t) - (α - 1) * trReal σ ω : ℝ) : EReal) := by
  classical
  intro t
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have ht0 : 0 < t := div_pos hα1 hα0
  have ht1 : t < 1 := by simp only [t]; rw [div_lt_one hα0]; linarith
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun M => iSup_le fun hM => ?_
    let p : Fin m → ℝ := fun j => trReal (M j) ρ
    let q : Fin m → ℝ := fun j => trReal (M j) σ
    have hp_nn : ∀ j, 0 ≤ p j := fun j => trReal_nonneg (hM.1 j) hρ.1
    have hq_nn : ∀ j, 0 ≤ q j := fun j => trReal_nonneg (hM.1 j) hσ.1
    by_cases hsing : ∃ j : Fin m, 0 < p j ∧ q j ≤ 0
    · -- Singular case: q j₀ = 0 < p j₀. Testing ω = c • M j₀ (c → ∞) sends RHS to ⊤!
      obtain ⟨j₀, hp₀, hq₀⟩ := hsing
      have hq₀_eq : q j₀ = 0 := le_antisymm hq₀ (hq_nn j₀)
      have hMj₀_le1 : M j₀ ≤ 1 := by
        rw [← hM.2, Matrix.le_iff]
        have : ∑ j : Fin m, M j - M j₀ = ∑ j ∈ Finset.univ.erase j₀, M j := by
          rw [← Finset.add_sum_erase Finset.univ M (Finset.mem_univ j₀)]; abel
        rw [this]
        exact posSemidef_finset_sum _ _ fun j _ => hM.1 j
      have hMj₀_rpow : M j₀ ≤ matRpow (M j₀) t := le_matRpow_of_le_one (hM.1 j₀) hMj₀_le1 ht0 ht1
      suffices htop : (⨆ (ω : Matrix (Fin D) (Fin D) ℂ) (_ : ω.PosSemidef),
          ((α * trReal ρ (matRpow ω t) - (α - 1) * trReal σ ω : ℝ) : EReal)) = ⊤ by
        rw [htop]; exact le_top
      rw [eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
      cases z with
      | bot => exact bot_le
      | top => exact absurd hz (lt_irrefl _)
      | coe r =>
        -- Pick c > 0 with α * c^t * p j₀ ≥ r.
        set c : ℝ := (max (r / (α * p j₀)) 0 + 1) ^ (1 / t)
        have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
        have hct : c ^ t = max (r / (α * p j₀)) 0 + 1 := by
          simp only [c]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht0.ne', Real.rpow_one]
        let ω : Matrix (Fin D) (Fin D) ℂ := (c : ℂ) • M j₀
        have hω_psd : ω.PosSemidef := posSemidef_smul_real (hM.1 j₀) hc_pos.le
        refine le_iSup₂_of_le ω hω_psd ?_
        rw [EReal.coe_le_coe_iff]
        have htr_σ : trReal σ ω = 0 := by
          simp only [ω, trReal_smul_right, trReal_comm σ (M j₀)]
          change c * q j₀ = 0
          rw [hq₀_eq, mul_zero]
        have htr_ρ : c ^ t * p j₀ ≤ trReal ρ (matRpow ω t) := by
          simp only [ω]
          rw [matRpow_smul (hM.1 j₀) hc_pos ht0 ht1, trReal_smul_right]
          have h1 := trReal_mono_right hρ.1 hMj₀_rpow
          rw [trReal_comm ρ (M j₀)] at h1
          exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc_pos.le t)
        have hge_r : r ≤ α * (c ^ t * p j₀) := by
          rw [hct]
          have hmax : r / (α * p j₀) ≤ max (r / (α * p j₀)) 0 + 1 := by linarith [le_max_left (r / (α * p j₀)) 0]
          have hmul := mul_le_mul_of_nonneg_left hmax (mul_pos hα0 hp₀).le
          rw [mul_div_cancel₀ _ (mul_pos hα0 hp₀).ne'] at hmul
          linarith
        rw [htr_σ, mul_zero, sub_zero]
        nlinarith
    · -- Regular case: whenever q_j ≤ 0, p_j ≤ 0 (so p_j = 0).
      push Not at hsing
      let c : Fin m → ℝ := fun j => if q j ≤ 0 then 0 else (p j / q j) ^ α
      have hc_nn : ∀ j, 0 ≤ c j := fun j => by
        dsimp only [c]; split_ifs with hq
        · exact le_rfl
        · push Not at hq; exact Real.rpow_nonneg (div_nonneg (hp_nn j) hq.le) α
      let V : Fin m → Matrix (Fin D) (Fin D) ℂ := fun j => matRpow (M j) (1 / 2)
      let X : Fin m → Matrix (Fin D) (Fin D) ℂ := fun j => ((c j : ℝ) : ℂ) • 1
      have hV_sum : ∑ j : Fin m, (V j)ᴴ * V j = 1 := by
        have : ∀ j, (V j)ᴴ * V j = M j := fun j => by
          simp only [V]
          rw [(matRpow_isHermitian (M j) (1 / 2)).eq, matRpow_add (hM.1 j).isHermitian,
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one (hM.1 j)]
        simp_rw [this]; exact hM.2
      let ω : Matrix (Fin D) (Fin D) ℂ := ∑ j : Fin m, (V j)ᴴ * X j * V j
      have hω_eq : ω = ∑ j : Fin m, ((c j : ℝ) : ℂ) • M j := by
        simp only [ω, X, V]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          (matRpow_isHermitian (M j) (1 / 2)).eq, matRpow_add (hM.1 j).isHermitian,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one (hM.1 j)]
      have hω_psd : ω.PosSemidef := by
        rw [hω_eq]
        exact posSemidef_finset_sum Finset.univ _ fun j _ => posSemidef_smul_real (hM.1 j) (hc_nn j)
      have hhp := hansen_pedersen_rpow V hV_sum X
        (fun j => posSemidef_smul_real Matrix.PosSemidef.one (hc_nn j)) ht0 ht1
      have hX_rpow : ∀ j, matRpow (X j) t = (((c j) ^ t : ℝ) : ℂ) • 1 := fun j => by
        simp only [X]
        rcases eq_or_lt_of_le (hc_nn j) with h0 | hpos
        · rw [← h0, Real.zero_rpow ht0.ne', Complex.ofReal_zero, zero_smul]
          simp only [matRpow, Matrix.isHermitian_zero, ↓reduceDIte]
          have hz := congrFun ((Matrix.isHermitian_zero (n := Fin D) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl)
          simp [hz]
        · rw [matRpow_smul Matrix.PosSemidef.one hpos ht0 ht1, matRpow_one_matrix t]
      have hωt_ge : ∑ j : Fin m, (((c j) ^ t : ℝ) : ℂ) • M j ≤ matRpow ω t := by
        have hL : ∑ j : Fin m, (V j)ᴴ * matRpow (X j) t * V j =
            ∑ j : Fin m, (((c j) ^ t : ℝ) : ℂ) • M j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hX_rpow j, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          simp only [V]
          rw [(matRpow_isHermitian (M j) (1 / 2)).eq, matRpow_add (hM.1 j).isHermitian,
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one (hM.1 j)]
        rwa [hL] at hhp
      have hsum_eq : ∑ j : Fin m, renyiTerm α (p j) (q j) =
          ((∑ j : Fin m, (α * p j * (c j) ^ t - (α - 1) * q j * c j) : ℝ) : EReal) := by
        rw [ereal_coe_finset_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold renyiTerm
        by_cases hp0 : p j ≤ 0
        · have hpz : p j = 0 := le_antisymm hp0 (hp_nn j)
          simp only [hpz, le_rfl, ↓reduceIte, zero_mul, mul_zero, zero_sub]
          have hcz : c j = 0 := by
            dsimp only [c]; split_ifs with hq
            · rfl
            · rw [hpz, zero_div, Real.zero_rpow hα0.ne']
          simp [hcz]
        · push Not at hp0
          have hq0 : 0 < q j := lt_of_not_ge fun hq => by linarith [hsing j hp0]
          simp only [not_le.mpr hp0, not_le.mpr hq0, ↓reduceIte]
          congr 1
          have hcj : c j = (p j / q j) ^ α := by simp [c, not_le.mpr hq0]
          rw [hcj, ← Real.rpow_mul (div_nonneg hp0.le hq0.le)]
          have hat : α * t = α - 1 := by simp only [t]; field_simp [hα0.ne']
          rw [hat, Real.div_rpow hp0.le hq0.le, Real.div_rpow hp0.le hq0.le]
          have h1 : p j * (p j ^ (α - 1) / q j ^ (α - 1)) = p j ^ α * q j ^ (1 - α) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hq0.le, neg_sub, ← mul_assoc]
            congr 1
            calc p j * p j ^ (α - 1) = p j ^ (1 : ℝ) * p j ^ (α - 1) := by rw [Real.rpow_one]
              _ = p j ^ (1 + (α - 1)) := (Real.rpow_add hp0 1 (α - 1)).symm
              _ = p j ^ α := by ring_nf
          have h2 : q j * (p j ^ α / q j ^ α) = p j ^ α * q j ^ (1 - α) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hq0.le, mul_left_comm]
            congr 1
            calc q j * q j ^ (-α) = q j ^ (1 : ℝ) * q j ^ (-α) := by rw [Real.rpow_one]
              _ = q j ^ (1 + -α) := (Real.rpow_add hq0 1 (-α)).symm
              _ = q j ^ (1 - α) := by ring_nf
          rw [mul_assoc α, h1, mul_assoc (α - 1), h2]
          ring
      rw [hsum_eq]
      refine le_iSup₂_of_le ω hω_psd ?_
      rw [EReal.coe_le_coe_iff]
      have htr1 : ∑ j : Fin m, p j * (c j) ^ t ≤ trReal ρ (matRpow ω t) := by
        have hle := trReal_mono_right hρ.1 hωt_ge
        have hsum_tr : trReal ρ (∑ j : Fin m, (((c j) ^ t : ℝ) : ℂ) • M j) =
            ∑ j : Fin m, p j * (c j) ^ t := by
          simp only [trReal, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
          dsimp only [p, trReal]; rw [Matrix.trace_mul_comm]
        linarith
      have htr2 : trReal σ ω = ∑ j : Fin m, q j * c j := by
        rw [hω_eq]
        simp only [trReal, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
        dsimp only [q, trReal]; rw [Matrix.trace_mul_comm]
      have hsum_p : ∑ j : Fin m, α * p j * c j ^ t = α * ∑ j : Fin m, p j * c j ^ t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hsum_q : ∑ j : Fin m, (α - 1) * q j * c j = (α - 1) * ∑ j : Fin m, q j * c j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_sub_distrib, hsum_p, hsum_q, htr2]
      nlinarith
  · refine iSup_le fun ω => iSup_le fun hω => ?_
    set U : Matrix (Fin D) (Fin D) ℂ := ↑hω.isHermitian.eigenvectorUnitary
    have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hω.isHermitian.eigenvectorUnitary
    let P : Fin D → Matrix (Fin D) (Fin D) ℂ := fun k =>
      U * Matrix.diagonal (Pi.single k (1 : ℂ)) * star U
    have hP_povm : IsPOVM P := by
      refine ⟨fun k => ?_, ?_⟩
      · have hdk : (Matrix.diagonal (Pi.single k (1 : ℂ))).PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro i; by_cases hik : i = k
          · subst hik; simp
          · simp [hik]
        exact hdk.mul_mul_conjTranspose_same U
      · simp only [P, ← Matrix.sum_mul, ← Matrix.mul_sum]
        have hsum_d : ∑ k : Fin D, Matrix.diagonal (Pi.single k (1 : ℂ)) = 1 := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.diagonal_apply, Pi.single_apply]
          by_cases hij : i = j
          · subst hij; simp [Matrix.one_apply_eq]
          · simp [hij, Matrix.one_apply_ne hij]
        rw [hsum_d, Matrix.mul_one, hUUstar]
    refine le_trans ?_ (le_iSup₂ (f := fun m (M : Fin m → Matrix (Fin D) (Fin D) ℂ) =>
      ⨆ (_ : IsPOVM M), ∑ j : Fin m, renyiTerm α (trReal (M j) ρ) (trReal (M j) σ)) D P
      |> fun h => le_trans (le_iSup (fun (_ : IsPOVM P) =>
        ∑ j : Fin D, renyiTerm α (trReal (P j) ρ) (trReal (P j) σ)) hP_povm) h)
    have hω_sum : ω = ∑ k : Fin D, ((hω.isHermitian.eigenvalues k : ℝ) : ℂ) • P k := by
      have hωs : ω = U * Matrix.diagonal (fun i => (hω.isHermitian.eigenvalues i : ℂ)) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hω.isHermitian.spectral_theorem
      have hsum_P : ∑ k : Fin D, ((hω.isHermitian.eigenvalues k : ℝ) : ℂ) • P k =
          U * (∑ k : Fin D, ((hω.isHermitian.eigenvalues k : ℝ) : ℂ) •
            Matrix.diagonal (Pi.single k (1 : ℂ))) * star U := by
        simp only [P, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsum_P]
      conv_lhs => rw [hωs]
      congr 2; ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, Pi.single_apply,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hωt_sum : matRpow ω t = ∑ k : Fin D, (((hω.isHermitian.eigenvalues k) ^ t : ℝ) : ℂ) • P k := by
      have hωts : matRpow ω t = U * Matrix.diagonal (fun i =>
          ((if hω.isHermitian.eigenvalues i ≤ 0 then 0 else (hω.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) * star U := by
        simp only [matRpow, hω.isHermitian, ↓reduceDIte, U]
      have hsum_P : ∑ k : Fin D, (((hω.isHermitian.eigenvalues k) ^ t : ℝ) : ℂ) • P k =
          U * (∑ k : Fin D, (((hω.isHermitian.eigenvalues k) ^ t : ℝ) : ℂ) •
            Matrix.diagonal (Pi.single k (1 : ℂ))) * star U := by
        simp only [P, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsum_P]
      conv_lhs => rw [hωts]
      congr 2; ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, Pi.single_apply,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ i]
        simp only [Finset.mem_univ, ↓reduceIte]
        split_ifs with hle
        · rw [le_antisymm hle (hω.eigenvalues_nonneg i), Real.zero_rpow ht0.ne']
        · rfl
      · simp [hij]
    have htr_ρ : trReal ρ (matRpow ω t) = ∑ k : Fin D, trReal (P k) ρ * (hω.isHermitian.eigenvalues k) ^ t := by
      rw [hωt_sum]
      simp only [trReal, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm, Matrix.trace_mul_comm]
    have htr_σ : trReal σ ω = ∑ k : Fin D, trReal (P k) σ * hω.isHermitian.eigenvalues k := by
      conv_lhs => rw [hω_sum]
      simp only [trReal, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm, Matrix.trace_mul_comm]
    rw [htr_ρ, htr_σ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ereal_coe_finset_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hp_nn : 0 ≤ trReal (P k) ρ := trReal_nonneg (hP_povm.1 k) hρ.1
    have hq_nn : 0 ≤ trReal (P k) σ := trReal_nonneg (hP_povm.1 k) hσ.1
    have hlam_nn : 0 ≤ hω.isHermitian.eigenvalues k := hω.eigenvalues_nonneg k
    unfold renyiTerm
    by_cases hp0 : trReal (P k) ρ ≤ 0
    · have hpz : trReal (P k) ρ = 0 := le_antisymm hp0 hp_nn
      simp only [hpz, le_rfl, ↓reduceIte, zero_mul, mul_zero, zero_sub]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      nlinarith [mul_nonneg hα1.le (mul_nonneg hq_nn hlam_nn)]
    · by_cases hq0 : trReal (P k) σ ≤ 0
      · simp [hp0, hq0]
      · push Not at hp0 hq0
        simp only [not_le.mpr hp0, not_le.mpr hq0, ↓reduceIte, EReal.coe_le_coe_iff]
        have hy := young_renyi hα hp0.le hq0 hlam_nn
        linarith

/-! ### 3. Quantum Data Processing: `DM_α(ρ ‖ σ) ≤ D̃_α(ρ ‖ σ)` -/

/-- **Data processing for measured vs. sandwiched Rényi divergence**:
for all `α > 1`, `ρ ∈ DensitySet D`, and `σ ∈ SubNormSet D`,
`measuredRenyiExp α ρ σ ≤ sandwichedRenyiExp α ρ σ`.
Proved via `bft_variational` + `trReal_holder` + `araki_lieb_thirring` + `young_renyi`. -/
theorem measuredRenyiExp_le_sandwichedRenyiExp {D : ℕ} {α : ℝ} (hα : 1 < α)
    {ρ σ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ ∈ DensitySet D) (hσ : σ ∈ SubNormSet D) :
    measuredRenyiExp α ρ σ ≤ sandwichedRenyiExp α ρ σ := by
  classical
  unfold sandwichedRenyiExp
  split_ifs with hsupp
  · -- Support included: σ ≠ 0 and Π_σ ρ Π_σ = ρ.
    rw [bft_variational hα hρ hσ]
    set t := (α - 1) / α
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := by linarith
    have ht0 : 0 < t := div_pos hα1 hα0
    have ht1 : t < 1 := by simp only [t]; rw [div_lt_one hα0]; linarith
    refine iSup_le fun ω => iSup_le fun hω => ?_
    rw [EReal.coe_le_coe_iff]
    -- Lift σ to PosDef σ' = σ + (1 - Π_σ) > 0, and pinch ω to ω' = Π_σ ω Π_σ!
    set P : Matrix (Fin D) (Fin D) ℂ := matRpow σ 0
    set Q : Matrix (Fin D) (Fin D) ℂ := 1 - P
    set σ' : Matrix (Fin D) (Fin D) ℂ := σ + Q
    have hP_herm : Pᴴ = P := matRpow_isHermitian σ 0
    have hP_idem : P * P = P := by
      rw [matRpow_add hσ.1.isHermitian, add_zero]
    have hQ_herm : Qᴴ = Q := by simp [Q, hP_herm]
    have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hP_idem]
    have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP_idem]
    have hQ_idem : Q * Q = Q := by simp [Q, Matrix.sub_mul, Matrix.mul_sub, hP_idem]
    have hσP : σ * P = σ := by
      calc σ * P = matRpow σ 1 * matRpow σ 0 := by rw [matRpow_one hσ.1]
        _ = matRpow σ (1 + 0) := matRpow_add hσ.1.isHermitian 1 0
        _ = σ := by rw [add_zero, matRpow_one hσ.1]
    have hPσ : P * σ = σ := by
      calc P * σ = matRpow σ 0 * matRpow σ 1 := by rw [matRpow_one hσ.1]
        _ = matRpow σ (0 + 1) := matRpow_add hσ.1.isHermitian 0 1
        _ = σ := by rw [zero_add, matRpow_one hσ.1]
    have hσQ : σ * Q = 0 := by simp [Q, Matrix.mul_sub, hσP]
    have hQσ : Q * σ = 0 := by simp [Q, Matrix.sub_mul, hPσ]
    -- Show σ' is PosDef!
    have hσ'_pd : σ'.PosDef := by
      set U : Matrix (Fin D) (Fin D) ℂ := ↑hσ.1.isHermitian.eigenvectorUnitary
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hσ.1.isHermitian.eigenvectorUnitary
      have hspec : σ' = U * Matrix.diagonal (fun i =>
          ((if hσ.1.isHermitian.eigenvalues i ≤ 0 then 1 else hσ.1.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
        have hσs : σ = U * Matrix.diagonal (fun i => (hσ.1.isHermitian.eigenvalues i : ℂ)) * star U := by
          simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hσ.1.isHermitian.spectral_theorem
        have hPs : P = U * Matrix.diagonal (fun i =>
            ((if hσ.1.isHermitian.eigenvalues i ≤ 0 then 0 else 1 : ℝ) : ℂ)) * star U := by
          simp only [P, matRpow, hσ.1.isHermitian, ↓reduceDIte, U]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
          · simp [hij]
        have h1s : (1 : Matrix (Fin D) (Fin D) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
          have : Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) = 1 := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [Matrix.one_apply_eq]
            · simp [hij, Matrix.one_apply_ne hij]
          rw [this, Matrix.mul_one, hUU]
        simp only [σ', Q]
        conv_lhs => rw [hσs, h1s, hPs]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq]
          split_ifs with hle
          · rw [le_antisymm hle (hσ.1.eigenvalues_nonneg i)]; simp
          · simp
        · simp [hij]
      rw [hspec]
      have hdiag_pd : (Matrix.diagonal (fun i =>
          ((if hσ.1.isHermitian.eigenvalues i ≤ 0 then 1 else hσ.1.isHermitian.eigenvalues i : ℝ) : ℂ))).PosDef := by
        rw [Matrix.posDef_diagonal_iff]
        intro i
        refine Complex.pos_iff.mpr ⟨?_, rfl⟩
        rw [Complex.ofReal_re]
        split_ifs with hle
        · exact zero_lt_one
        · push Not at hle; exact hle
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨(hdiag_pd.posSemidef.mul_mul_conjTranspose_same U).isHermitian, fun v hv => ?_⟩
      have hv' : star U *ᵥ v ≠ 0 := fun h0 => hv (by
        calc v = (U * star U) *ᵥ v := by rw [hUU, Matrix.one_mulVec]
          _ = U *ᵥ (star U *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero])
      let dσ : Fin D → ℂ := fun i =>
        ((if hσ.1.isHermitian.eigenvalues i ≤ 0 then 1 else hσ.1.isHermitian.eigenvalues i : ℝ) : ℂ)
      have hquad : star v ⬝ᵥ ((U * Matrix.diagonal dσ * star U) *ᵥ v) =
          star (star U *ᵥ v) ⬝ᵥ (Matrix.diagonal dσ *ᵥ (star U *ᵥ v)) := by
        rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
        have : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
        rw [this]
      rw [hquad]; exact hdiag_pd.dotProduct_mulVec_pos hv'
    -- Pinch ω to ω' = P ω P: by Hansen-Pedersen with V = ![P, Q], P ω^t P ≤ (P ω P)^t!
    set ω' : Matrix (Fin D) (Fin D) ℂ := P * ω * P
    have hω'_psd : ω'.PosSemidef := by
      have h1 := hω.conjTranspose_mul_mul_same P; rwa [hP_herm] at h1
    have htr_ρ_le : trReal ρ (matRpow ω t) ≤ trReal ρ (matRpow ω' t) := by
      -- Since ρ = P ρ P, trReal ρ (matRpow ω t) = trReal ρ (P * matRpow ω t * P).
      have hρ_eq : trReal ρ (matRpow ω t) = trReal ρ (P * matRpow ω t * P) := by
        unfold trReal; congr 1
        calc (ρ * matRpow ω t).trace = (P * ρ * P * matRpow ω t).trace := by rw [hsupp.2]
          _ = (P * (ρ * P * matRpow ω t)).trace := by simp only [Matrix.mul_assoc]
          _ = (ρ * P * matRpow ω t * P).trace := Matrix.trace_mul_comm P (ρ * P * matRpow ω t)
          _ = (ρ * (P * matRpow ω t * P)).trace := by simp only [Matrix.mul_assoc]
      rw [hρ_eq]
      -- Apply Hansen-Pedersen to V = ![P, Q], X = ![ω, 0]: P ω^t P ≤ (P ω P)^t!
      let V : Fin 2 → Matrix (Fin D) (Fin D) ℂ := ![P, Q]
      let X : Fin 2 → Matrix (Fin D) (Fin D) ℂ := ![ω, 0]
      have hV : ∑ j : Fin 2, (V j)ᴴ * V j = 1 := by
        rw [Fin.sum_univ_two]
        simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, hP_herm, hQ_herm, hP_idem, hQ_idem, Q]
        abel
      have hhp := hansen_pedersen_rpow V hV X (fun j => by fin_cases j; exact hω; exact Matrix.PosSemidef.zero) ht0 ht1
      have h0r : matRpow (0 : Matrix (Fin D) (Fin D) ℂ) t = 0 := by
        simp only [matRpow, Matrix.isHermitian_zero, ↓reduceDIte]
        have hz := congrFun ((Matrix.isHermitian_zero (n := Fin D) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl)
        simp [hz]
      have hL : ∑ j : Fin 2, (V j)ᴴ * matRpow (X j) t * V j = P * matRpow ω t * P := by
        rw [Fin.sum_univ_two]
        simp [V, X, hP_herm, hQ_herm, h0r]
      have hR : ∑ j : Fin 2, (V j)ᴴ * X j * V j = ω' := by
        rw [Fin.sum_univ_two]
        simp [V, X, hP_herm, hQ_herm, ω']
      rw [hL, hR] at hhp
      exact trReal_mono_right hρ.1 hhp
    have htr_σ'_eq : trReal σ' ω' = trReal σ ω := by
      unfold trReal; congr 1
      calc (σ' * (P * ω * P)).trace = ((σ + Q) * P * ω * P).trace := by simp only [σ', Matrix.mul_assoc]
        _ = (σ * ω * P).trace := by rw [Matrix.add_mul, hσP, hQP, add_zero]
        _ = (P * σ * ω).trace := by rw [Matrix.trace_mul_comm (σ * ω) P, Matrix.mul_assoc]
        _ = (σ * ω).trace := by rw [hPσ]
    -- Show matRpow σ' (-t/2) * ρ * matRpow σ' (-t/2) = matRpow σ (-t/2) * ρ * matRpow σ (-t/2)!
    have hσ'_rpow : ∀ s : ℝ, matRpow σ' s * P = matRpow σ s ∧ P * matRpow σ' s = matRpow σ s := by
      intro s
      set U : Matrix (Fin D) (Fin D) ℂ := ↑hσ.1.isHermitian.eigenvectorUnitary
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hσ.1.isHermitian.eigenvectorUnitary
      have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hσ.1.isHermitian.eigenvectorUnitary
      let μ : Fin D → ℝ := fun i =>
        if hσ.1.isHermitian.eigenvalues i ≤ 0 then 1 else hσ.1.isHermitian.eigenvalues i
      have hμ_pos : ∀ i, 0 < μ i := fun i => by
        dsimp only [μ]; split_ifs with hle
        · exact zero_lt_one
        · push Not at hle; exact hle
      have hσ'_spec : σ' = U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U := by
        have hσs : σ = U * Matrix.diagonal (fun i => (hσ.1.isHermitian.eigenvalues i : ℂ)) * star U := by
          simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hσ.1.isHermitian.spectral_theorem
        have hPs : P = U * Matrix.diagonal (fun i =>
            ((if hσ.1.isHermitian.eigenvalues i ≤ 0 then 0 else 1 : ℝ) : ℂ)) * star U := by
          simp only [P, matRpow, hσ.1.isHermitian, ↓reduceDIte, U]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
          · simp [hij]
        have h1s : (1 : Matrix (Fin D) (Fin D) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
          have : Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) = 1 := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [Matrix.one_apply_eq]
            · simp [hij, Matrix.one_apply_ne hij]
          rw [this, Matrix.mul_one, hUU]
        simp only [σ', Q]
        conv_lhs => rw [hσs, h1s, hPs]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, μ]
          split_ifs with hle
          · rw [le_antisymm hle (hσ.1.eigenvalues_nonneg i)]; simp
          · simp
        · simp [hij]
      have hσ'_s := matRpow_eq_of_unitary_diag hUU hUstarU μ hσ'_spec s
      have hPs : P = U * Matrix.diagonal (fun i =>
          ((if hσ.1.isHermitian.eigenvalues i ≤ 0 then 0 else 1 : ℝ) : ℂ)) * star U := by
        simp only [P, matRpow, hσ.1.isHermitian, ↓reduceDIte, U]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
        · simp [hij]
      have hσs : matRpow σ s = U * Matrix.diagonal (fun i =>
          ((if hσ.1.isHermitian.eigenvalues i ≤ 0 then 0 else (hσ.1.isHermitian.eigenvalues i) ^ s : ℝ) : ℂ)) * star U := by
        simp only [matRpow, hσ.1.isHermitian, ↓reduceDIte, U]
      constructor
      · rw [hσ'_s, hPs, hσs, unitary_diag_mul_unitary_diag hUstarU]
        congr 3; funext i
        have hpos := not_le.mpr (hμ_pos i)
        simp only [hpos, ↓reduceIte, μ]
        split_ifs <;> simp
      · rw [hPs, hσ'_s, hσs, unitary_diag_mul_unitary_diag hUstarU]
        congr 3; funext i
        have hpos := not_le.mpr (hμ_pos i)
        simp only [hpos, ↓reduceIte, μ]
        split_ifs <;> simp
    -- Now apply trReal_holder + araki_lieb_thirring + young_renyi to A = σ'^{-t/2} ρ σ'^{-t/2} and B = σ'^{t/2} ω'^t σ'^{t/2}!
    set A := matRpow σ' (-t / 2) * ρ * matRpow σ' (-t / 2)
    set B := matRpow σ' (t / 2) * matRpow ω' t * matRpow σ' (t / 2)
    have hA_psd : A.PosSemidef := by
      have h1 := hρ.1.conjTranspose_mul_mul_same (matRpow σ' (-t / 2))
      rwa [(matRpow_isHermitian σ' (-t / 2)).eq] at h1
    have hB_psd : B.PosSemidef := by
      have h1 := (matRpow_posSemidef ω' t).conjTranspose_mul_mul_same (matRpow σ' (t / 2))
      rwa [(matRpow_isHermitian σ' (t / 2)).eq] at h1
    have htr_AB : trReal A B = trReal ρ (matRpow ω' t) := by
      have h1 : matRpow σ' (-t / 2) * matRpow σ' (t / 2) = 1 := by
        rw [matRpow_add hσ'_pd.isHermitian, show -t / 2 + t / 2 = 0 by ring, matRpow_zero_mul hσ'_pd]
      have h2 : matRpow σ' (t / 2) * matRpow σ' (-t / 2) = 1 := by
        rw [matRpow_add hσ'_pd.isHermitian, show t / 2 + -t / 2 = 0 by ring, matRpow_zero_mul hσ'_pd]
      unfold trReal; congr 1
      calc (A * B).trace
          = (matRpow σ' (-t / 2) * (ρ * (matRpow σ' (-t / 2) * matRpow σ' (t / 2)) *
              matRpow ω' t * matRpow σ' (t / 2))).trace := by simp only [A, B, Matrix.mul_assoc]
        _ = (ρ * matRpow ω' t * (matRpow σ' (t / 2) * matRpow σ' (-t / 2))).trace := by
              rw [h1, Matrix.mul_one, Matrix.trace_mul_comm (matRpow σ' (-t / 2))]
              simp only [Matrix.mul_assoc]
        _ = (ρ * matRpow ω' t).trace := by rw [h2, Matrix.mul_one]
    have hhold := trReal_holder hA_psd hB_psd hα (one_lt_one_div ht0 ht1) (by
      simp only [t]; field_simp [hα0.ne', hα1.ne']; ring)
    have halt := araki_lieb_thirring hω'_psd hσ'_pd ht0 ht1
    -- Combine: trReal ρ (matRpow ω' t) ≤ (Tr A^α)^(1/α) * (trReal σ' ω')^t!
    have htrA_nn : 0 ≤ (matRpow A α).trace.re :=
      (Complex.nonneg_iff.mp (matRpow_posSemidef A α).trace_nonneg).1
    have htrB_nn : 0 ≤ (matRpow B (1 / t)).trace.re :=
      (Complex.nonneg_iff.mp (matRpow_posSemidef B (1 / t)).trace_nonneg).1
    have htrσ_nn : 0 ≤ trReal σ' ω' := trReal_nonneg hσ'_pd.posSemidef hω'_psd
    have hprod_le : trReal ρ (matRpow ω' t) ≤ ((matRpow A α).trace.re) ^ (1 / α) * (trReal σ' ω') ^ t := by
      have h1 : ((matRpow B (1 / t)).trace.re) ^ (1 / (1 / t)) ≤ (trReal σ' ω') ^ t := by
        rw [one_div_one_div]
        exact Real.rpow_le_rpow htrB_nn halt ht0.le
      calc trReal ρ (matRpow ω' t) = trReal A B := htr_AB.symm
        _ ≤ ((matRpow A α).trace.re) ^ (1 / α) * ((matRpow B (1 / t)).trace.re) ^ (1 / (1 / t)) := hhold
        _ ≤ ((matRpow A α).trace.re) ^ (1 / α) * (trReal σ' ω') ^ t :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg htrA_nn _)
    -- Apply Young's inequality: α * x^(1/α) * y^t - (α - 1) * y ≤ x!
    have hyoung : α * (((matRpow A α).trace.re) ^ (1 / α) * (trReal σ' ω') ^ t) -
        (α - 1) * trReal σ' ω' ≤ (matRpow A α).trace.re := by
      have hy := young_renyi hα (Real.rpow_nonneg htrA_nn (1 / α)) zero_lt_one htrσ_nn
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul htrA_nn, one_div_mul_cancel hα0.ne',
        Real.rpow_one] at hy
      linarith
    have hA_eq : A = matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2) := by
      simp only [A]
      calc matRpow σ' (-t / 2) * ρ * matRpow σ' (-t / 2)
          = matRpow σ' (-t / 2) * (P * ρ * P) * matRpow σ' (-t / 2) := by rw [hsupp.2]
        _ = (matRpow σ' (-t / 2) * P) * ρ * (P * matRpow σ' (-t / 2)) := by simp only [Matrix.mul_assoc]
        _ = matRpow σ (-t / 2) * ρ * matRpow σ (-t / 2) := by
            rw [(hσ'_rpow (-t / 2)).1, (hσ'_rpow (-t / 2)).2]
    rw [← hA_eq]
    nlinarith [htr_ρ_le, htr_σ'_eq, hprod_le, hyoung]
  · exact le_top

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end
