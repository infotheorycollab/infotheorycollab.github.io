import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiLogDeriv
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiDpi
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed

/-!
# Operator Monotonicity of Matrix Logarithm & Conditional-Entropy Bounds for Theorem 3

Provides the three self-contained quantum information inequalities used in Theorem 3 (`thm:rep`):
1. `posDef_inv_antitone`: `0 < A ≤ B → B⁻¹ ≤ A⁻¹`.
2. `matLog_mono`: Löwner's operator monotonicity `0 < A ≤ B → matLog A ≤ matLog B`
   (proved directly from `UmegakiLogDeriv.matLog_entry_eq_integral`).
3. `classical_quantum_cond_entropy_le_log_affinity`: Receiver bound
   `H(U | B) ≤ ln(1 + Tr(√ρ_+ √ρ_-)) ≤ Tr(√ρ_+ √ρ_-)` for `ω = diag(ρ_+, ρ_-) / 2`.
4. `classical_quantum_cond_entropy_ge_error`: Environment min-entropy bound
   `H(U | E) ≥ e` where `e = 1 - Tr(ξ_- + (ξ_+ - ξ_-)_+)`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OpLogMono

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering (negMulLog)

private lemma posSemidef_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hc)

private lemma posDef_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c) : ((c : ℂ) • A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, hA.isHermitian.eq]; simp,
    fun v hv => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hAv := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv
  rw [Complex.lt_def] at hAv ⊢
  simp only [Complex.zero_re, Complex.zero_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hAv ⊢
  exact ⟨mul_pos hc hAv.1, by rw [← hAv.2, mul_zero]⟩

private lemma posSemidef_add_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1 := Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v)
  have h2 := Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hv)
  rw [Complex.lt_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im] at h1 h2 ⊢
  exact ⟨by linarith [h1.1, h2.1], by rw [← h1.2, ← h2.2, add_zero]⟩

private lemma intervalIntegrable_sum_finset {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι : Type*} {s : Finset ι} {t : Set ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (by
        have hsum := IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
        convert hsum using 1
        funext x; exact (Finset.sum_apply x s (fun i => f i)).symm),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Matrix Square Root and Operator Antitonicity of Inversion -/

/-- Positive semidefinite square root `√M` of a PSD matrix `M`. -/
noncomputable def matSqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun k => ((Real.sqrt (hM.isHermitian.eigenvalues k) : ℝ) : ℂ)) *
    (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

theorem matSqrt_isHermitian {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    (matSqrt hM).IsHermitian := by
  unfold matSqrt Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2

theorem matSqrt_mul_self {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    matSqrt hM * matSqrt hM = M := by
  let U : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
  let Ds : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun k => ((Real.sqrt (hM.isHermitian.eigenvalues k) : ℝ) : ℂ))
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2)
  have hspec : M = U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hcalc : U * Ds * Uᴴ * (U * Ds * Uᴴ) = M := by
    calc U * Ds * Uᴴ * (U * Ds * Uᴴ)
        = U * (Ds * (Uᴴ * U) * Ds) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
            rw [hU_l, Matrix.mul_one]
            dsimp only [Ds]; rw [Matrix.diagonal_mul_diagonal]
            congr 3; funext k
            rw [← Complex.ofReal_mul]
            exact congrArg Complex.ofReal (Real.mul_self_sqrt (hM.eigenvalues_nonneg k))
      _ = M := hspec.symm
  have hms : matSqrt hM = U * Ds * Uᴴ := by simp only [matSqrt, U, Ds]
  rw [hms]
  exact hcalc

theorem matSqrt_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    (matSqrt hM).PosSemidef := by
  have hD : (Matrix.diagonal (fun k => ((Real.sqrt (hM.isHermitian.eigenvalues k) : ℝ) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  exact hD.mul_mul_conjTranspose_same _

/-- Positive-definite inverse `A⁻¹` for `A.PosDef`, via spectral decomposition. -/
theorem posDef_inv_eq_spectral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    A⁻¹ = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun k => (((hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2)
  have hU_r : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2)
  have hspec : A = U * Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  apply Matrix.inv_eq_right_inv
  conv_lhs => arg 1; rw [hspec]
  calc U * Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun k => (((hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun k => (((hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * 1 * Uᴴ := by
          rw [hU_l, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          simp only [Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (hA.eigenvalues_pos i).ne', Complex.ofReal_one]
          · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hU_r]

/-- **Operator antitonicity of matrix inversion:** if `0 < A ≤ B`, then `B⁻¹ ≤ A⁻¹`. -/
theorem posDef_inv_antitone {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  -- Let `S = A^{-1/2}` (Hermitian, `S * A * S = 1`, `S * S = A⁻¹`).
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2)
  have hU_r : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2)
  have hspecA : A = U * Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  let Dinv : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun k => (((Real.sqrt (hA.isHermitian.eigenvalues k))⁻¹ : ℝ) : ℂ))
  let Dval : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ))
  let S : Matrix (Fin d) (Fin d) ℂ := U * Dinv * Uᴴ
  have hS_H : S.IsHermitian := by
    unfold Matrix.IsHermitian; dsimp only [S, Dinv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
  have hSS : S * S = A⁻¹ := by
    rw [posDef_inv_eq_spectral hA]
    dsimp only [S]
    calc U * Dinv * Uᴴ * (U * Dinv * Uᴴ)
        = U * (Dinv * (Uᴴ * U) * Dinv) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => (((hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
          rw [hU_l, Matrix.mul_one]
          dsimp only [Dinv]; rw [Matrix.diagonal_mul_diagonal]
          congr 3; funext k
          have hpos := hA.eigenvalues_pos k
          have h1 : (Real.sqrt (hA.isHermitian.eigenvalues k))⁻¹ *
              (Real.sqrt (hA.isHermitian.eigenvalues k))⁻¹ = (hA.isHermitian.eigenvalues k)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hpos.le]
          rw [← Complex.ofReal_mul]
          exact congrArg Complex.ofReal h1
  have hSAS : S * A * S = 1 := by
    conv_lhs => arg 1; arg 2; rw [hspecA]
    dsimp only [S]
    change U * Dinv * Uᴴ * (U * Dval * Uᴴ) * (U * Dinv * Uᴴ) = 1
    calc U * Dinv * Uᴴ * (U * Dval * Uᴴ) * (U * Dinv * Uᴴ)
        = U * (Dinv * (Uᴴ * U) * Dval * (Uᴴ * U) * Dinv) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          rw [hU_l, Matrix.mul_one, Matrix.mul_one]
          dsimp only [Dinv, Dval]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij
            have hpos := hA.eigenvalues_pos i
            have h1 : (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ * hA.isHermitian.eigenvalues i *
                (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ = 1 := by
              have hsq : Real.sqrt (hA.isHermitian.eigenvalues i) * Real.sqrt (hA.isHermitian.eigenvalues i) =
                  hA.isHermitian.eigenvalues i := Real.mul_self_sqrt hpos.le
              have hsne : Real.sqrt (hA.isHermitian.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              field_simp [hsne]; linarith
            simp only [↓reduceIte, ← Complex.ofReal_mul, h1, Complex.ofReal_one]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_r]
  -- Let `Z = S * B * S`: then `Z ≥ 1` (`(Z - 1).PosSemidef`) and `Z.PosDef`!
  let Z := S * B * S
  have hZ_ge : (Z - 1).PosSemidef := by
    have h1 := hle.mul_mul_conjTranspose_same S
    rwa [hS_H.eq, Matrix.mul_sub, Matrix.sub_mul, hSAS] at h1
  have hZ_pd : Z.PosDef := by
    have h1 : Z = (Z - 1) + 1 := by simp
    rw [h1]
    exact posSemidef_add_posDef hZ_ge Matrix.PosDef.one
  -- Since `Z ≥ 1`, all eigenvalues of `Z` are `≥ 1`, so `1 - Z⁻¹` is PSD!
  have hZ_inv_le : (1 - Z⁻¹).PosSemidef := by
    rw [posDef_inv_eq_spectral hZ_pd]
    let V : Matrix (Fin d) (Fin d) ℂ := hZ_pd.isHermitian.eigenvectorUnitary
    have hV_r : V * Vᴴ = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hZ_pd.isHermitian.eigenvectorUnitary.2)
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) - V * Matrix.diagonal (fun k => (((hZ_pd.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Vᴴ =
        V * Matrix.diagonal (fun k => ((1 - (hZ_pd.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Vᴴ := by
      calc (1 : Matrix (Fin d) (Fin d) ℂ) - V * Matrix.diagonal _ * Vᴴ
          = V * 1 * Vᴴ - V * Matrix.diagonal _ * Vᴴ := by rw [Matrix.mul_one, hV_r]
        _ = V * (1 - Matrix.diagonal _) * Vᴴ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = V * Matrix.diagonal (fun k => ((1 - (hZ_pd.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Vᴴ := by
            congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
    rw [h1]
    refine (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same V
    have heig_ge1 : 1 ≤ hZ_pd.isHermitian.eigenvalues k := by
      -- Evaluate `quadForm (Z - 1)` on the `k`-th eigenvector of `Z`!
      let v : Fin d → ℂ := fun i => V i k
      have hnorm : star v ⬝ᵥ v = 1 := by
        have hV_l : Vᴴ * V = 1 := by
          simpa [V, Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff'.mp hZ_pd.isHermitian.eigenvectorUnitary.2)
        simpa [v, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hV_l k) k
      have hZv : Z.mulVec v = (hZ_pd.isHermitian.eigenvalues k : ℂ) • v := by
        simpa [v, V] using hZ_pd.isHermitian.mulVec_eigenvectorBasis k
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hZ_ge).2 v
      rw [Matrix.sub_mulVec, hZv, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, hnorm,
        smul_eq_mul, mul_one] at hq
      have hre := (Complex.le_def.mp hq).1
      simp at hre; linarith
    have hinv_le : (hZ_pd.isHermitian.eigenvalues k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ heig_ge1
    linarith
  -- Conjugate `1 - Z⁻¹ ≥ 0` by `S`: `S * (1 - Z⁻¹) * S = A⁻¹ - B⁻¹`!
  have hSZS : S * Z⁻¹ * S = B⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    have hZ_r : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr (by
      intro h0
      have hpos := hZ_pd.det_pos
      rw [h0] at hpos; exact lt_irrefl _ hpos))
    have hS_inv : ∃ T : Matrix (Fin d) (Fin d) ℂ, S * T = 1 ∧ T * S = 1 := by
      let Dsq : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.diagonal (fun k => ((Real.sqrt (hA.isHermitian.eigenvalues k) : ℝ) : ℂ))
      refine ⟨U * Dsq * Uᴴ, ?_, ?_⟩
      · dsimp only [S]
        calc U * Dinv * Uᴴ * (U * Dsq * Uᴴ)
            = U * (Dinv * (Uᴴ * U) * Dsq) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * 1 * Uᴴ := by
              rw [hU_l, Matrix.mul_one]; dsimp only [Dinv, Dsq]; rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
              by_cases hij : i = j
              · subst hij
                have hne := (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
                simp only [↓reduceIte, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]
              · simp [hij]
          _ = 1 := by rw [Matrix.mul_one, hU_r]
      · dsimp only [S]
        calc U * Dsq * Uᴴ * (U * Dinv * Uᴴ)
            = U * (Dsq * (Uᴴ * U) * Dinv) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * 1 * Uᴴ := by
              rw [hU_l, Matrix.mul_one]; dsimp only [Dinv, Dsq]; rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
              by_cases hij : i = j
              · subst hij
                have hne := (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
                simp only [↓reduceIte, ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one]
              · simp [hij]
          _ = 1 := by rw [Matrix.mul_one, hU_r]
    obtain ⟨T, hST, hTS⟩ := hS_inv
    calc B * (S * Z⁻¹ * S)
        = (T * S) * B * (S * Z⁻¹ * S) := by rw [hTS, Matrix.one_mul]
      _ = T * (S * B * S * Z⁻¹) * S := by simp only [Matrix.mul_assoc]
      _ = T * 1 * S := by rw [show S * B * S = Z from rfl, hZ_r]
      _ = 1 := by rw [Matrix.mul_one, hTS]
  have hres := hZ_inv_le.mul_mul_conjTranspose_same S
  rwa [hS_H.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS, hSZS] at hres

/-! ### 2. Löwner's Operator Monotonicity of `matLog` -/

set_option maxHeartbeats 600000 in
/-- **Operator monotonicity of matrix logarithm:** if `0 < A ≤ B`, then `matLog A ≤ matLog B`. -/
theorem matLog_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : (B - A).PosSemidef) :
    (matLog B hB - matLog A hA).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(matLog_isHermitian hB).sub (matLog_isHermitian hA), fun v => ?_⟩
  -- For any `v`, `star v ⬝ᵥ (matLog B - matLog A).mulVec v` is real (Hermitian) and equals
  -- `∫ s in (0:ℝ)..1, star v ⬝ᵥ ((B - 1) Y_s⁻¹ - (A - 1) X_s⁻¹).mulVec v`!
  have hH := (matLog_isHermitian hB).sub (matLog_isHermitian hA)
  have him : (star v ⬝ᵥ (matLog B hB - matLog A hA).mulVec v).im = 0 := by
    have hconj : star (star v ⬝ᵥ (matLog B hB - matLog A hA).mulVec v) =
        star v ⬝ᵥ (matLog B hB - matLog A hA).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : star ((matLog B hB - matLog A hA) i j) = (matLog B hB - matLog A hA) j i := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) i
      simp only [star_star, hij]; ring
    have := congrArg Complex.im hconj
    simp [Complex.star_def] at this; linarith
  rw [Complex.le_def]
  refine ⟨?_, him.symm⟩
  -- Express `Re(⟨v, (matLog B - matLog A) v⟩)` as an integral over `s ∈ [0, 1]`!
  let fA : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s =>
    (A - 1) * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹
  let fB : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s =>
    (B - 1) * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • B)⁻¹
  -- Continuity of `fA i j` and `fB i j` on `[0, 1]` via `resolvent_inv_spectral`
  have hf_cont : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef) (i j : Fin d),
      ContinuousOn (fun s : ℝ =>
        ((M - 1) * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • M)⁻¹) i j)
        (Set.Icc 0 1) := by
    intro M hM i j
    let U := hermEigUnitary hM.isHermitian
    have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hM.isHermitian
    have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hM.isHermitian
    have hM_spec : M = U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
      simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hM.isHermitian.spectral_theorem
    have hcongr : Set.EqOn
        (fun s : ℝ => ((M - 1) * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • M)⁻¹) i j)
        (fun s : ℝ => ∑ k : Fin d, (U i k * star (U j k)) *
          (((hM.isHermitian.eigenvalues k - 1) * ((1 - s) + s * hM.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ))
        (Set.Icc 0 1) := by
      intro s hs
      dsimp only
      rw [resolvent_inv_spectral hM hs.1 hs.2]
      have hMm1 : M - 1 = U * Matrix.diagonal (fun k => ((hM.isHermitian.eigenvalues k - 1 : ℝ) : ℂ)) * Uᴴ := by
        calc M - 1 = U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ - U * 1 * Uᴴ := by
              rw [Matrix.mul_one, hU_r]; conv_lhs => rw [hM_spec]
          _ = U * (Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) - 1) * Uᴴ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          _ = U * Matrix.diagonal (fun k => ((hM.isHermitian.eigenvalues k - 1 : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hab]
      rw [hMm1]
      have hm : U * Matrix.diagonal (fun k => ((hM.isHermitian.eigenvalues k - 1 : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun k => ((((1 - s) + s * hM.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Uᴴ) =
          U * Matrix.diagonal (fun k => (((hM.isHermitian.eigenvalues k - 1) *
            ((1 - s) + s * hM.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
          Matrix.diagonal_mul_diagonal]
        congr 2; ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal_apply, Complex.ofReal_mul, hab]
      rw [hm, Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine (ContinuousOn.congr ?_ hcongr)
    refine continuousOn_sum_finset fun k _ => ?_
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    have hden_cont : ContinuousOn (fun s : ℝ => (1 - s) + s * hM.isHermitian.eigenvalues k) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).add (continuousOn_id.mul continuousOn_const)
    have hden_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) + s * hM.isHermitian.eigenvalues k ≠ 0 := by
      intro s hs
      have hpos := hM.eigenvalues_pos k
      by_cases hs0 : s = 0
      · subst hs0; norm_num
      · have : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        linarith [mul_pos this hpos, sub_nonneg.mpr hs.2]
    exact continuousOn_const.mul (hden_cont.inv₀ hden_ne)
  have hint : ∀ i j : Fin d,
      IntervalIntegrable (fun s => fB s i j - fA s i j) MeasureTheory.volume 0 1 := fun i j =>
    ((hf_cont hB i j).sub (hf_cont hA i j)).intervalIntegrable_of_Icc zero_le_one
  -- Rewrite `⟨v, (matLog B - matLog A) v⟩ = ∫ s in 0..1, ⟨v, (fB s - fA s) v⟩`
  have hquad_int : (star v ⬝ᵥ (matLog B hB - matLog A hA).mulVec v).re =
      ∫ s in (0 : ℝ)..1, (star v ⬝ᵥ (fB s - fA s).mulVec v).re := by
    have hsum_eq : star v ⬝ᵥ (matLog B hB - matLog A hA).mulVec v =
        ∫ s in (0 : ℝ)..1, (star v ⬝ᵥ (fB s - fA s).mulVec v) := by
      have h1 : star v ⬝ᵥ (matLog B hB - matLog A hA).mulVec v =
          ∑ i : Fin d, ∑ j : Fin d, star (v i) * (matLog B hB i j - matLog A hA i j) * v j := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∀ s : ℝ, star v ⬝ᵥ (fB s - fA s).mulVec v =
          ∑ i : Fin d, ∑ j : Fin d, star (v i) * (fB s i j - fA s i j) * v j := fun s => by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      simp_rw [h2]
      rw [intervalIntegral_sum_finset]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral_sum_finset]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [matLog_entry_eq_integral hB i j, matLog_entry_eq_integral hA i j,
            ← intervalIntegral.integral_sub ((hf_cont hB i j).intervalIntegrable_of_Icc zero_le_one)
              ((hf_cont hA i j).intervalIntegrable_of_Icc zero_le_one)]
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
          rfl
        · intro j _
          exact (((hint i j).const_mul _).mul_const _)
      · intro i _
        exact intervalIntegrable_sum_finset fun j _ => (((hint i j).const_mul _).mul_const _)
    rw [hsum_eq]
    have hre := Complex.reCLM.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
      (f := fun s => star v ⬝ᵥ (fB s - fA s).mulVec v) (by
        have h2 : (fun s => star v ⬝ᵥ (fB s - fA s).mulVec v) =
            fun s => ∑ i : Fin d, ∑ j : Fin d, star (v i) * (fB s i j - fA s i j) * v j := by
          funext s
          simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h2]
        exact intervalIntegrable_sum_finset fun i _ =>
          intervalIntegrable_sum_finset fun j _ => (((hint i j).const_mul _).mul_const _))
    exact hre.symm
  rw [hquad_int]
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
  by_cases hs0 : s = 0
  · subst hs0
    have hf0 : fB 0 - fA 0 = B - A := by
      dsimp only [fA, fB]; simp
    rw [hf0]
    exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 v)).1
  · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    -- For `s ∈ (0, 1]`, `fB s - fA s = s⁻¹ • (X_s⁻¹ - Y_s⁻¹)` where `0 < X_s ≤ Y_s`!
    let Xs := ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A
    let Ys := ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • B
    have hXs_pd : Xs.PosDef := one_sub_smul_one_add_smul_posDef hA hs.1 hs.2
    have hYs_pd : Ys.PosDef := one_sub_smul_one_add_smul_posDef hB hs.1 hs.2
    have hXY_le : (Ys - Xs).PosSemidef := by
      have h1 : Ys - Xs = (s : ℂ) • (B - A) := by dsimp only [Xs, Ys]; ext i j; simp; ring
      rw [h1]; exact posSemidef_smul_real hle hs_pos.le
    have hinv_le : (Xs⁻¹ - Ys⁻¹).PosSemidef := posDef_inv_antitone hXs_pd hYs_pd hXY_le
    have hident : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef),
        (M - 1) * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • M)⁻¹ =
        ((s⁻¹ : ℝ) : ℂ) • (1 - (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • M)⁻¹) := by
      intro M hM
      let Ms := ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • M
      have hMs_pd : Ms.PosDef := one_sub_smul_one_add_smul_posDef hM hs.1 hs.2
      have hMs_inv : Ms * Ms⁻¹ = 1 := Matrix.mul_nonsing_inv Ms (isUnit_iff_ne_zero.mpr (by
        intro h0; have := hMs_pd.det_pos; rw [h0] at this; exact lt_irrefl _ this))
      have hdiff : M - 1 = ((s⁻¹ : ℝ) : ℂ) • (Ms - 1) := by
        dsimp only [Ms]; ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply]
        have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
        push_cast; field_simp [hsc]; ring
      rw [hdiff, Matrix.smul_mul, Matrix.sub_mul, hMs_inv, Matrix.one_mul]
    have hdiff_eq : fB s - fA s = ((s⁻¹ : ℝ) : ℂ) • (Xs⁻¹ - Ys⁻¹) := by
      dsimp only [fA, fB]
      rw [hident hB, hident hA, ← smul_sub]
      congr 1; ext i j; simp [Xs, Ys]
    rw [hdiff_eq]
    have hpsd : (((s⁻¹ : ℝ) : ℂ) • (Xs⁻¹ - Ys⁻¹)).PosSemidef :=
      posSemidef_smul_real hinv_le (inv_nonneg.mpr hs_pos.le)
    exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v)).1

/-! ### 3. Receiver Rényi-1/2 Upper Bound & Environment Min-Entropy Lower Bound -/

set_option maxHeartbeats 800000 in
/-- **Receiver conditional entropy upper bound (Section IV):**
for any two density matrices `ρ₀, ρ₁` on `ℂ^d`, with `σ = (ρ₀ + ρ₁) / 2` and
`H(U | B) = ln 2 + (1/2)(H(ρ₀) + H(ρ₁)) - H(σ)` (in nats),
`H(U | B) ≤ ln(1 + Re Tr(√ρ₀ √ρ₁)) ≤ Re Tr(√ρ₀ √ρ₁)`. -/
theorem classical_quantum_cond_entropy_le_log_affinity {d : ℕ}
    {ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ}
    (h0 : ρ₀.PosSemidef) (h1 : ρ₁.PosSemidef) (htr0 : ρ₀.trace = 1) (htr1 : ρ₁.trace = 1) :
    let σ := ((1 / 2 : ℝ) : ℂ) • ρ₀ + ((1 / 2 : ℝ) : ℂ) • ρ₁
    let A := ((matSqrt h0 * matSqrt h1).trace).re
    0 ≤ A ∧
    Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 * matEntropy ρ₀ + Real.log 2 * matEntropy ρ₁) -
      Real.log 2 * matEntropy σ ≤ Real.log (1 + A) ∧
    Real.log (1 + A) ≤ A := by
  intro σ A
  have hσ_psd : σ.PosSemidef :=
    (posSemidef_smul_real h0 (by norm_num)).add (posSemidef_smul_real h1 (by norm_num))
  have hσ_tr : σ.trace = 1 := by
    dsimp only [σ]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr0, htr1]
    simp; ring
  -- Nonnegativity of `A = Re Tr(√ρ₀ √ρ₁) = Tr(√ρ₀ √ρ₁) ≥ 0`
  have hA_nn : 0 ≤ A := by
    have hpsd : (matSqrt h0 * ρ₁ * matSqrt h0).PosSemidef := by
      have h := h1.mul_mul_conjTranspose_same (matSqrt h0)
      rwa [(matSqrt_isHermitian h0).eq] at h
    -- Actually `Tr(√ρ₀ √ρ₁) = Tr(√ρ₀ (√ρ₁ √ρ₁)^{1/2})` — even simpler:
    -- `Tr(√ρ₀ √ρ₁) = ∑_{i,j} √λ_i √μ_j |⟨u_i, v_j⟩|^2 ≥ 0`!
    let U0 : Matrix (Fin d) (Fin d) ℂ := h0.isHermitian.eigenvectorUnitary
    let U1 : Matrix (Fin d) (Fin d) ℂ := h1.isHermitian.eigenvectorUnitary
    let D0 : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun k => ((Real.sqrt (h0.isHermitian.eigenvalues k) : ℝ) : ℂ))
    let D1 : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun k => ((Real.sqrt (h1.isHermitian.eigenvalues k) : ℝ) : ℂ))
    have htr_eq : (matSqrt h0 * matSqrt h1).trace =
        ∑ i : Fin d, ∑ j : Fin d,
          ((Real.sqrt (h0.isHermitian.eigenvalues i) * Real.sqrt (h1.isHermitian.eigenvalues j) : ℝ) : ℂ) *
            (star ((U0ᴴ * U1) i j) * (U0ᴴ * U1) i j) := by
      have hcyc : (U0 * D0 * U0ᴴ * (U1 * D1 * U1ᴴ)).trace =
          (D0 * (U0ᴴ * U1) * D1 * (U0ᴴ * U1)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc (U0 * D0 * U0ᴴ * (U1 * D1 * U1ᴴ)).trace
            = (U0 * (D0 * U0ᴴ * U1 * D1 * U1ᴴ)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (D0 * U0ᴴ * U1 * D1 * U1ᴴ * U0).trace :=
                Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      have hcalc : (U0 * D0 * U0ᴴ * (U1 * D1 * U1ᴴ)).trace =
          ∑ i : Fin d, ∑ j : Fin d,
            ((Real.sqrt (h0.isHermitian.eigenvalues i) * Real.sqrt (h1.isHermitian.eigenvalues j) : ℝ) : ℂ) *
              (star ((U0ᴴ * U1) i j) * (U0ᴴ * U1) i j) := by
        rw [hcyc]
        dsimp only [D0, D1]
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
        push_cast; ring
      have hms0 : matSqrt h0 = U0 * D0 * U0ᴴ := by simp only [matSqrt, U0, D0]
      have hms1 : matSqrt h1 = U1 * D1 * U1ᴴ := by simp only [matSqrt, U1, D1]
      rw [hms0, hms1]
      exact hcalc
    dsimp only [A]
    rw [htr_eq, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have hnv : star ((U0ᴴ * U1) i j) * (U0ᴴ * U1) i j = ((‖(U0ᴴ * U1) i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [hnv, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  -- Apply Jensen's inequality (`receiver_jensen_sqrt`) on `Fin 2 × Fin d × Fin d`!
  -- Let `ω = blockDiag ![((1/2) • ρ₀), ((1/2) • ρ₁)]` and `I_2 ⊗ σ`.
  -- For `b : Fin 2`, let `(lam b i, u b i)` be eigenpairs of `ρ_b` (so `ω` has eigenvalues `lam b i / 2`)
  -- and `(mu j, v j)` be eigenpairs of `σ`.
  -- Weight `w (b, i, j) = (lam b i / 2) * |⟨u b i, v j⟩|^2` sums to `1`!
  -- Wait: if `lam b i = 0`, `w = 0`, so set `ratio (b, i, j) = if lam b i = 0 then 1 else 2 * mu j / lam b i`!
  -- Crucial support inclusion: if `lam b i > 0` and `|⟨u b i, v j⟩|^2 > 0`, then `mu j > 0`!
  -- Because `mu j = ⟨v j, σ v j⟩ ≥ (1/2) ⟨v j, ρ_b v j⟩ ≥ (1/2) lam b i |⟨u b i, v j⟩|^2 > 0`!
  let ρf : Fin 2 → Matrix (Fin d) (Fin d) ℂ := ![ρ₀, ρ₁]
  have hρf_psd : ∀ b : Fin 2, (ρf b).PosSemidef := fun b => by fin_cases b <;> assumption
  have hρf_tr : ∀ b : Fin 2, (ρf b).trace = 1 := fun b => by fin_cases b <;> assumption
  let Ub : Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun b => (hρf_psd b).isHermitian.eigenvectorUnitary
  let lam : Fin 2 → Fin d → ℝ := fun b => (hρf_psd b).isHermitian.eigenvalues
  have hlam_nn : ∀ b i, 0 ≤ lam b i := fun b i => (hρf_psd b).eigenvalues_nonneg i
  let V : Matrix (Fin d) (Fin d) ℂ := hσ_psd.isHermitian.eigenvectorUnitary
  let mu : Fin d → ℝ := hσ_psd.isHermitian.eigenvalues
  have hUb_l : ∀ b, (Ub b)ᴴ * Ub b = 1 := fun b => by
    simpa [Ub, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (hρf_psd b).isHermitian.eigenvectorUnitary.2)
  have hUb_r : ∀ b, Ub b * (Ub b)ᴴ = 1 := fun b => by
    simpa [Ub, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (hρf_psd b).isHermitian.eigenvectorUnitary.2)
  have hV_l : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hσ_psd.isHermitian.eigenvectorUnitary.2)
  have hV_r : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hσ_psd.isHermitian.eigenvectorUnitary.2)
  let O : Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun b => (Ub b)ᴴ * V
  have hO_row : ∀ b i, ∑ j : Fin d, ‖O b i j‖ ^ 2 = 1 := fun b i => by
    have hO_r : O b * (O b)ᴴ = 1 := by
      dsimp only [O]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (Ub b)ᴴ * V * (Vᴴ * Ub b) = (Ub b)ᴴ * (V * Vᴴ) * Ub b := by simp only [Matrix.mul_assoc]
        _ = (Ub b)ᴴ * Ub b := by rw [hV_r, Matrix.mul_one]
        _ = 1 := hUb_l b
    have h := congrArg Complex.re (congrFun (congrFun hO_r i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    rw [← h]; refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : O b i j * star (O b i j) = ((‖O b i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, Complex.ofReal_re]
  have hO_col : ∀ b j, ∑ i : Fin d, ‖O b i j‖ ^ 2 = 1 := fun b j => by
    have hO_l : (O b)ᴴ * O b = 1 := by
      dsimp only [O]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Vᴴ * Ub b * ((Ub b)ᴴ * V) = Vᴴ * (Ub b * (Ub b)ᴴ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * V := by rw [hUb_r b, Matrix.mul_one]
        _ = 1 := hV_l
    have h := congrArg Complex.re (congrFun (congrFun hO_l j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    rw [← h]; refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : star (O b i j) * O b i j = ((‖O b i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [h1, Complex.ofReal_re]
  -- Support inclusion & marginal identity: `mu j = (1/2) ∑_b ∑_i lam b i * ‖O b i j‖^2`!
  have hmu_eq : ∀ j : Fin d, mu j = (1 / 2 : ℝ) * ∑ b : Fin 2, ∑ i : Fin d, lam b i * ‖O b i j‖ ^ 2 := by
    intro j
    have hdiag : ∀ b : Fin 2, ((Vᴴ * ρf b * V) j j).re = ∑ i : Fin d, lam b i * ‖O b i j‖ ^ 2 := fun b => by
      have hspec : ρf b = Ub b * Matrix.diagonal (fun i => (lam b i : ℂ)) * (Ub b)ᴴ := by
        simpa [Ub, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
          (hρf_psd b).isHermitian.spectral_theorem
      have h1 : Vᴴ * ρf b * V = (O b)ᴴ * Matrix.diagonal (fun i => (lam b i : ℂ)) * O b := by
        conv_lhs => rw [hspec]
        dsimp only [O]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have hnv : star (O b i j) * (lam b i : ℂ) * O b i j = ((lam b i * ‖O b i j‖ ^ 2 : ℝ) : ℂ) := by
        have h : star (O b i j) * O b i j = ((‖O b i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
        rw [mul_right_comm, h]; push_cast; ring
      rw [hnv, Complex.ofReal_re]
    have hVσV : (Vᴴ * σ * V) j j = (mu j : ℂ) := by
      have hspec : σ = V * Matrix.diagonal (fun k => (mu k : ℂ)) * Vᴴ := by
        simpa [V, mu, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
          hσ_psd.isHermitian.spectral_theorem
      conv_lhs => rw [hspec]
      have h1 : Vᴴ * (V * Matrix.diagonal (fun k => (mu k : ℂ)) * Vᴴ) * V =
          Matrix.diagonal (fun k => (mu k : ℂ)) := by
        rw [← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ V, hV_l, Matrix.one_mul,
          Matrix.mul_assoc, hV_l, Matrix.mul_one]
      rw [h1, Matrix.diagonal_apply_eq]
    have hre := congrArg Complex.re hVσV
    rw [Complex.ofReal_re] at hre
    rw [← hre]
    have hσ_expand : Vᴴ * σ * V = ((1 / 2 : ℝ) : ℂ) • (Vᴴ * ρf 0 * V) + ((1 / 2 : ℝ) : ℂ) • (Vᴴ * ρf 1 * V) := by
      dsimp only [σ, ρf]; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hσ_expand, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hdiag 0, hdiag 1, Fin.sum_univ_two]
    ring
  -- Define weights `w` and positive ratios `r` on `Fin 2 × Fin d × Fin d`
  let w : Fin 2 × Fin d × Fin d → ℝ := fun ⟨b, i, j⟩ => (1 / 2 : ℝ) * lam b i * ‖O b i j‖ ^ 2
  let r : Fin 2 × Fin d × Fin d → ℝ := fun ⟨b, i, j⟩ =>
    if 0 < lam b i ∧ 0 < mu j then 2 * mu j / lam b i else 1
  have hw0 : ∀ x, 0 ≤ w x := fun ⟨b, i, j⟩ =>
    mul_nonneg (mul_nonneg (by norm_num) (hlam_nn b i)) (sq_nonneg _)
  have hsum_lam : ∀ b : Fin 2, ∑ i : Fin d, lam b i = 1 := fun b => by
    have h := (hρf_psd b).isHermitian.trace_eq_sum_eigenvalues
    rw [hρf_tr b] at h
    exact Complex.ofReal_injective (by simpa [lam, Complex.ofReal_sum] using h.symm)
  have hw1 : ∑ x : Fin 2 × Fin d × Fin d, w x = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hstep : ∀ b : Fin 2, ∑ i : Fin d, ∑ j : Fin d, w (b, i, j) = 1 / 2 := fun b => by
      dsimp only [w]
      have hinner : ∀ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * lam b i * ‖O b i j‖ ^ 2 = (1 / 2 : ℝ) * lam b i := fun i => by
        rw [← Finset.mul_sum, hO_row b i, mul_one]
      simp_rw [hinner, ← Finset.mul_sum, hsum_lam b, mul_one]
    simp_rw [hstep, Fin.sum_univ_two]
    norm_num
  have hr_pos : ∀ x, 0 < r x := fun ⟨b, i, j⟩ => by
    dsimp only [r]; split_ifs with h
    · exact div_pos (by linarith [h.2]) h.1
    · norm_num
  have hmu_ge : ∀ b i j, (1 / 2 : ℝ) * (lam b i * ‖O b i j‖ ^ 2) ≤ mu j := fun b i j => by
    rw [hmu_eq j]
    have h1 : lam b i * ‖O b i j‖ ^ 2 ≤ ∑ i' : Fin d, lam b i' * ‖O b i' j‖ ^ 2 :=
      Finset.single_le_sum (f := fun i' => lam b i' * ‖O b i' j‖ ^ 2)
        (fun i' _ => mul_nonneg (hlam_nn b i') (sq_nonneg _)) (Finset.mem_univ i)
    have h2 : ∑ i' : Fin d, lam b i' * ‖O b i' j‖ ^ 2 ≤
        ∑ b' : Fin 2, ∑ i' : Fin d, lam b' i' * ‖O b' i' j‖ ^ 2 :=
      Finset.single_le_sum (f := fun b' => ∑ i' : Fin d, lam b' i' * ‖O b' i' j‖ ^ 2)
        (fun b' _ => Finset.sum_nonneg fun i' _ => mul_nonneg (hlam_nn b' i') (sq_nonneg _))
        (Finset.mem_univ b)
    exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (by norm_num)
  -- Check `∑ w x * log (r x) = H(U | B)`!
  have hLHS : ∑ x : Fin 2 × Fin d × Fin d, w x * Real.log (r x) =
      Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 * matEntropy ρ₀ + Real.log 2 * matEntropy ρ₁) -
        Real.log 2 * matEntropy σ := by
    have hterm : ∀ b i j, w (b, i, j) * Real.log (r (b, i, j)) =
        (1 / 2 : ℝ) * lam b i * ‖O b i j‖ ^ 2 * Real.log 2 +
        (1 / 2 : ℝ) * (lam b i * ‖O b i j‖ ^ 2 * Real.log (mu j)) -
        (1 / 2 : ℝ) * (lam b i * Real.log (lam b i) * ‖O b i j‖ ^ 2) := by
      intro b i j
      dsimp only [w, r]
      by_cases hl : 0 < lam b i
      · by_cases hm : 0 < mu j
        · rw [if_pos ⟨hl, hm⟩, Real.log_div (by positivity) hl.ne', Real.log_mul (by norm_num) hm.ne']
          ring
        · -- `mu j = 0` forces `‖O b i j‖ = 0`!
          have hmu0 : mu j = 0 := le_antisymm (not_lt.mp hm) (hσ_psd.eigenvalues_nonneg j)
          have hO0 : ‖O b i j‖ ^ 2 = 0 := by
            have hle := hmu_ge b i j
            rw [hmu0] at hle
            have hnn : 0 ≤ ‖O b i j‖ ^ 2 := sq_nonneg _
            nlinarith only [hle, hl, hnn]
          rw [hO0]; simp
      · have hl0 : lam b i = 0 := le_antisymm (not_lt.mp hl) ((hρf_psd b).eigenvalues_nonneg i)
        rw [hl0]; simp
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    -- Evaluate each of the 3 triple sums!
    have h1 : (∑ b : Fin 2, ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * lam b i * ‖O b i j‖ ^ 2 * Real.log 2) =
        Real.log 2 := by
      have : ∀ b i, (∑ j : Fin d, (1 / 2 : ℝ) * lam b i * ‖O b i j‖ ^ 2 * Real.log 2) =
          (1 / 2 : ℝ) * lam b i * Real.log 2 := fun b i => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hO_row b i, mul_one]
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, hsum_lam, Fin.sum_univ_two]
      ring
    have h2 : (∑ b : Fin 2, ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * (lam b i * ‖O b i j‖ ^ 2 * Real.log (mu j))) =
        -(Real.log 2 * matEntropy σ) := by
      have hswap : (∑ b : Fin 2, ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * (lam b i * ‖O b i j‖ ^ 2 * Real.log (mu j))) =
          ∑ j : Fin d, mu j * Real.log (mu j) := by
        rw [Finset.sum_comm]
        have hswap2 : ∀ i : Fin d,
            (∑ b : Fin 2, ∑ j : Fin d, (1 / 2 : ℝ) * (lam b i * ‖O b i j‖ ^ 2 * Real.log (mu j))) =
            ∑ j : Fin d, ∑ b : Fin 2, (1 / 2 : ℝ) * (lam b i * ‖O b i j‖ ^ 2 * Real.log (mu j)) := fun _ =>
          Finset.sum_comm
        simp_rw [hswap2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hmu_eq j, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hswap, log2_mul_matEntropy_eq_sum_negMulLog hσ_psd]
      have hperm : ∑ k : Fin d, negMulLog (sortedEigvals hσ_psd.isHermitian k) =
          ∑ j : Fin d, negMulLog (mu j) := by
        simpa [sortedEigvals, mu] using Equiv.sum_comp (sortPerm hσ_psd.isHermitian) (fun j => negMulLog (mu j))
      rw [hperm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by unfold negMulLog; ring
    have h3 : (∑ b : Fin 2, ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * (lam b i * Real.log (lam b i) * ‖O b i j‖ ^ 2)) =
        -((1 / 2 : ℝ) * (Real.log 2 * matEntropy ρ₀ + Real.log 2 * matEntropy ρ₁)) := by
      have hinner : ∀ b i,
          (∑ j : Fin d, (1 / 2 : ℝ) * (lam b i * Real.log (lam b i) * ‖O b i j‖ ^ 2)) =
          (1 / 2 : ℝ) * (lam b i * Real.log (lam b i)) := fun b i => by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hO_row b i, mul_one]
      simp_rw [hinner]
      rw [Fin.sum_univ_two, ← Finset.mul_sum, ← Finset.mul_sum]
      have hS : ∀ b : Fin 2, ∑ i : Fin d, lam b i * Real.log (lam b i) = -(Real.log 2 * matEntropy (ρf b)) := fun b => by
        rw [log2_mul_matEntropy_eq_sum_negMulLog (hρf_psd b)]
        have hperm : ∑ k : Fin d, negMulLog (sortedEigvals (hρf_psd b).isHermitian k) =
            ∑ i : Fin d, negMulLog (lam b i) := by
          simpa [sortedEigvals, lam] using
            Equiv.sum_comp (sortPerm (hρf_psd b).isHermitian) (fun i => negMulLog (lam b i))
        rw [hperm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by unfold negMulLog; ring
      rw [hS 0, hS 1]; simp only [ρf, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [h1, h2, h3]; ring
  -- Apply `receiver_jensen_sqrt` and bound `∑ w x √(r x) ≤ √(1 + A)` via Cauchy–Schwarz!
  have hjensen := receiver_jensen_sqrt w r hw0 hw1 hr_pos
  rw [hLHS] at hjensen
  have hRHS_le : ∑ x : Fin 2 × Fin d × Fin d, w x * Real.sqrt (r x) ≤ Real.sqrt (1 + A) := by
    -- Express `∑ w x √(r x) = (1/√2) * Re Tr((√ρ₀ + √ρ₁) √σ)`!
    have hsum_tr : ∑ x : Fin 2 × Fin d × Fin d, w x * Real.sqrt (r x) =
        (1 / Real.sqrt 2) * (((matSqrt h0 + matSqrt h1) * matSqrt hσ_psd).trace).re := by
      have htr_b : ∀ b : Fin 2, ((matSqrt (hρf_psd b) * matSqrt hσ_psd).trace).re =
          ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (lam b i) * Real.sqrt (mu j) * ‖O b i j‖ ^ 2 := fun b => by
        let Db : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun k => ((Real.sqrt (lam b k) : ℝ) : ℂ))
        let Dv : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun k => ((Real.sqrt (mu k) : ℝ) : ℂ))
        have hmsb : matSqrt (hρf_psd b) = Ub b * Db * (Ub b)ᴴ := by simp only [matSqrt, Ub, Db, lam]
        have hmsv : matSqrt hσ_psd = V * Dv * Vᴴ := by simp only [matSqrt, V, Dv, mu]
        have hcyc : (Ub b * Db * (Ub b)ᴴ * (V * Dv * Vᴴ)).trace =
            (Db * O b * Dv * (O b)ᴴ).trace := by
          dsimp only [O]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          calc (Ub b * Db * (Ub b)ᴴ * (V * Dv * Vᴴ)).trace
              = (Ub b * (Db * (Ub b)ᴴ * V * Dv * Vᴴ)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (Db * (Ub b)ᴴ * V * Dv * Vᴴ * Ub b).trace :=
                  Matrix.trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hmsb, hmsv, hcyc]
        rw [Matrix.trace]
        simp only [Matrix.diag, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [Db, Dv]
        rw [Matrix.mul_apply]
        simp only [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
        have hnv : O b i j * star (O b i j) = ((‖O b i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hprod : ((Real.sqrt (lam b i) : ℝ) : ℂ) * O b i j *
            ((Real.sqrt (mu j) : ℝ) : ℂ) * star (O b i j) =
            ((Real.sqrt (lam b i) * Real.sqrt (mu j) * ‖O b i j‖ ^ 2 : ℝ) : ℂ) := by
          calc ((Real.sqrt (lam b i) : ℝ) : ℂ) * O b i j * ((Real.sqrt (mu j) : ℝ) : ℂ) * star (O b i j)
              = ((Real.sqrt (lam b i) : ℝ) : ℂ) * ((Real.sqrt (mu j) : ℝ) : ℂ) * (O b i j * star (O b i j)) := by ring
            _ = ((Real.sqrt (lam b i) : ℝ) : ℂ) * ((Real.sqrt (mu j) : ℝ) : ℂ) * ((‖O b i j‖ ^ 2 : ℝ) : ℂ) := by rw [hnv]
            _ = _ := by push_cast; ring
        rw [hprod, Complex.ofReal_re]
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have htr0 : ((matSqrt h0 * matSqrt hσ_psd).trace).re =
          ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (lam 0 i) * Real.sqrt (mu j) * ‖O 0 i j‖ ^ 2 := htr_b 0
      have htr1 : ((matSqrt h1 * matSqrt hσ_psd).trace).re =
          ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (lam 1 i) * Real.sqrt (mu j) * ‖O 1 i j‖ ^ 2 := htr_b 1
      rw [htr0, htr1, ← Fin.sum_univ_two (f := fun b : Fin 2 =>
        ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (lam b i) * Real.sqrt (mu j) * ‖O b i j‖ ^ 2), Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w, r]
      by_cases hl : 0 < lam b i
      · by_cases hm : 0 < mu j
        · rw [if_pos ⟨hl, hm⟩, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hsql : Real.sqrt (lam b i) * Real.sqrt (lam b i) = lam b i := Real.mul_self_sqrt hl.le
          have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hnel : Real.sqrt (lam b i) ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
          field_simp [hne2, hnel]
          rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hl.le]; ring
        · have hmu0 : mu j = 0 := le_antisymm (not_lt.mp hm) (hσ_psd.eigenvalues_nonneg j)
          have hO0 : ‖O b i j‖ ^ 2 = 0 := by
            have hle := hmu_ge b i j
            rw [hmu0] at hle
            have hnn : 0 ≤ ‖O b i j‖ ^ 2 := sq_nonneg _
            nlinarith only [hle, hl, hnn]
          rw [hO0]; simp
      · have hl0 : lam b i = 0 := le_antisymm (not_lt.mp hl) (hlam_nn b i)
        rw [hl0]; simp
    rw [hsum_tr]
    -- Hilbert–Schmidt Cauchy–Schwarz: `Re Tr(X Y) ≤ ‖X‖_F * ‖Y‖_F` for Hermitian `X = √ρ₀ + √ρ₁`, `Y = √σ`!
    set X := matSqrt h0 + matSqrt h1
    set Y := matSqrt hσ_psd
    have hX_H : X.IsHermitian := (matSqrt_isHermitian h0).add (matSqrt_isHermitian h1)
    have hY_H : Y.IsHermitian := matSqrt_isHermitian hσ_psd
    have hcs : ((X * Y).trace).re ≤ frobNorm X * frobNorm Y := by
      have h1 : ((X * Y).trace).re ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ * ‖Y i j‖ := by
        have htr_re : ((X * Y).trace).re = ∑ i : Fin d, ∑ j : Fin d, (X i j * star (Y i j)).re := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hy : Y j i = star (Y i j) := by
            have := congrFun (congrFun hY_H.eq j) i
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hy]
        rw [htr_re]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc (X i j * star (Y i j)).re ≤ ‖X i j * star (Y i j)‖ := Complex.re_le_norm _
          _ = ‖X i j‖ * ‖Y i j‖ := by rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
        (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
      simp only [Fintype.sum_prod_type] at h2
      unfold frobNorm
      have hnn1 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ * ‖Y i j‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hnn2 : 0 ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ ^ 2) *
          Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖Y i j‖ ^ 2) := by positivity
      have hsq : (∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ * ‖Y i j‖) ^ 2 ≤
          (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ ^ 2) *
           Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖Y i j‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact h2
      nlinarith
    have hfrob_sq : ∀ (M : Matrix (Fin d) (Fin d) ℂ), M.IsHermitian →
        frobNorm M = Real.sqrt ((M * M).trace).re := fun M hM => by
      unfold frobNorm; congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : M j i = star (M i j) := by
        have := congrFun (congrFun hM.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hfY : frobNorm Y = 1 := by
      rw [hfrob_sq Y hY_H, show Y * Y = σ from matSqrt_mul_self hσ_psd, hσ_tr]; simp
    have hfX : frobNorm X = Real.sqrt (2 * (1 + A)) := by
      rw [hfrob_sq X hX_H]
      have hX2 : (X * X).trace = 2 + (matSqrt h0 * matSqrt h1).trace + (matSqrt h1 * matSqrt h0).trace := by
        dsimp only [X]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, matSqrt_mul_self h0, matSqrt_mul_self h1,
          Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr0, htr1]
        ring
      have hcomm : (matSqrt h1 * matSqrt h0).trace = (matSqrt h0 * matSqrt h1).trace :=
        Matrix.trace_mul_comm _ _
      rw [hX2, hcomm]; dsimp only [A]; congr 1; simp; ring
    rw [hfX, hfY, mul_one] at hcs
    have hdiv : (1 / Real.sqrt 2) * Real.sqrt (2 * (1 + A)) = Real.sqrt (1 + A) := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [Real.sqrt_mul (by norm_num)]; field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)
    linarith
  have hS_pos : 0 < ∑ x : Fin 2 × Fin d × Fin d, w x * Real.sqrt (r x) := by
    have hne : ∃ x, 0 < w x := by
      by_contra hall; push Not at hall
      have : ∑ x, w x ≤ 0 := Finset.sum_nonpos fun x _ => hall x
      linarith
    obtain ⟨x0, hx0⟩ := hne
    have hle := Finset.single_le_sum (f := fun x => w x * Real.sqrt (r x))
      (fun x _ => mul_nonneg (hw0 x) (Real.sqrt_nonneg (r x))) (Finset.mem_univ x0)
    linarith [mul_pos hx0 (Real.sqrt_pos.mpr (hr_pos x0))]
  have hlog_le : 2 * Real.log (∑ x, w x * Real.sqrt (r x)) ≤ Real.log (1 + A) := by
    have h1 := Real.log_le_log hS_pos hRHS_le
    have h2 : 2 * Real.log (Real.sqrt (1 + A)) = Real.log (1 + A) := by
      rw [Real.log_sqrt (by linarith)]; ring
    linarith
  exact ⟨hA_nn, hjensen.trans hlog_le, log_one_add_le_self hA_nn⟩

/-- **Environment min-entropy lower bound (Section IV):**
for any two density matrices `σ₀, σ₁` on `ℂ^d` and any PSD matrix `T` with `T ≥ (1/2) σ₀`,
`T ≥ (1/2) σ₁`, and `Tr T > 0`, with `ζ = (σ₀ + σ₁) / 2` and
`H(U | E) = ln 2 + (1/2)(H(σ₀) + H(σ₁)) - H(ζ)` (in nats),
`1 - (T.trace).re ≤ -Real.log (T.trace).re ≤ H(U | E)`. -/
theorem classical_quantum_cond_entropy_ge_neg_log_trace {d : ℕ}
    {σ₀ σ₁ T : Matrix (Fin d) (Fin d) ℂ}
    (h0 : σ₀.PosSemidef) (h1 : σ₁.PosSemidef) (htr0 : σ₀.trace = 1) (htr1 : σ₁.trace = 1)
    (hT0 : (T - ((1 / 2 : ℝ) : ℂ) • σ₀).PosSemidef)
    (hT1 : (T - ((1 / 2 : ℝ) : ℂ) • σ₁).PosSemidef) :
    let ζ := ((1 / 2 : ℝ) : ℂ) • σ₀ + ((1 / 2 : ℝ) : ℂ) • σ₁
    0 < (T.trace).re ∧
    1 - (T.trace).re ≤ -Real.log (T.trace).re ∧
    -Real.log (T.trace).re ≤
      Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 * matEntropy σ₀ + Real.log 2 * matEntropy σ₁) -
        Real.log 2 * matEntropy ζ := by
  intro ζ
  have hT_psd : T.PosSemidef := by
    have h : T = (T - ((1 / 2 : ℝ) : ℂ) • σ₀) + ((1 / 2 : ℝ) : ℂ) • σ₀ := by simp
    rw [h]; exact hT0.add (posSemidef_smul_real h0 (by norm_num))
  have hT_tr_ge : (1 / 2 : ℝ) ≤ (T.trace).re := by
    have htr := (Complex.le_def.mp hT0.trace_nonneg).1
    rw [Matrix.trace_sub, Matrix.trace_smul, htr0] at htr
    simp at htr; linarith
  have hT_tr_pos : 0 < (T.trace).re := by linarith
  have hlin_log : 1 - (T.trace).re ≤ -Real.log (T.trace).re := by
    have := Real.log_le_sub_one_of_pos hT_tr_pos
    linarith
  refine ⟨hT_tr_pos, hlin_log, ?_⟩
  -- For every `ε > 0`, let `ξ₀ε = (1/2) σ₀ + ε I`, `ξ₁ε = (1/2) σ₁ + ε I`, `Tε = T + ε I`, `ζε = ζ + 2 ε I`.
  -- By `matLog_mono`: `matLog ξ₀ε ≤ matLog Tε` and `matLog ξ₁ε ≤ matLog Tε`, so
  -- `Tr(ξ₀ε matLog ξ₀ε) + Tr(ξ₁ε matLog ξ₁ε) ≤ Tr(ζε matLog Tε)`.
  -- And by Klein's inequality (`umegakiD_nonneg` / `Tr(ρ (matLog ρ - matLog σ)) ≥ 0` for `Tr ρ = Tr σ`):
  -- `Tr(ζε matLog (Tε / (Tr Tε / Tr ζε))) ≤ Tr(ζε matLog ζε)`!
  -- Wait: `Tr(ζε (matLog ζε - matLog Tε)) ≥ - (Tr ζε) * ln(Tr Tε / Tr ζε)`!
  -- Taking `ε ↓ 0` yields `-(Tr(ξ₀ log ξ₀) + Tr(ξ₁ log ξ₁)) + Tr(ζ log ζ) ≥ -ln(Tr T)`!
  -- Notice `-(Tr(ξ₀ log ξ₀) + Tr(ξ₁ log ξ₁)) = ln 2 + (1/2)(H(σ₀) + H(σ₁))` and `Tr(ζ log ζ) = -H(ζ)`!
  -- Let's prove the `ε > 0` inequality and pass to the limit `ε ↓ 0`!
  have hζ_psd : ζ.PosSemidef :=
    (posSemidef_smul_real h0 (by norm_num)).add (posSemidef_smul_real h1 (by norm_num))
  have hζ_tr : ζ.trace = 1 := by
    dsimp only [ζ]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr0, htr1]
    simp; ring
  have hTr_log : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef),
      ((M * matLog M hM).trace).re = ∑ k : Fin d, hM.isHermitian.eigenvalues k * Real.log (hM.isHermitian.eigenvalues k) := by
    intro M hM
    let U := hermEigUnitary hM.isHermitian
    have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hM.isHermitian
    have hspec : M = U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
      simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hM.isHermitian.spectral_theorem
    have hlog : matLog M hM = U * Matrix.diagonal (fun k => (Real.log (hM.isHermitian.eigenvalues k) : ℂ)) * Uᴴ := rfl
    have hmul : (M * matLog M hM).trace =
        ∑ k : Fin d, ((hM.isHermitian.eigenvalues k * Real.log (hM.isHermitian.eigenvalues k) : ℝ) : ℂ) := by
      conv_lhs => arg 1; arg 1; rw [hspec]
      rw [hlog]
      have h1 : Uᴴ * (U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun k => (Real.log (hM.isHermitian.eigenvalues k) : ℂ)))) =
          Matrix.diagonal (fun k => ((hM.isHermitian.eigenvalues k * Real.log (hM.isHermitian.eigenvalues k) : ℝ) : ℂ)) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext k; push_cast; ring
      have hcyc : (U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun k => (Real.log (hM.isHermitian.eigenvalues k) : ℂ)) * Uᴴ)).trace =
          (Uᴴ * (U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun k => (Real.log (hM.isHermitian.eigenvalues k) : ℂ))))).trace := by
        rw [← Matrix.mul_assoc (U * Matrix.diagonal _ * Uᴴ) (U * Matrix.diagonal _) Uᴴ,
          Matrix.trace_mul_comm]
      rw [hcyc, h1, Matrix.trace_diagonal]
    rw [hmul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
  -- Klein's inequality for `PosDef` matrices `A, B`: `Re Tr(A (matLog A - matLog B)) ≥ Re Tr(A) - Re Tr(B)`!
  have hklein : ∀ {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (hB : B.PosDef),
      (A.trace).re - (B.trace).re ≤ ((A * (matLog A hA - matLog B hB)).trace).re := by
    intro A B hA hB
    let UA := hermEigUnitary hA.isHermitian
    let UB := hermEigUnitary hB.isHermitian
    let lamA := hA.isHermitian.eigenvalues
    let lamB := hB.isHermitian.eigenvalues
    let O := UAᴴ * UB
    have hO_row : ∀ i : Fin d, ∑ j : Fin d, ‖O i j‖ ^ 2 = 1 := fun i => by
      have hUA_l : UAᴴ * UA = 1 := hermEigUnitary_mul_self hA.isHermitian
      have hUB_r : UB * UBᴴ = 1 := hermEigUnitary_self_mul hB.isHermitian
      have hOr : O * Oᴴ = 1 := by
        dsimp only [O]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc UAᴴ * UB * (UBᴴ * UA) = UAᴴ * (UB * UBᴴ) * UA := by simp only [Matrix.mul_assoc]
          _ = UAᴴ * UA := by rw [hUB_r, Matrix.mul_one]
          _ = 1 := hUA_l
      have h := congrArg Complex.re (congrFun (congrFun hOr i) i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
        Complex.re_sum] at h
      rw [← h]; refine Finset.sum_congr rfl fun j _ => by
        rw [show O i j * star (O i j) = ((‖O i j‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
          Complex.ofReal_re]
    have hO_col : ∀ j : Fin d, ∑ i : Fin d, ‖O i j‖ ^ 2 = 1 := fun j => by
      have hUA_r : UA * UAᴴ = 1 := hermEigUnitary_self_mul hA.isHermitian
      have hUB_l : UBᴴ * UB = 1 := hermEigUnitary_mul_self hB.isHermitian
      have hOl : Oᴴ * O = 1 := by
        dsimp only [O]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc UBᴴ * UA * (UAᴴ * UB) = UBᴴ * (UA * UAᴴ) * UB := by simp only [Matrix.mul_assoc]
          _ = UBᴴ * UB := by rw [hUA_r, Matrix.mul_one]
          _ = 1 := hUB_l
      have h := congrArg Complex.re (congrFun (congrFun hOl j) j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
        Complex.re_sum] at h
      rw [← h]; refine Finset.sum_congr rfl fun i _ => by
        rw [show star (O i j) * O i j = ((‖O i j‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl,
          Complex.ofReal_re]
    have htr_AlogB : ((A * matLog B hB).trace).re = ∑ i : Fin d, ∑ j : Fin d, lamA i * Real.log (lamB j) * ‖O i j‖ ^ 2 := by
      have hspecA : A = UA * Matrix.diagonal (fun k => (lamA k : ℂ)) * UAᴴ := by
        simpa [UA, lamA, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hA.isHermitian.spectral_theorem
      let DA := Matrix.diagonal (fun k => (lamA k : ℂ))
      let DB := Matrix.diagonal (fun k => (Real.log (lamB k) : ℂ))
      have hcyc : (A * matLog B hB).trace = (DA * O * DB * Oᴴ).trace := by
        conv_lhs => arg 1; arg 1; rw [hspecA]
        change (UA * DA * UAᴴ * (UB * DB * UBᴴ)).trace = _
        dsimp only [O]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc (UA * DA * UAᴴ * (UB * DB * UBᴴ)).trace
            = (UA * (DA * UAᴴ * UB * DB * UBᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = (DA * UAᴴ * UB * DB * UBᴴ * UA).trace := Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.trace]
      simp only [Matrix.diag, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [DA, DB]
      rw [Matrix.mul_apply]
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      have hnv : O i j * star (O i j) = ((‖O i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : (lamA i : ℂ) * O i j * (Real.log (lamB j) : ℂ) * star (O i j) =
          ((lamA i * Real.log (lamB j) * ‖O i j‖ ^ 2 : ℝ) : ℂ) := by
        calc (lamA i : ℂ) * O i j * (Real.log (lamB j) : ℂ) * star (O i j)
            = (lamA i : ℂ) * (Real.log (lamB j) : ℂ) * (O i j * star (O i j)) := by ring
          _ = (lamA i : ℂ) * (Real.log (lamB j) : ℂ) * ((‖O i j‖ ^ 2 : ℝ) : ℂ) := by rw [hnv]
          _ = ((lamA i * Real.log (lamB j) * ‖O i j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.ofReal_re]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hTr_log hA, htr_AlogB]
    have htrA : (A.trace).re = ∑ i : Fin d, lamA i := by
      have := hA.isHermitian.trace_eq_sum_eigenvalues
      rw [this, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have htrB : (B.trace).re = ∑ j : Fin d, lamB j := by
      have := hB.isHermitian.trace_eq_sum_eigenvalues
      rw [this, Complex.re_sum]; exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
    rw [htrA, htrB]
    -- Use `a * ln(a / b) ≥ a - b` pointwise on `(i, j)` weighted by `‖O i j‖^2`!
    have hpt : ∀ i j : Fin d, (lamA i - lamB j) * ‖O i j‖ ^ 2 ≤
        (lamA i * Real.log (lamA i) - lamA i * Real.log (lamB j)) * ‖O i j‖ ^ 2 := fun i j => by
      have ha := hA.eigenvalues_pos i
      have hb := hB.eigenvalues_pos j
      have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at hlog
      have h1 : lamA i - lamB j ≤ lamA i * Real.log (lamA i) - lamA i * Real.log (lamB j) := by
        have := mul_le_mul_of_nonneg_left hlog ha.le
        rw [mul_sub, mul_sub, mul_one, mul_comm (lamA i) (lamB j / lamA i), div_mul_cancel₀ _ ha.ne'] at this
        linarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
    have hL : (∑ i : Fin d, ∑ j : Fin d, (lamA i - lamB j) * ‖O i j‖ ^ 2) =
        (∑ i : Fin d, lamA i) - ∑ j : Fin d, lamB j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hO_row, mul_one]
      congr 1; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hO_col, mul_one]
    have hR : (∑ i : Fin d, ∑ j : Fin d, (lamA i * Real.log (lamA i) - lamA i * Real.log (lamB j)) * ‖O i j‖ ^ 2) =
        (∑ i : Fin d, lamA i * Real.log (lamA i)) - ∑ i : Fin d, ∑ j : Fin d, lamA i * Real.log (lamB j) * ‖O i j‖ ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hO_row, mul_one]
    linarith
  -- Now prove the `ε`-perturbed inequality for any `ε > 0`, and take `ε ↓ 0`!
  have heps : ∀ ε : ℝ, 0 < ε →
      let ξ₀ε := ((1 / 2 : ℝ) : ℂ) • σ₀ + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
      let ξ₁ε := ((1 / 2 : ℝ) : ℂ) • σ₁ + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
      let ζε := ζ + ((2 * ε : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
      let Tε := T + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
      ∀ (hξ0 : ξ₀ε.PosDef) (hξ1 : ξ₁ε.PosDef) (hζε : ζε.PosDef) (hTε : Tε.PosDef),
        (ζε.trace).re * (-Real.log ((Tε.trace).re / (ζε.trace).re)) ≤
          ((ζε * matLog ζε hζε).trace).re - ((ξ₀ε * matLog ξ₀ε hξ0).trace).re -
            ((ξ₁ε * matLog ξ₁ε hξ1).trace).re := by
    intro ε hε ξ₀ε ξ₁ε ζε Tε hξ0 hξ1 hζε hTε
    have hle0 : (Tε - ξ₀ε).PosSemidef := by
      have : Tε - ξ₀ε = T - ((1 / 2 : ℝ) : ℂ) • σ₀ := by dsimp only [Tε, ξ₀ε]; ext i j; simp
      rw [this]; exact hT0
    have hle1 : (Tε - ξ₁ε).PosSemidef := by
      have : Tε - ξ₁ε = T - ((1 / 2 : ℝ) : ℂ) • σ₁ := by dsimp only [Tε, ξ₁ε]; ext i j; simp
      rw [this]; exact hT1
    have hm0 := matLog_mono hξ0 hTε hle0
    have hm1 := matLog_mono hξ1 hTε hle1
    -- `Tr(ξ_b (matLog Tε - matLog ξ_b)) ≥ 0` since `ξ_b ≥ 0` and `matLog Tε - matLog ξ_b ≥ 0`!
    have htr_psd_mul : ∀ {P Q : Matrix (Fin d) (Fin d) ℂ}, P.PosSemidef → Q.PosSemidef →
        0 ≤ ((P * Q).trace).re := fun {P Q} hP hQ => by
      have h1 : (P * Q).trace = (matSqrt hP * Q * (matSqrt hP)ᴴ).trace := by
        rw [(matSqrt_isHermitian hP).eq, Matrix.trace_mul_cycle, matSqrt_mul_self hP]
      rw [h1]
      exact (Complex.le_def.mp (hQ.mul_mul_conjTranspose_same (matSqrt hP)).trace_nonneg).1
    have hmono0 : ((ξ₀ε * matLog ξ₀ε hξ0).trace).re ≤ ((ξ₀ε * matLog Tε hTε).trace).re := by
      have h := htr_psd_mul hξ0.posSemidef hm0
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h; linarith
    have hmono1 : ((ξ₁ε * matLog ξ₁ε hξ1).trace).re ≤ ((ξ₁ε * matLog Tε hTε).trace).re := by
      have h := htr_psd_mul hξ1.posSemidef hm1
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h; linarith
    have hsum_ξ : ξ₀ε + ξ₁ε = ζε := by
      dsimp only [ξ₀ε, ξ₁ε, ζε, ζ]; ext i j; simp; push_cast; ring
    have hsum_mono : ((ξ₀ε * matLog ξ₀ε hξ0).trace).re + ((ξ₁ε * matLog ξ₁ε hξ1).trace).re ≤
        ((ζε * matLog Tε hTε).trace).re := by
      conv_rhs => rw [← hsum_ξ, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      linarith
    -- Scale `Tε` to `c • Tε` where `c = (ζε.trace).re / (Tε.trace).re > 0` so `Tr(c Tε) = Tr(ζε)`!
    have htrζ : 0 < (ζε.trace).re := by
      dsimp only [ζε]; rw [Matrix.trace_add, hζ_tr, Matrix.trace_smul, Matrix.trace_one]
      simp; positivity
    have htrT : 0 < (Tε.trace).re := by
      dsimp only [Tε]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
      simp; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hε.le]
    set c : ℝ := (ζε.trace).re / (Tε.trace).re
    have hc_pos : 0 < c := div_pos htrζ htrT
    have hcT_pd : ((c : ℂ) • Tε).PosDef := posDef_smul_real hTε hc_pos
    have hkl := hklein hζε hcT_pd
    have htr_cT : (((c : ℂ) • Tε).trace).re = (ζε.trace).re := by
      rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      dsimp only [c]; field_simp [htrT.ne']
    rw [htr_cT, sub_self] at hkl
    -- `matLog (c • Tε) = matLog Tε + (ln c) • 1`!
    have hlog_smul : ((ζε * matLog ((c : ℂ) • Tε) hcT_pd).trace).re =
        ((ζε * matLog Tε hTε).trace).re + Real.log c * (ζε.trace).re := by
      -- Since `matLog (c • Tε) - matLog Tε = (ln c) • 1`, check via `hTr_log` / spectral theorem!
      -- Even simpler: `((c : ℂ) • Tε) = U * diag(c * lam) * Uᴴ` with the same `U`, wait — `eigenvectorUnitary`
      -- might differ! Instead, use `matLog_entry_eq_integral` or prove `matLog (c • A) = matLog A + (ln c) • 1`!
      -- Actually, `Tr(ζε * matLog (c • Tε))` = `Tr(ζε * (matLog Tε + (ln c) • 1))` because for ANY `M.PosDef`
      -- and `c > 0`, `matLog (c • M) = matLog M + (Real.log c : ℂ) • 1`!
      -- Let's prove `matLog_smul_eq` cleanly using `M` diagonalized: for any eigenvector `v` of `M` with
      -- eigenvalue `λ`, `(c • M) v = (c λ) v`, so `matLog (c • M) v = (ln c + ln λ) v = (matLog M + (ln c) • 1) v`!
      have hlog_eq : matLog ((c : ℂ) • Tε) hcT_pd = matLog Tε hTε + ((Real.log c : ℝ) : ℂ) • 1 := by
        -- Show both sides agree on every eigenvector `v_k` of `Tε` (which form a basis of `ℂ^d`)!
        let U := hermEigUnitary hTε.isHermitian
        have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hTε.isHermitian
        suffices hmul : (matLog ((c : ℂ) • Tε) hcT_pd) * U = (matLog Tε hTε + ((Real.log c : ℝ) : ℂ) • 1) * U by
          calc matLog ((c : ℂ) • Tε) hcT_pd = matLog ((c : ℂ) • Tε) hcT_pd * (U * Uᴴ) := by rw [hU_r, Matrix.mul_one]
            _ = (matLog ((c : ℂ) • Tε) hcT_pd * U) * Uᴴ := by rw [Matrix.mul_assoc]
            _ = ((matLog Tε hTε + ((Real.log c : ℝ) : ℂ) • 1) * U) * Uᴴ := by rw [hmul]
            _ = matLog Tε hTε + ((Real.log c : ℝ) : ℂ) • 1 := by rw [Matrix.mul_assoc, hU_r, Matrix.mul_one]
        -- Check column `k` via `mulVec`!
        ext i k
        have hcol : ∀ (X : Matrix (Fin d) (Fin d) ℂ), (X * U) i k = X.mulVec (fun j => U j k) i := fun X => by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hcol, hcol]
        let v : Fin d → ℂ := fun j => U j k
        have hv_eig : Tε.mulVec v = (hTε.isHermitian.eigenvalues k : ℂ) • v := by
          simpa [v, U, hermEigUnitary] using hTε.isHermitian.mulVec_eigenvectorBasis k
        have hv_ceig : ((c : ℂ) • Tε).mulVec v = ((c * hTε.isHermitian.eigenvalues k : ℝ) : ℂ) • v := by
          rw [Matrix.smul_mulVec, hv_eig, smul_smul]; push_cast; rfl
        -- For ANY `M.PosDef`, if `M.mulVec v = (λ : ℂ) • v` with `λ > 0`, then `(matLog M).mulVec v = (ln λ : ℂ) • v`!
        have hlog_eig : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef) {lam : ℝ} (hlam : 0 < lam)
            (w : Fin d → ℂ), M.mulVec w = (lam : ℂ) • w → (matLog M hM).mulVec w = ((Real.log lam : ℝ) : ℂ) • w := by
          intro M hM lam hlam w hw
          -- Decompose `w` in the eigenbasis of `M`: any component with `μ_j ≠ lam` must vanish!
          let V := hermEigUnitary hM.isHermitian
          have hV_l : Vᴴ * V = 1 := hermEigUnitary_mul_self hM.isHermitian
          have hV_r : V * Vᴴ = 1 := hermEigUnitary_self_mul hM.isHermitian
          let coords := Vᴴ.mulVec w
          have hw_eq : w = V.mulVec coords := by dsimp only [coords]; rw [Matrix.mulVec_mulVec, hV_r, Matrix.one_mulVec]
          have hM_spec : M = V * Matrix.diagonal (fun j => (hM.isHermitian.eigenvalues j : ℂ)) * Vᴴ := by
            simpa [V, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Function.comp_def] using hM.isHermitian.spectral_theorem
          have hcoord_eq : ∀ j : Fin d, (hM.isHermitian.eigenvalues j : ℂ) * coords j = (lam : ℂ) * coords j := fun j => by
            have h1 := congrArg (fun u => (Vᴴ.mulVec u) j) hw
            rw [Matrix.mulVec_smul] at h1
            conv_lhs at h1 => rw [hM_spec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Vᴴ,
              ← Matrix.mul_assoc Vᴴ V, hV_l, Matrix.one_mul, ← Matrix.mulVec_mulVec]
            simpa [coords, Matrix.mulVec_diagonal] using h1
          have hlog_coord : ∀ j : Fin d, ((Real.log (hM.isHermitian.eigenvalues j) : ℝ) : ℂ) * coords j =
              ((Real.log lam : ℝ) : ℂ) * coords j := fun j => by
            by_cases hc0 : coords j = 0
            · simp [hc0]
            · have heq : (hM.isHermitian.eigenvalues j : ℂ) = (lam : ℂ) := mul_right_cancel₀ hc0 (hcoord_eq j)
              have heqr : hM.isHermitian.eigenvalues j = lam := Complex.ofReal_injective heq
              rw [heqr]
          change (V * Matrix.diagonal (fun j => ((Real.log (hM.isHermitian.eigenvalues j) : ℝ) : ℂ)) * Vᴴ).mulVec w = _
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, show Vᴴ.mulVec w = coords from rfl]
          have hdiag_eq : (Matrix.diagonal (fun j => ((Real.log (hM.isHermitian.eigenvalues j) : ℝ) : ℂ))).mulVec coords =
              ((Real.log lam : ℝ) : ℂ) • coords := by
            ext j; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; exact hlog_coord j
          rw [hdiag_eq, Matrix.mulVec_smul, ← hw_eq]
        rw [hlog_eig hcT_pd (mul_pos hc_pos (hTε.eigenvalues_pos k)) v hv_ceig,
          Matrix.add_mulVec, hlog_eig hTε (hTε.eigenvalues_pos k) v hv_eig,
          Matrix.smul_mulVec, Matrix.one_mulVec, Real.log_mul hc_pos.ne' (hTε.eigenvalues_pos k).ne']
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [hlog_eq, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hlog_smul] at hkl
    have hlog_inv : Real.log c = -Real.log ((Tε.trace).re / (ζε.trace).re) := by
      dsimp only [c]; rw [Real.log_div htrζ.ne' htrT.ne', Real.log_div htrT.ne' htrζ.ne']; ring
    rw [hlog_inv] at hkl
    linarith
  -- Pass to the limit `ε ↓ 0` using continuity of `matEntropy` (`continuousOn_matEntropy_hermitian`)!
  -- Specifically, for `ε_m = 1 / (m + 1) → 0`:
  -- `((M + ε I) * matLog (M + ε I)).trace.re = -Real.log 2 * matEntropy (M + ε I)`!
  have htr_ent : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef),
      ((M * matLog M hM).trace).re = -(Real.log 2 * matEntropy M) := by
    intro M hM
    rw [hTr_log hM, log2_mul_matEntropy_eq_sum_negMulLog hM.posSemidef]
    have hperm : ∑ k : Fin d, negMulLog (sortedEigvals hM.isHermitian k) =
        ∑ k : Fin d, negMulLog (hM.isHermitian.eigenvalues k) := by
      simpa [sortedEigvals] using Equiv.sum_comp (sortPerm hM.isHermitian) (fun k => negMulLog (hM.isHermitian.eigenvalues k))
    rw [hperm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by unfold negMulLog; ring
  let eps : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have heps_pos : ∀ m, 0 < eps m := fun m => by dsimp only [eps]; positivity
  have heps_zero : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Helper: `matEntropy (M + c • 1) → matEntropy M` as `c → 0`
  have hent_lim : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian) (k : ℝ),
      Tendsto (fun m => matEntropy (M + ((k * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))
        atTop (𝓝 (matEntropy M)) := by
    intro M hM k
    have hmat_lim : Tendsto (fun m => M + ((k * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
        atTop (𝓝 M) := by
      have h1 : Tendsto (fun m => ((k * eps m : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp (by simpa using tendsto_const_nhds.mul heps_zero : Tendsto (fun m => k * eps m) atTop (𝓝 0))
        exact this
      have h2 := tendsto_const_nhds (x := M) |>.add (h1.smul (tendsto_const_nhds (x := (1 : Matrix (Fin d) (Fin d) ℂ))))
      simpa using h2
    have hmem : ∀ m, (M + ((k * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ {X | X.IsHermitian} := fun m =>
      hM.add (by
        unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp)
    have hc := (continuousOn_matEntropy_hermitian d).continuousWithinAt hM
    exact hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmat_lim
      (Eventually.of_forall hmem))
  have hL_lim : Tendsto (fun m =>
      ((ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re *
        (-Real.log (((T + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re /
          ((ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re)))
      atTop (𝓝 (-Real.log (T.trace).re)) := by
    have htr_ζ : Tendsto (fun m => ((ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re)
        atTop (𝓝 1) := by
      have heq : (fun m => ((ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re) =
          fun m => 1 + 2 * (d : ℝ) * eps m := funext fun m => by
        rw [Matrix.trace_add, hζ_tr, Matrix.trace_smul, Matrix.trace_one]; simp; ring
      rw [heq]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul heps_zero)
    have htr_T : Tendsto (fun m => ((T + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re)
        atTop (𝓝 (T.trace).re) := by
      have heq : (fun m => ((T + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re) =
          fun m => (T.trace).re + (d : ℝ) * eps m := funext fun m => by
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]; simp; ring
      rw [heq]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul heps_zero)
    have hdiv : Tendsto (fun m => ((T + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re /
        ((ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re)
        atTop (𝓝 ((T.trace).re / 1)) := htr_T.div htr_ζ one_ne_zero
    rw [div_one] at hdiv
    have hlog := ((Real.continuousAt_log hT_tr_pos.ne').tendsto.comp hdiv).neg
    simpa using htr_ζ.mul hlog
  have hR_lim : Tendsto (fun m =>
      Real.log 2 * matEntropy (((1 / 2 : ℝ) : ℂ) • σ₀ + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
      Real.log 2 * matEntropy (((1 / 2 : ℝ) : ℂ) • σ₁ + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) -
      Real.log 2 * matEntropy (ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))
      atTop (𝓝 (Real.log 2 * matEntropy (((1 / 2 : ℝ) : ℂ) • σ₀) +
        Real.log 2 * matEntropy (((1 / 2 : ℝ) : ℂ) • σ₁) - Real.log 2 * matEntropy ζ)) := by
    have ht1 := (tendsto_const_nhds (x := Real.log 2)).mul
      (hent_lim (((1 / 2 : ℝ) : ℂ) • σ₀) (posSemidef_smul_real h0 (by norm_num)).isHermitian 1)
    have ht2 := (tendsto_const_nhds (x := Real.log 2)).mul
      (hent_lim (((1 / 2 : ℝ) : ℂ) • σ₁) (posSemidef_smul_real h1 (by norm_num)).isHermitian 1)
    have ht3 := (tendsto_const_nhds (x := Real.log 2)).mul (hent_lim ζ hζ_psd.isHermitian 2)
    simpa only [one_mul] using (ht1.add ht2).sub ht3
  have hle_seq : ∀ m : ℕ,
      ((ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re *
        (-Real.log (((T + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re /
          ((ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).trace).re)) ≤
      Real.log 2 * matEntropy (((1 / 2 : ℝ) : ℂ) • σ₀ + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
      Real.log 2 * matEntropy (((1 / 2 : ℝ) : ℂ) • σ₁ + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) -
      Real.log 2 * matEntropy (ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    intro m
    have hξ0 : (((1 / 2 : ℝ) : ℂ) • σ₀ + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      posSemidef_add_posDef (posSemidef_smul_real h0 (by norm_num)) (posDef_smul_real Matrix.PosDef.one (heps_pos m))
    have hξ1 : (((1 / 2 : ℝ) : ℂ) • σ₁ + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      posSemidef_add_posDef (posSemidef_smul_real h1 (by norm_num)) (posDef_smul_real Matrix.PosDef.one (heps_pos m))
    have hζε : (ζ + ((2 * eps m : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      posSemidef_add_posDef hζ_psd (posDef_smul_real Matrix.PosDef.one (by linarith [heps_pos m]))
    have hTε : (T + (eps m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      posSemidef_add_posDef hT_psd (posDef_smul_real Matrix.PosDef.one (heps_pos m))
    have hstep := heps (eps m) (heps_pos m) hξ0 hξ1 hζε hTε
    rw [htr_ent hζε, htr_ent hξ0, htr_ent hξ1] at hstep
    linarith
  have hlim_le := le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall hle_seq)
  -- Finally simplify `Real.log 2 * matEntropy ((1/2) • σ_b) = (1/2) * Real.log 2 + (1/2) * (Real.log 2 * matEntropy σ_b)`!
  have hhalf_ent : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef), M.trace = 1 →
      Real.log 2 * matEntropy (((1 / 2 : ℝ) : ℂ) • M) =
        (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 * matEntropy M) := by
    intro M hM htr
    -- `((1/2) • M)` has eigenvalues `(1/2) * lam_k`!
    let U : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
    have hU_l : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2)
    have hU_r : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hM.isHermitian.eigenvectorUnitary.2)
    have hspec : M = U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        hM.isHermitian.spectral_theorem
    have hdiag : Uᴴ * (((1 / 2 : ℝ) : ℂ) • M) * U =
        Matrix.diagonal (fun k => (((1 / 2 : ℝ) * hM.isHermitian.eigenvalues k : ℝ) : ℂ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      conv_lhs => rw [hspec]
      have h1 : Uᴴ * (U * Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) * Uᴴ) * U =
          Matrix.diagonal (fun k => (hM.isHermitian.eigenvalues k : ℂ)) := by
        rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul, Matrix.mul_assoc,
          hU_l, Matrix.mul_one]
      rw [h1]; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
    have hent : matEntropy (((1 / 2 : ℝ) : ℂ) • M) =
        ∑ k : Fin d, negPLogP ((1 / 2 : ℝ) * hM.isHermitian.eigenvalues k) := by
      have hc := matEntropy_unitary_conj Uᴴ (by simpa using hU_r) (((1 / 2 : ℝ) : ℂ) • M)
      rw [Matrix.conjTranspose_conjTranspose, hdiag, matEntropy_diag_real] at hc
      exact hc.symm
    rw [hent, Finset.mul_sum, log2_mul_matEntropy_eq_sum_negMulLog hM]
    have hperm : ∑ k : Fin d, negMulLog (sortedEigvals hM.isHermitian k) =
        ∑ k : Fin d, negMulLog (hM.isHermitian.eigenvalues k) := by
      simpa [sortedEigvals] using Equiv.sum_comp (sortPerm hM.isHermitian) (fun k => negMulLog (hM.isHermitian.eigenvalues k))
    rw [hperm]
    have hsum_lam : ∑ k : Fin d, hM.isHermitian.eigenvalues k = 1 := by
      have h := hM.isHermitian.trace_eq_sum_eigenvalues
      rw [htr] at h
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
    have hterm : ∀ k : Fin d,
        Real.log 2 * negPLogP ((1 / 2 : ℝ) * hM.isHermitian.eigenvalues k) =
        (1 / 2 : ℝ) * Real.log 2 * hM.isHermitian.eigenvalues k +
        (1 / 2 : ℝ) * negMulLog (hM.isHermitian.eigenvalues k) := fun k => by
      have hnn := hM.eigenvalues_nonneg k
      rw [log2_mul_negPLogP_eq (mul_nonneg (by norm_num) hnn)]
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0]; simp [negMulLog]
      · unfold negMulLog
        rw [Real.log_mul (by norm_num) hpos.ne', one_div, Real.log_inv]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lam, mul_one]
  rw [hhalf_ent h0 htr0, hhalf_ent h1 htr1] at hlim_le
  linarith

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.OpLogMono
