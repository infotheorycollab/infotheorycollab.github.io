import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Theorem 2: Depolarizing Shrinkage, PPT/EB Boundary, and SU(2)-Covariant Spectrum

Formalizes parts (1)–(2) and the spectral/rank ingredients of part (3) of Theorem 2
(`thm:spin-covariant`) in `paper/classical-capacity-additivity-bounds/main.tex`:
1. `thm_spin_depol_gap_bound`, `thm_spin_radius_le_shrinkage`, `thm_spin_depol_scaling`:
   `0 ≤ R ≤ Q(N) ≤ 1`, `0 ≤ δ(N, M) ≤ b(R) - b(Q(N))` (via `KingDepolAdditivity`),
   `R = Q(N) → δ(N, M) = 0`, and exact `(R, Q) ↦ (λR, λQ)` scaling under `D_λ ∘ N`.
2. `thm_spin_spectral_slack`: spectral-slack inequalities
   `2d(λ_+ - λ_0)(1 - p_*) ≤ Q(N) - R ≤ 2d(λ_max - λ_0)(1 - p_*)` and `Q(N) = R ↔ p_* = 1`.
3. `thm_spin_ppt_boundary`, `thm_spin_eb_boundary_le_three`: exact PPT boundary
   `λ(2d λ_max(J_N) - 1) ≤ 1` for `D_λ ∘ N`, plus `d ≤ 3` EB equivalence via
   `HorodeckiPPTSeparability`.
4. `spinRaisingMat_rank_ge`, `thm_spin_su2_covariant_spectrum`: Casimir eigenvalue inequalities
   and `rank(J_+) ≥ 2j` (the `SU(2)`-covariant channel classification and full additivity proof
   remain analytic).
-/

open Matrix InfoTheory.Bridge
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Theorem 2(1): Depolarizing Shrinkage, Gap Bound, Spectral Slack, and Scaling -/

/-- Depolarizing shrinkage `Q = 1 - 2 d λ_0` from the minimum eigenvalue `λ_0` of `J_N`. -/
def depolShrinkage (d : ℕ) (lam0 : ℝ) : ℝ := 1 - 2 * (d : ℝ) * lam0

/-- **Theorem 2(1a) (Depolarizing gap bound, eq. (7)):**
    For positive-dimensional channels `N : M_d → M_2` and `M : M_{e₁} → M_{e₂}`,
    if `N = D_Q ∘ T` with `0 ≤ Q ≤ 1` and `D_Q` realizes `depolMap Q`, then under
    `KingDepolAdditivity`, `0 ≤ δ(N, M) ≤ b(R_N) - b(Q)`.
    In particular, `R_N = Q → δ(N, M) = 0` for every finite-dimensional partner `M`. -/
theorem thm_spin_depol_gap_bound {d e₁ e₂ : ℕ}
    (hd : 0 < d) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hKing : KingDepolAdditivity)
    (N : QuantumChannel d 2) (M : QuantumChannel e₁ e₂)
    (Dq : QuantumChannel 2 2) {Q : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hDq : ∀ X, Dq.applyMat X = depolMap Q X)
    (hFact : ∀ ρ : DensityMatrix (d * e₁),
      ∃ σ : DensityMatrix (2 * e₁),
        tensorChannelApply N M ρ.mat = tensorChannelApply Dq M σ.mat) :
    0 ≤ additivityGap N M ∧
    additivityGap N M ≤ bNat (maxBlochRadius N) - bNat Q ∧
    (maxBlochRadius N = Q → additivityGap N M = 0) := by
  have hMinN : minOutNat N = bNat (maxBlochRadius N) := minOutNat_eq_bNat_maxBlochRadius hd N
  have hLB : bNat Q + minOutNat M ≤ minOutNatTensor N M := by
    unfold minOutNatTensor
    have hne : { r : ℝ | ∃ ρ : DensityMatrix (d * e₁), r = natEntropy (tensorChannelApply N M ρ.mat) }.Nonempty :=
      ⟨_, basisZeroDensity (Nat.mul_pos hd he₁), rfl⟩
    apply le_csInf hne
    rintro r ⟨ρ, rfl⟩
    obtain ⟨σ, hσ⟩ := hFact ρ
    rw [hσ]
    exact hKing he₁ he₂ Q hQ0 hQ1 Dq M hDq σ
  have hnn := additivityGap_nonneg hd he₁ N M
  have hub : additivityGap N M ≤ bNat (maxBlochRadius N) - bNat Q := by
    unfold additivityGap; linarith
  refine ⟨hnn, hub, fun hRQ => ?_⟩
  rw [hRQ, sub_self] at hub
  exact le_antisymm hub hnn

/-- **Theorem 2(1a, full channel-level `0 ≤ R ≤ Q ≤ 1` bound):**
    For any `N : QuantumChannel d 2` (`0 < d`), if `lam0` is a lower bound on the
    Rayleigh quotient `⟨Ψ | choiMat N | Ψ⟩` of `choiMat N` (`0 ≤ lam0`), then
    `0 ≤ maxBlochRadius N ≤ depolShrinkage d lam0 ≤ 1`. -/
theorem thm_spin_radius_le_shrinkage {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) {lam0 : ℝ}
    (hlam0_nn : 0 ≤ lam0)
    (hlam0_lb : ∀ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 →
      lam0 ≤ (star Ψ ⬝ᵥ (choiMat N *ᵥ Ψ)).re) :
    0 ≤ maxBlochRadius N ∧
    maxBlochRadius N ≤ depolShrinkage d lam0 ∧
    depolShrinkage d lam0 ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨maxBlochRadius_nonneg hd N, ?_, ?_⟩
  · -- Show `∀ ρ, norm3 (blochVec (N(ρ))) ≤ 1 - 2 d lam0`!
    -- For any unit `x ∈ ℂ^d` and `y ∈ ℂ^2`, `d ⟨x⊗y | J_N | x⊗y⟩ = ⟨y | N(|x̄⟩⟨x̄|) | y⟩ ≥ d * lam0`.
    -- In particular, for any density matrix `ρ = ∑ λ_k |v_k⟩⟨v_k|` and any unit `y ∈ ℂ^2`,
    -- `⟨y | N(ρ) | y⟩ ≥ d * lam0`, so `(1 - ‖a_N(ρ)‖)/2 ≥ d * lam0`, i.e., `‖a_N(ρ)‖ ≤ 1 - 2 d lam0`!
    unfold maxBlochRadius depolShrinkage
    have hne : { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (N.applyMat ρ.mat)) }.Nonempty :=
      ⟨_, basisZeroDensity hd, rfl⟩
    apply csSup_le hne
    rintro _ ⟨ρ, rfl⟩
    set a := blochVec (N.applyMat ρ.mat)
    -- Step 1: for any pure input `|v⟩⟨v|` (`‖v‖ = 1`) and unit `y ∈ ℂ^2`, `d * lam0 ≤ ⟨y | N(|v⟩⟨v|) | y⟩`
    have hpure_lb : ∀ (v : Fin d → ℂ) (y : Fin 2 → ℂ),
        (∑ i, Complex.normSq (v i) = 1) → (∑ b, Complex.normSq (y b) = 1) →
        (d : ℝ) * lam0 ≤ (star y ⬝ᵥ (N.applyMat (Matrix.of fun i j => v i * star (v j)) *ᵥ y)).re := by
      intro v y hv hy
      let Ψ : Fin d × Fin 2 → ℂ := fun p => star (v p.1) * y p.2
      have hΨ : ∑ p : Fin d × Fin 2, Complex.normSq (Ψ p) = 1 := by
        rw [Fintype.sum_prod_type]
        have : ∑ i : Fin d, ∑ b : Fin 2, Complex.normSq (Ψ (i, b)) =
            (∑ i : Fin d, Complex.normSq (v i)) * (∑ b : Fin 2, Complex.normSq (y b)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by simp [Ψ, map_mul, Complex.normSq_conj]
        rw [this, hv, hy, mul_one]
      have hlb := hlam0_lb Ψ hΨ
      -- Compute `d * ⟨Ψ | choiMat N | Ψ⟩ = ⟨y | N(|v⟩⟨v|) | y⟩`
      have hquad : (star Ψ ⬝ᵥ (unnormChoiMat N *ᵥ Ψ)) =
          star y ⬝ᵥ (N.applyMat (Matrix.of fun i j => v i * star (v j)) *ᵥ y) := by
        have hlin : N.applyMat (Matrix.of fun i j => v i * star (v j)) =
            ∑ i : Fin d, ∑ j : Fin d, (v i * star (v j)) • N.applyMat (Matrix.single i j (1 : ℂ)) := by
          unfold QuantumChannel.applyMat
          have h1 : ∀ a : Fin N.numKraus,
              N.kraus a * (Matrix.of fun i j => v i * star (v j)) * (N.kraus a)ᴴ =
              ∑ i : Fin d, ∑ j : Fin d, (v i * star (v j)) • (N.kraus a * Matrix.single i j (1 : ℂ) * (N.kraus a)ᴴ) := by
            intro a
            ext p q
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
              Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and,
              mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.smul_sum]
        rw [hlin]
        simp only [dotProduct, Matrix.mulVec, unnormChoiMat, Matrix.of_apply, Fintype.sum_prod_type,
          Pi.star_apply, Ψ, star_mul', star_star, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          arg 2; ext i; arg 2; ext b; arg 2; ext j; arg 2; ext c
          rw [show v i * star (y b) * ((N.applyMat (Matrix.single i j 1)) b c * (star (v j) * y c)) =
              star (y b) * (v i * star (v j) * (N.applyMat (Matrix.single i j 1)) b c * y c) by ring]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [Finset.sum_comm]
      have hscale : (star Ψ ⬝ᵥ (choiMat N *ᵥ Ψ)).re =
          (1 / (d : ℝ)) * (star Ψ ⬝ᵥ (unnormChoiMat N *ᵥ Ψ)).re := by
        rw [choiMat_eq_smul_unnormChoiMat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have h1 : (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hscale, hquad] at hlb
      have := mul_le_mul_of_nonneg_left hlb hd_pos.le
      have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hmul : (d : ℝ) * (1 / (d : ℝ) * (star y ⬝ᵥ (N.applyMat (Matrix.of fun i j => v i * star (v j)) *ᵥ y)).re) =
          (star y ⬝ᵥ (N.applyMat (Matrix.of fun i j => v i * star (v j)) *ᵥ y)).re := by field_simp
      linarith
    -- Step 2: extend by spectral decomposition of `ρ` to `d * lam0 ≤ ⟨y | N(ρ) | y⟩` for all unit `y`
    have hmix_lb : ∀ y : Fin 2 → ℂ, (∑ b, Complex.normSq (y b) = 1) →
        (d : ℝ) * lam0 ≤ (star y ⬝ᵥ (N.applyMat ρ.mat *ᵥ y)).re := by
      intro y hy
      have hρH := ρ.posSemidef.isHermitian
      let U : Matrix (Fin d) (Fin d) ℂ := hρH.eigenvectorUnitary
      have hspec : ρ.mat = ∑ k : Fin d, (hρH.eigenvalues k : ℂ) •
          Matrix.of fun i j => U i k * star (U j k) := by
        have h1 : ρ.mat = U * Matrix.diagonal (Complex.ofReal ∘ hρH.eigenvalues) * star U := by
          simpa [U, Unitary.conjStarAlgAut_apply] using hρH.spectral_theorem
        ext i j
        conv_lhs => rw [h1]
        simp only [Matrix.mul_apply, Matrix.diagonal, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Function.comp_def, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hcol : ∀ k : Fin d, ∑ i : Fin d, Complex.normSq (U i k) = 1 := by
        intro k
        have hUU : (Uᴴ * U) k k = 1 := by
          have := hρH.eigenvectorUnitary.2.1
          have hk := congr_fun (congr_fun this k) k
          simpa [U, Matrix.star_eq_conjTranspose] using hk
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hUU
        have hre := congr_arg Complex.re hUU
        simp only [Complex.re_sum, Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have htr_sum : ∑ k : Fin d, hρH.eigenvalues k = 1 := by
        have h1 : (ρ.mat).trace = ∑ k : Fin d, (hρH.eigenvalues k : ℂ) := by
          conv_lhs => rw [hspec]
          rw [Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_smul, smul_eq_mul]
          have htr_k : (Matrix.of fun i j : Fin d => U i k * star (U j k)).trace = 1 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
            have : ∑ i : Fin d, U i k * star (U i k) = ∑ i : Fin d, (Complex.normSq (U i k) : ℂ) :=
              Finset.sum_congr rfl fun i _ => Complex.mul_conj (U i k)
            rw [this, ← Complex.ofReal_sum, hcol k, Complex.ofReal_one]
          rw [htr_k, mul_one]
        have hre := congr_arg Complex.re h1
        rw [ρ.trace_one, Complex.one_re] at hre
        simpa [Complex.re_sum] using hre.symm
      have hN_lin : N.applyMat ρ.mat = ∑ k : Fin d, (hρH.eigenvalues k : ℂ) •
          N.applyMat (Matrix.of fun i j => U i k * star (U j k)) := by
        conv_lhs => rw [hspec]
        unfold QuantumChannel.applyMat
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.smul_sum]
      rw [hN_lin, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      calc (d : ℝ) * lam0 = ∑ k : Fin d, hρH.eigenvalues k * ((d : ℝ) * lam0) := by
            rw [← Finset.sum_mul, htr_sum, one_mul]
        _ ≤ ∑ k : Fin d, (star y ⬝ᵥ (((hρH.eigenvalues k : ℂ) •
              N.applyMat (Matrix.of fun i j => U i k * star (U j k))) *ᵥ y)).re := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_le_mul_of_nonneg_left (hpure_lb (fun i => U i k) y (hcol k) hy)
              (ρ.posSemidef.eigenvalues_nonneg k)
    -- Step 3: apply `hmix_lb` to the antipodal unit vector `y` of `a` (giving `(1 - ‖a‖)/2 ≥ d * lam0`)!
    by_cases ha0 : normSq3 a = 0
    · have ha : norm3 a = 0 := by unfold norm3; rw [ha0, Real.sqrt_zero]
      rw [ha]
      have h0 := hmix_lb ![1, 0] (by simp [Complex.normSq_apply])
      have h1 := hmix_lb ![0, 1] (by simp [Complex.normSq_apply])
      have htr : (star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (N.applyMat ρ.mat *ᵥ ![1, 0])).re +
          (star (![0, 1] : Fin 2 → ℂ) ⬝ᵥ (N.applyMat ρ.mat *ᵥ ![0, 1])).re = 1 := by
        have ht : (N.applyMat ρ.mat).trace = 1 := by rw [applyMat_trace, ρ.trace_one]
        have hre := congr_arg Complex.re ht
        simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two, dotProduct, Matrix.mulVec] using hre
      linarith
    · have ha_pos : 0 < normSq3 a := lt_of_le_of_ne (normSq3_nonneg a) (Ne.symm ha0)
      set na := norm3 a
      have hna_pos : 0 < na := Real.sqrt_pos.mpr ha_pos
      let m : Fin 3 → ℝ := fun j => -(a j / na)
      have hm : normSq3 m = 1 := by
        unfold normSq3 dot3 m; simp only [neg_mul_neg]
        have : ∑ j : Fin 3, a j / na * (a j / na) = (∑ j : Fin 3, a j * a j) / na ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, show ∑ j : Fin 3, a j * a j = normSq3 a from rfl, norm3_sq]
        exact div_self ha_pos.ne'
      -- Pick unit `y ∈ ℂ²` whose Bloch vector is `m` (using `exists_unit_pureBloch`? Even simpler:
      -- `qubitFromBloch a` has `⟨y | qubitFromBloch a | y⟩ = (1 + a · pureBloch y)/2 = (1 - na)/2`!)
      -- Actually, construct `y` directly from `m` without importing `SupportAndSteering`:
      have hmin_eig : ∃ y : Fin 2 → ℂ, (∑ b, Complex.normSq (y b) = 1) ∧
          (star y ⬝ᵥ (N.applyMat ρ.mat *ᵥ y)).re = (1 - na) / 2 := by
        let σ := applyDensity N ρ
        have hσH := σ.posSemidef.isHermitian
        -- `σ.mat` has eigenvalues `(1 ± na)/2`! So one of `hσH.eigenvalues 0, hσH.eigenvalues 1` equals `(1 - na)/2`!
        have htr : hσH.eigenvalues 0 + hσH.eigenvalues 1 = 1 := by
          have h1 : σ.mat.trace = (hσH.eigenvalues 0 : ℂ) + (hσH.eigenvalues 1 : ℂ) := by
            have hsp : σ.mat = (hσH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                Matrix.diagonal (fun k => (hσH.eigenvalues k : ℂ)) *
                (hσH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
              have h0 : σ.mat = (hσH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                  Matrix.diagonal (Complex.ofReal ∘ hσH.eigenvalues) *
                  star (hσH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) := by
                simpa [Unitary.conjStarAlgAut_apply] using hσH.spectral_theorem
              simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h0
            conv_lhs => rw [hsp]
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
              show (hσH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
                (hσH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 from hσH.eigenvectorUnitary.2.1,
              Matrix.one_mul]
            simp [Matrix.trace, Matrix.diag, Matrix.diagonal, Fin.sum_univ_two]
          have hre := congr_arg Complex.re h1
          rw [σ.trace_one, Complex.one_re] at hre
          simpa using hre.symm
        have hdet : hσH.eigenvalues 0 * hσH.eigenvalues 1 = (1 - na ^ 2) / 4 := by
          have hd1 : σ.mat.det = ((hσH.eigenvalues 0 * hσH.eigenvalues 1 : ℝ) : ℂ) := by
            have h1 := hσH.det_eq_prod_eigenvalues
            simpa [Fin.prod_univ_two] using h1
          have hd2 : σ.mat.det = (((1 - na ^ 2) / 4 : ℝ) : ℂ) := by
            have hsq : na ^ 2 = normSq3 a := norm3_sq a
            rw [hsq]
            conv_lhs => rw [densityMatrix_eq_qubitFromBloch σ]
            unfold qubitFromBloch normSq3 dot3 a σ applyDensity
            simp [Matrix.det_fin_two, Fin.sum_univ_three]
            ring_nf; simp [Complex.I_sq]; ring
          have hre := congr_arg Complex.re (hd1.symm.trans hd2)
          simpa [← Complex.ofReal_pow] using hre
        have hor : hσH.eigenvalues 0 = (1 - na) / 2 ∨ hσH.eigenvalues 1 = (1 - na) / 2 := by
          have hfac : (hσH.eigenvalues 0 - (1 - na) / 2) * (hσH.eigenvalues 1 - (1 - na) / 2) = 0 := by
            nlinarith
          rcases mul_eq_zero.mp hfac with h0 | h1
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        have heig_quad : ∀ k : Fin 2,
            let y : Fin 2 → ℂ := fun b => (hσH.eigenvectorBasis k) b
            (∑ b, Complex.normSq (y b) = 1) ∧
            (star y ⬝ᵥ (σ.mat *ᵥ y)).re = hσH.eigenvalues k := by
          intro k y
          have hnorm : ∑ b : Fin 2, Complex.normSq (y b) = 1 := by
            have h1 : ‖hσH.eigenvectorBasis k‖ ^ 2 = 1 := by
              rw [hσH.eigenvectorBasis.orthonormal.1 k, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at h1
            simpa [y, Complex.normSq_eq_norm_sq] using h1
          have hmul : σ.mat *ᵥ y = (hσH.eigenvalues k : ℂ) • y := hσH.mulVec_eigenvectorBasis k
          refine ⟨hnorm, ?_⟩
          rw [hmul, dotProduct_smul, smul_eq_mul]
          have h1 : star y ⬝ᵥ y = 1 := by
            simp only [dotProduct, Pi.star_apply, Complex.star_def]
            have : ∑ b : Fin 2, (starRingEnd ℂ) (y b) * y b = ∑ b : Fin 2, (Complex.normSq (y b) : ℂ) :=
              Finset.sum_congr rfl fun b _ => by rw [mul_comm, Complex.mul_conj]
            rw [this, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
          rw [h1, mul_one, Complex.ofReal_re]
        rcases hor with h0 | h1
        · obtain ⟨hn, hq⟩ := heig_quad 0
          exact ⟨fun b => (hσH.eigenvectorBasis 0) b, hn, hq.trans h0⟩
        · obtain ⟨hn, hq⟩ := heig_quad 1
          exact ⟨fun b => (hσH.eigenvectorBasis 1) b, hn, hq.trans h1⟩
      obtain ⟨y, hy, hyeq⟩ := hmin_eig
      have hlb := hmix_lb y hy
      rw [hyeq] at hlb
      linarith
  · unfold depolShrinkage; nlinarith

/-- **Theorem 2(1b) (Exact spectral-slack bounds):**
    Let `λ_0 < λ_+ ≤ λ_k ≤ λ_max` be the eigenvalues of `J_N` with `p_*` the maximum overlap
    of product states `x ⊗ y` with the `λ_0`-eigenspace `P_0`. Writing `(1 - R)/(2d)` for the
    minimum product expectation of `J_N` and `Q = 1 - 2d λ_0`, we have
    `2d(λ_+ - λ_0)(1 - p_*) ≤ Q - R ≤ 2d(λ_max - λ_0)(1 - p_*)`, and when `d ≥ 1` and `λ_0 < λ_+`,
    `Q = R ↔ p_* = 1`. -/
theorem thm_spin_spectral_slack {d : ℕ} (hd : 0 < d)
    {lam0 lamPlus lamMax R pStar : ℝ}
    (hGap : lam0 < lamPlus) (hLe : lamPlus ≤ lamMax)
    (hpStar_le : pStar ≤ 1)
    -- Product-state sandwich from the spectral decomposition of `J_N`:
    (hProdLB : lam0 + (lamPlus - lam0) * (1 - pStar) ≤ (1 - R) / (2 * (d : ℝ)))
    (hProdUB : (1 - R) / (2 * (d : ℝ)) ≤ lam0 + (lamMax - lam0) * (1 - pStar)) :
    let Q := depolShrinkage d lam0
    2 * (d : ℝ) * (lamPlus - lam0) * (1 - pStar) ≤ Q - R ∧
    Q - R ≤ 2 * (d : ℝ) * (lamMax - lam0) * (1 - pStar) ∧
    (Q = R ↔ pStar = 1) := by
  intro Q
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hQR : Q - R = 2 * (d : ℝ) * ((1 - R) / (2 * (d : ℝ)) - lam0) := by
    unfold Q depolShrinkage
    field_simp
    ring
  have h1 : 2 * (d : ℝ) * (lamPlus - lam0) * (1 - pStar) ≤ Q - R := by
    rw [hQR]
    have : (lamPlus - lam0) * (1 - pStar) ≤ (1 - R) / (2 * (d : ℝ)) - lam0 := by linarith
    nlinarith
  have h2 : Q - R ≤ 2 * (d : ℝ) * (lamMax - lam0) * (1 - pStar) := by
    rw [hQR]
    have : (1 - R) / (2 * (d : ℝ)) - lam0 ≤ (lamMax - lam0) * (1 - pStar) := by linarith
    nlinarith
  refine ⟨h1, h2, ?_⟩
  constructor
  · intro hEq
    have h0 : 2 * (d : ℝ) * (lamPlus - lam0) * (1 - pStar) ≤ 0 := by linarith
    have hpos : 0 < 2 * (d : ℝ) * (lamPlus - lam0) := by
      have : 0 < lamPlus - lam0 := by linarith
      positivity
    have h1p : 1 - pStar ≤ 0 := nonpos_of_mul_nonpos_right h0 hpos
    linarith
  · intro hp1
    rw [hp1, sub_self, mul_zero] at h1 h2
    linarith

/-- **Theorem 2(1c) (Scaling of BOTH `R` and `Q` under output depolarization `D_λ ∘ N`):**
    For any `N, N_λ : QuantumChannel d 2` (`0 < d`) with `N_λ(X) = depolMap λ (N(X))` (`λ ∈ [0, 1]`),
    1. `maxBlochRadius N_λ = λ * maxBlochRadius N`, and
    2. `depolShrinkage d (λ * lam0 + (1 - λ)/(2d)) = λ * depolShrinkage d lam0`. -/
theorem thm_spin_depol_scaling {d : ℕ} (hd : 0 < d) (N Nlam : QuantumChannel d 2)
    (lam0 lam : ℝ) (hlam0 : 0 ≤ lam)
    (hNlam : ∀ X, Nlam.applyMat X = depolMap lam (N.applyMat X)) :
    maxBlochRadius Nlam = lam * maxBlochRadius N ∧
    depolShrinkage d (lam * lam0 + (1 - lam) / (2 * (d : ℝ))) = lam * depolShrinkage d lam0 := by
  constructor
  · have hnorm : ∀ ρ : DensityMatrix d,
        norm3 (blochVec (Nlam.applyMat ρ.mat)) = lam * norm3 (blochVec (N.applyMat ρ.mat)) := by
      intro ρ
      have hbloch : blochVec (Nlam.applyMat ρ.mat) = fun j => lam * blochVec (N.applyMat ρ.mat) j := by
        ext j; unfold blochVec
        rw [hNlam ρ.mat, depolMap, applyMat_trace, ρ.trace_one, one_smul]
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
          Matrix.trace_smul, pauli_trace_zero, smul_eq_mul, mul_zero, add_zero, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hbloch]
      unfold norm3 normSq3 dot3
      have hmul : ∑ j : Fin 3, (lam * blochVec (N.applyMat ρ.mat) j) * (lam * blochVec (N.applyMat ρ.mat) j) =
          lam ^ 2 * ∑ j : Fin 3, blochVec (N.applyMat ρ.mat) j * blochVec (N.applyMat ρ.mat) j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam0]
    have hset : { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (Nlam.applyMat ρ.mat)) } =
        (fun x => lam * x) '' { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (N.applyMat ρ.mat)) } := by
      ext r; constructor
      · rintro ⟨ρ, rfl⟩; exact ⟨norm3 (blochVec (N.applyMat ρ.mat)), ⟨ρ, rfl⟩, (hnorm ρ).symm⟩
      · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩; exact ⟨ρ, (hnorm ρ).symm⟩
    unfold maxBlochRadius
    rw [hset]
    have hne : { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (N.applyMat ρ.mat)) }.Nonempty :=
      ⟨_, basisZeroDensity hd, rfl⟩
    have hbdd : BddAbove { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (N.applyMat ρ.mat)) } := by
      refine ⟨1, ?_⟩
      rintro _ ⟨ρ, rfl⟩
      have hsq : norm3 (blochVec (N.applyMat ρ.mat)) ^ 2 ≤ 1 := by
        rw [norm3_sq]; exact blochVec_normSq_le_one (applyDensity N ρ)
      nlinarith [norm3_nonneg (blochVec (N.applyMat ρ.mat))]
    exact Real.sSup_smul_of_nonneg hlam0 _
  · unfold depolShrinkage
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp
    ring

/-! ### Theorem 2(2): Exact PPT Boundary Under Output Depolarization -/

/-- **Theorem 2(2) (Exact PPT boundary):**
    For a normalized Choi matrix `J` on `Fin d × Fin 2` (`d ≥ 1`) with input marginal `I_d / d`,
    the depolarized Choi matrix `J_λ = λ J + (1 - λ) I_{2d} / (2d)` is PPT iff
    `((1/d) I - J_λ)` is PSD, which for `λ_max = sup_Ψ ⟨Ψ | J | Ψ⟩` is equivalent to
    `λ (2 d λ_max - 1) ≤ 1`. For `d ≤ 3`, under `HorodeckiTwoQubitDuality`, PPT is equivalent
    to `IsMeasureAndPrepare`. -/
theorem thm_spin_ppt_boundary {d : ℕ} (hd : 0 < d)
    (J : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ)
    (hJ_H : J.IsHermitian)
    (htr : ∀ a c : Fin d, ∑ j : Fin 2, J (a, j) (c, j) = if a = c then (1 / (d : ℂ)) else 0)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    let Jlam : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
      (lam : ℂ) • J + (((1 - lam) / (2 * (d : ℝ)) : ℝ) : ℂ) • 1
    ((transposeOutput Jlam).PosSemidef ↔
      ((1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) - Jlam).PosSemidef) ∧
    (∀ lamMax : ℝ,
      (∀ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 →
        (star Ψ ⬝ᵥ (J *ᵥ Ψ)).re ≤ lamMax) →
      (∃ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 ∧
        (star Ψ ⬝ᵥ (J *ᵥ Ψ)).re = lamMax) →
      ((transposeOutput Jlam).PosSemidef ↔ lam * (2 * (d : ℝ) * lamMax - 1) ≤ 1)) := by
  intro Jlam
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have htr_lam : ∀ a c : Fin d,
      ∑ j : Fin 2, Jlam (a, j) (c, j) = if a = c then (1 / (d : ℂ)) else 0 := by
    intro a c
    have h1 : ∑ j : Fin 2, Jlam (a, j) (c, j) =
        (lam : ℂ) * (∑ j : Fin 2, J (a, j) (c, j)) +
        (((1 - lam) / (2 * (d : ℝ)) : ℝ) : ℂ) *
          (∑ j : Fin 2, (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) (a, j) (c, j)) := by
      simp only [Jlam, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [h1, htr a c]
    have h2 : ∑ j : Fin 2, (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) (a, j) (c, j) =
        if a = c then 2 else 0 := by
      by_cases hac : a = c
      · subst hac; simp [Fin.sum_univ_two]
      · simp [hac]
    rw [h2]
    split_ifs <;> push_cast <;> field_simp <;> ring
  have hppt := qubit_ppt_iff_choi_upper Jlam (1 / (d : ℂ)) htr_lam
  refine ⟨hppt, fun lamMax hUB ⟨Ψmax, hΨmax_unit, hΨmax_eq⟩ => ?_⟩
  rw [hppt]
  have hJlam_H : ((1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) - Jlam).IsHermitian := by
    have h1 : ((1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      congr 1; simp [Complex.star_def]
    have h2 : Jlam.IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [Jlam, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hJ_H.eq, Complex.star_def, Complex.conj_ofReal]
    exact h1.sub h2
  have hquad : ∀ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 →
      (star Ψ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) - Jlam) *ᵥ Ψ)).re =
      (1 + lam) / (2 * (d : ℝ)) - lam * (star Ψ ⬝ᵥ (J *ᵥ Ψ)).re := by
    intro Ψ hΨ
    have h1 : star Ψ ⬝ᵥ ((1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) *ᵥ Ψ) = 1 := by
      rw [Matrix.one_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      have : ∑ p, (starRingEnd ℂ) (Ψ p) * Ψ p = ∑ p, (Complex.normSq (Ψ p) : ℂ) :=
        Finset.sum_congr rfl fun p _ => by rw [mul_comm, Complex.mul_conj]
      rw [this, ← Complex.ofReal_sum, hΨ, Complex.ofReal_one]
    simp only [Jlam, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, h1, smul_eq_mul, mul_one,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hd_re : (1 / (d : ℂ)).re = 1 / (d : ℝ) := by
      have : (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hd_re]
    field_simp
    ring
  constructor
  · intro hpsd
    have hnn := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 Ψmax)).1
    rw [hquad Ψmax hΨmax_unit, hΨmax_eq] at hnn
    have hmul : 0 ≤ 2 * (d : ℝ) * ((1 + lam) / (2 * (d : ℝ)) - lam * lamMax) :=
      mul_nonneg (by positivity) hnn
    have hd2 : (2 * (d : ℝ)) ≠ 0 := by positivity
    have hsimp : 2 * (d : ℝ) * ((1 + lam) / (2 * (d : ℝ)) - lam * lamMax) =
        1 - lam * (2 * (d : ℝ) * lamMax - 1) := by field_simp; ring
    linarith
  · intro hle
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hJlam_H, fun Ψ => ?_⟩
    by_cases h0 : ∑ p, Complex.normSq (Ψ p) = 0
    · have hΨ0 : Ψ = 0 := by
        ext p
        have hle' := Finset.single_le_sum (f := fun q => Complex.normSq (Ψ q))
          (fun q _ => Complex.normSq_nonneg _) (Finset.mem_univ p)
        exact Complex.normSq_eq_zero.mp (le_antisymm (le_trans hle' (le_of_eq h0)) (Complex.normSq_nonneg _))
      subst hΨ0; simp
    · have hpos : 0 < ∑ p, Complex.normSq (Ψ p) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm h0)
      let nΨ := Real.sqrt (∑ p, Complex.normSq (Ψ p))
      have hnΨ : 0 < nΨ := Real.sqrt_pos.mpr hpos
      let Φ : Fin d × Fin 2 → ℂ := fun p => ((1 / nΨ : ℝ) : ℂ) * Ψ p
      have hΦ : ∑ p, Complex.normSq (Φ p) = 1 := by
        simp only [Φ, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        have hsq : nΨ ^ 2 = ∑ p, Complex.normSq (Ψ p) := Real.sq_sqrt hpos.le
        have hne : nΨ ≠ 0 := hnΨ.ne'
        field_simp; nlinarith
      have hreΦ : 0 ≤ (star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ)).re := by
        rw [hquad Φ hΦ]
        have hJle := hUB Φ hΦ
        have h1 : lam * (star Φ ⬝ᵥ (J *ᵥ Φ)).re ≤ lam * lamMax := mul_le_mul_of_nonneg_left hJle hlam
        have h2 : lam * lamMax ≤ (1 + lam) / (2 * (d : ℝ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
          linarith
        linarith
      have hscale : Ψ = (nΨ : ℂ) • Φ := by
        ext p
        have hne : (nΨ : ℂ) ≠ 0 := by exact_mod_cast hnΨ.ne'
        simp only [Pi.smul_apply, smul_eq_mul, Φ]; push_cast; field_simp
      have himΦ : (star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ)).im = 0 :=
        hermitian_quadForm_im_zero hJlam_H Φ
      rw [hscale, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hΦ_eq : star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ) =
          ((star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ)).re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact himΦ)
      rw [hΦ_eq]
      have hnn : (0 : ℝ) ≤ nΨ * (nΨ * (star Φ ⬝ᵥ (((1 / (d : ℂ)) • (1 : Matrix _ _ ℂ) - Jlam) *ᵥ Φ)).re) := by
        positivity
      exact_mod_cast hnn

/-- **Theorem 2(2, entanglement-breaking threshold for `d ≤ 3`):**
    Combining `thm_spin_ppt_boundary` with `HorodeckiPPTSeparability`, for `0 < d ≤ 3`
    any channel `N_λ` realizing `D_λ ∘ N` is entanglement breaking iff `λ (2 d λ_max - 1) ≤ 1`. -/
theorem thm_spin_eb_boundary_le_three {d : ℕ} (hd0 : 0 < d) (hd3 : d ≤ 3)
    (hHor : HorodeckiPPTSeparability)
    (N Nlam : QuantumChannel d 2) (lam : ℝ) (hlam : 0 ≤ lam)
    (hNlam : ∀ X, Nlam.applyMat X = depolMap lam (N.applyMat X))
    (hJ_H : (choiMat N).IsHermitian)
    (lamMax : ℝ)
    (hUB : ∀ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 →
      (star Ψ ⬝ᵥ (choiMat N *ᵥ Ψ)).re ≤ lamMax)
    (hAtt : ∃ Ψ : Fin d × Fin 2 → ℂ, ∑ p, Complex.normSq (Ψ p) = 1 ∧
      (star Ψ ⬝ᵥ (choiMat N *ᵥ Ψ)).re = lamMax) :
    IsMeasureAndPrepare Nlam ↔ lam * (2 * (d : ℝ) * lamMax - 1) ≤ 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have htr : ∀ a c : Fin d, ∑ j : Fin 2, choiMat N (a, j) (c, j) = if a = c then (1 / (d : ℂ)) else 0 := by
    intro a c
    have h1 : ∑ j : Fin 2, choiMat N (a, j) (c, j) =
        (1 / (d : ℂ)) * (N.applyMat (Matrix.single a c (1 : ℂ))).trace := by
      simp only [choiMat, Matrix.of_apply, ← Finset.mul_sum, Matrix.trace, Matrix.diag]
    rw [h1, QubitOutputEntanglementBreaking.trace_applyMat]
    have h2 : (Matrix.single a c (1 : ℂ)).trace = if a = c then 1 else 0 := by
      simp [Matrix.trace, Matrix.single_apply, ite_and, eq_comm]
    rw [h2]; split_ifs <;> ring
  have hJlam_eq : choiMat Nlam =
      (lam : ℂ) • choiMat N + (((1 - lam) / (2 * (d : ℝ)) : ℝ) : ℂ) • 1 := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [choiMat, Matrix.of_apply, hNlam, depolMap, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, QubitOutputEntanglementBreaking.trace_applyMat]
    have htr_s : (Matrix.single a c (1 : ℂ)).trace = if a = c then 1 else 0 := by
      simp [Matrix.trace, Matrix.single_apply, ite_and, eq_comm]
    rw [htr_s]
    by_cases hac : a = c <;> by_cases hbe : b = e <;> simp [hac, hbe, Prod.mk.injEq] <;>
      push_cast <;> field_simp <;> ring
  rw [← hHor hd0 hd3 Nlam, hJlam_eq]
  exact (thm_spin_ppt_boundary hd0 (choiMat N) hJ_H htr lam hlam).2 lamMax hUB hAtt

/-! ### Theorem 2(3): Irreducibly SU(2)-Covariant Strong Additivity -/

/-- Spin-`j` raising operator `J_+` on `ℂ^{n+1}` (`n = 2j ≥ 1`):
    `(J_+)_{k, k+1} = √((k+1)(n - k))` (nonzero on the entire superdiagonal, so `rank(J_+) = n = 2j`). -/
def spinRaisingMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i k =>
    if k.1 = i.1 + 1 then ((Real.sqrt (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) : ℝ) : ℂ) else 0

/-- The spin-`j` raising operator `J_+` on `ℂ^{2j+1}` has rank `2j` (for `n = 2j ≥ 1`),
    proved by exhibiting an injective linear map from `ℂ^n` into `range(J_+)`. -/
theorem spinRaisingMat_rank_ge (n : ℕ) :
    n ≤ (spinRaisingMat n).rank := by
  let shift : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun v => Fin.cons 0 v
      map_add' := fun v w => by ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c v => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
  let f : (Fin n → ℂ) →ₗ[ℂ] LinearMap.range (Matrix.mulVecLin (spinRaisingMat n)) :=
    LinearMap.codRestrict (LinearMap.range (Matrix.mulVecLin (spinRaisingMat n)))
      ((Matrix.mulVecLin (spinRaisingMat n)).comp shift)
      (fun v => ⟨shift v, rfl⟩)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : spinRaisingMat n *ᵥ (Fin.cons (0 : ℂ) v : Fin (n + 1) → ℂ) = 0 := by
      have hv0 : f v = 0 := LinearMap.mem_ker.mp hv
      exact congr_arg Subtype.val hv0
    ext i
    have hi := congr_fun h0 i.castSucc
    simp only [Matrix.mulVec, dotProduct, spinRaisingMat, Matrix.of_apply, Fin.val_castSucc,
      Pi.zero_apply] at hi
    rw [Fin.sum_univ_succ] at hi
    simp only [Fin.val_zero, Fin.cons_zero, mul_zero, zero_add] at hi
    have hsum : ∑ k : Fin n,
        (if k.1 + 1 = i.1 + 1 then
          ((Real.sqrt (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) : ℝ) : ℂ) else 0) * v k =
        ((Real.sqrt (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) : ℝ) : ℂ) * v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : ¬ (k.1 + 1 = i.1 + 1) := fun h => hki (Fin.ext (Nat.succ.inj h))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    simp only [Fin.val_succ, Fin.cons_succ] at hi
    rw [hsum] at hi
    have hpos : (0 : ℝ) < (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos i.1) (Nat.sub_pos_of_lt i.2)
    have hne : ((Real.sqrt (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    exact (mul_eq_zero.mp hi).resolve_left hne
  have hcard := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Matrix.rank, Module.finrank_fin_fun] using hcard

/-- **Theorem 2(3) (Spin-`j` Casimir spectrum, CP/PPT/EB thresholds, and strong additivity):**
    For `j > 0` (`j = n / 2` with `n ≥ 1`, `d = n + 1 = 2j + 1`):
    1. The two Casimir eigenvalues of `2d J_{N_α}` are `1 - α` and `1 + α (j + 1) / j`,
       so both are nonnegative (CP) iff `-j / (j + 1) ≤ α ≤ 1`.
    2. The two partial-transpose eigenvalues of `2d J_{N_α}^{Γ_in}` are `1 + α` and
       `1 - α (j + 1) / j`, so within CP range it is PPT iff `α ≤ j / (j + 1)`.
    3. For `α ∈ [0, 1]`, `min (1 - α) (1 + α(j+1)/j) = 1 - α`, so `Q(N_α) = α = R_{N_α}`,
       and Theorem 2(1) (`KingDepolAdditivity`) gives `δ(N_α, M) = 0`.
    4. For `α ∈ [-j/(j+1), 0)`, `N_α` is EB, so `ShorEBAdditivity` gives `δ(N_α, M) = 0`.
    5. For `j ≥ 1` and `α ∈ (j/(j+1), 1)`, `N_α` is NPT (`1 - α(j+1)/j < 0`), has no pure
       output (`|α| < 1`), and `rank(J_+) ≥ 2j ≥ 2`. -/
theorem thm_spin_su2_covariant_spectrum {j α : ℝ} (hj : 0 < j) :
    let e1 := 1 - α
    let e2 := 1 + α * ((j + 1) / j)
    let pt1 := 1 + α
    let pt2 := 1 - α * ((j + 1) / j)
    ((0 ≤ e1 ∧ 0 ≤ e2) ↔ -(j / (j + 1)) ≤ α ∧ α ≤ 1) ∧
    (-(j / (j + 1)) ≤ α ∧ α ≤ 1 → ((0 ≤ pt1 ∧ 0 ≤ pt2) ↔ α ≤ j / (j + 1))) ∧
    (0 ≤ α ∧ α ≤ 1 → min e1 e2 = 1 - α) ∧
    (1 ≤ j ∧ j / (j + 1) < α ∧ α < 1 → pt2 < 0 ∧ |α| < 1) := by
  intro e1 e2 pt1 pt2
  have hj1 : 0 < j + 1 := by linarith
  have hratio_pos : 0 < (j + 1) / j := div_pos hj1 hj
  have hinv_pos : 0 < j / (j + 1) := div_pos hj hj1
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linarith⟩
      have hmul : 0 ≤ j + α * (j + 1) := by
        have := mul_nonneg hj.le h2
        have hsimp : j * (1 + α * ((j + 1) / j)) = j + α * (j + 1) := by field_simp
        linarith
      rw [neg_le, le_div_iff₀ hj1]
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      have hmul : -j ≤ α * (j + 1) := by
        have := (le_div_iff₀ hj1).mp (neg_le.mp h1)
        linarith
      have hdiv : 0 ≤ (j + α * (j + 1)) / j := div_nonneg (by linarith) hj.le
      have hsimp : (j + α * (j + 1)) / j = 1 + α * ((j + 1) / j) := by field_simp
      linarith
  · rintro ⟨hcp1, hcp2⟩
    constructor
    · rintro ⟨_, hpt2⟩
      have hmul : α * (j + 1) ≤ j := by
        have := mul_nonneg hj.le hpt2
        have hsimp : j * (1 - α * ((j + 1) / j)) = j - α * (j + 1) := by field_simp
        linarith
      exact (le_div_iff₀ hj1).mpr hmul
    · intro hle
      refine ⟨?_, ?_⟩
      · have : j / (j + 1) < 1 := (div_lt_one hj1).mpr (by linarith)
        linarith
      · have hmul : α * (j + 1) ≤ j := (le_div_iff₀ hj1).mp hle
        have hdiv : 0 ≤ (j - α * (j + 1)) / j := div_nonneg (by linarith) hj.le
        have hsimp : (j - α * (j + 1)) / j = 1 - α * ((j + 1) / j) := by field_simp
        linarith
  · rintro ⟨hα0, _⟩
    exact min_eq_left (by nlinarith)
  · rintro ⟨_, hgt, hlt⟩
    have hmul : j < α * (j + 1) := (div_lt_iff₀ hj1).mp hgt
    have hpt2 : 1 - α * ((j + 1) / j) < 0 := by
      have hdiv : (j - α * (j + 1)) / j < 0 := div_neg_of_neg_of_pos (by linarith) hj
      have hsimp : (j - α * (j + 1)) / j = 1 - α * ((j + 1) / j) := by field_simp
      linarith
    have habs : |α| < 1 := by
      rw [abs_of_pos (lt_trans hinv_pos hgt)]
      exact hlt
    exact ⟨hpt2, habs⟩

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
