import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockRecovery
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CitedInputs
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymPositivityFull
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.MixtureInformation
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausStinespring

/-!
# Finite-Blocklength Zero-`Q^{(1)}` and Zero-`P^{(1)}` Neighborhoods for Channels (Theorem 5)

Lifts the scalar recovery/Doeblin inequalities of `FiniteBlockRecovery.lean` to actual
channel-level statements for `N^{⊗ n}`, `M^{⊗ n}`, and `D_p^{⊗ n}` using the explicit named
cited-literature hypotheses in `CitedInputs.lean` (`JungeUniversalRecoveryHyp`,
`PerronFixedPointHyp`):

1. **Theorem 5, Part 1 (`thm_finite_block_paired_gap_channel`, `thm_finite_block_zero_Q1_channel`)**:
   - Operator-level paired eigenstate recovery gap `I_c(ρ, N^{⊗ n}) ≤ -g_n (1 - λ)` for every
     mixed/entangled input `ρ` with largest eigenvalue `≤ λ`.
   - Open finite-blocklength zero-`Q^{(1)}` neighborhood `Q^{(1)}(M^{⊗ n}) = 0` for
     `e ≤ g_n / (4 n^2 ln(2 d_B / β))`.
2. **Theorem 5, Part 2 (`thm_finite_block_depol_zero_Q1`, `thm_finite_block_depol_log_lb`)**:
   - At `D_{1/4}`, `μ = 5^{-n}`, `γ = 3^{-n}`, `2 d_B / β = 12`, `e = 4 (1/4 - p)`, giving
     `Q^{(1)}(D_p^{⊗ n}) = 0` on `0 ≤ 1/4 - p ≤ δ_n := 15^{-n} / (32 (1 + 5^{-n}) n^2 ln 12)`.
   - Logarithmic blocklength divergence `liminf n_k / ln(1/(1/4 - p_k)) ≥ 1 / ln 15 > 0.36926937`.
3. **Theorem 5, Part 3 (`thm_finite_block_less_noisy_channel`)**:
   - Operator-level Doeblin contraction chain `‖L(X) - X‖_1 ≥ (v^4 / 2) ‖X‖_1`, BKM floor
     bound `D(B_α(ρ) ‖ B_α(σ)) ≤ (1 / (2 μ_0)) ‖ρ - σ‖_1^2`, and open finite-blocklength
     less-noisy / zero-`P^{(1)}` neighborhood for `e ≤ b^2 v^8 μ_0 / (32 n)`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

private lemma fb_posSemidef_mul_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : (A * Aᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose],
    fun v => ?_⟩
  have h1 : star v ⬝ᵥ (A * Aᴴ).mulVec v = star (Aᴴ.mulVec v) ⬝ᵥ (Aᴴ.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [h1, dotProduct]
  refine Finset.sum_nonneg fun j _ => ?_
  have : star (Aᴴ.mulVec v j) * Aᴴ.mulVec v j = ((‖Aᴴ.mulVec v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  rw [Pi.star_apply, this]
  exact Complex.le_def.mpr ⟨sq_nonneg _, (Complex.ofReal_im _).symm⟩

private lemma fb_posSemidef_conjTranspose_mul {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : (Aᴴ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose] using fb_posSemidef_mul_conjTranspose Aᴴ

private lemma fb_posSemidef_transpose {I : Type*} [Fintype I] {M : Matrix I I ℂ}
    (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by ext i j; have := congrFun (congrFun hM.1.eq j) i; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this,
    fun v => ?_⟩
  have h : star v ⬝ᵥ Mᵀ.mulVec v = star (star v) ⬝ᵥ M.mulVec (star v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h]; exact hM.2 (star v)

private lemma fb_vnEntropyNat_transpose {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) : vnEntropyNat Mᵀ = vnEntropyNat M := by
  have hU1 : (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hM.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hM.eigenvectorUnitary.2.1
  have hU2 : (hM.eigenvectorUnitary : Matrix I I ℂ) * (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hM.eigenvectorUnitary.2.2
  have hsp := spectral_decomp_mat hM
  generalize (hM.eigenvectorUnitary : Matrix I I ℂ) = U at hU1 hU2 hsp
  have hmap_mul : ∀ (A B : Matrix I I ℂ), A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) = (A * B).map (starRingEnd ℂ) :=
    fun A B => by ext i k; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_ct : ∀ (A : Matrix I I ℂ), (A.map (starRingEnd ℂ))ᴴ = (Aᴴ).map (starRingEnd ℂ) :=
    fun A => by ext j i; simp [Matrix.conjTranspose_apply]
  have h1map : (1 : Matrix I I ℂ).map (starRingEnd ℂ) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hU'1 : (U.map (starRingEnd ℂ))ᴴ * U.map (starRingEnd ℂ) = 1 := by
    rw [hmap_ct, hmap_mul, hU1, h1map]
  have hU'2 : U.map (starRingEnd ℂ) * (U.map (starRingEnd ℂ))ᴴ = 1 := by
    rw [hmap_ct, hmap_mul, hU2, h1map]
  have hdiag : Uᴴ * M * U = Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
    calc Uᴴ * M * U = Uᴴ * (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ) * U := by rw [← hsp]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hMmap : M.map (starRingEnd ℂ) = Mᵀ := by
    ext i j; have := congrFun (congrFun hM.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def] using this
  have hDmap : (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).map (starRingEnd ℂ) =
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag' : (U.map (starRingEnd ℂ))ᴴ * Mᵀ * U.map (starRingEnd ℂ) =
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
    rw [← hMmap, hmap_ct, hmap_mul, hmap_mul, hdiag, hDmap]
  have hM' : Mᵀ.IsHermitian := by
    ext i j; have := congrFun (congrFun hM.eq j) i; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  have hstep1 : vnEntropyNat ((U.map (starRingEnd ℂ))ᴴ * Mᵀ * ((U.map (starRingEnd ℂ))ᴴ)ᴴ) = vnEntropyNat Mᵀ :=
    vnEntropyNat_unitary_conj hM' (by simpa [Matrix.conjTranspose_conjTranspose] using hU'1)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU'2)
  have hstep2 : vnEntropyNat (Uᴴ * M * (Uᴴ)ᴴ) = vnEntropyNat M :=
    vnEntropyNat_unitary_conj hM (by simpa [Matrix.conjTranspose_conjTranspose] using hU1)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU2)
  rw [Matrix.conjTranspose_conjTranspose] at hstep1 hstep2
  rw [← hstep1, hdiag', ← hdiag, hstep2]

private lemma hermitian_quad_im_zero {I : Type*} [Fintype I] {M : Matrix I I ℂ}
    (hM : M.IsHermitian) (v : I → ℂ) : (star v ⬝ᵥ M.mulVec v).im = 0 := by
  have hconj : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (M j i) = M i j := by
      have := congrFun (congrFun hM.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]; ring
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma quad_ge_min_eig {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} {μ0 : ℝ} (hM : IsStrictlyPos M)
    (hmin : ∀ i : I, μ0 ≤ hM.1.1.eigenvalues i) (v : I → ℂ) :
    μ0 * (∑ i : I, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ M.mulVec v).re := by
  have hsp := spectral_decomp_mat hM.1.1
  have hU2 : (hM.1.1.eigenvectorUnitary : Matrix I I ℂ) * (hM.1.1.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hM.1.1.eigenvectorUnitary.2.2
  generalize (hM.1.1.eigenvectorUnitary : Matrix I I ℂ) = U at hsp hU2
  have hsw : ∀ (A : Matrix I I ℂ) (x y : I → ℂ), star x ⬝ᵥ A.mulVec y = star (Aᴴ.mulVec x) ⬝ᵥ y := fun A x y => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h1' : (star v ⬝ᵥ M.mulVec v).re = ∑ k : I, hM.1.1.eigenvalues k * ‖(Uᴴ.mulVec v) k‖ ^ 2 := by
    have hdot : star v ⬝ᵥ M.mulVec v = ∑ k : I, (hM.1.1.eigenvalues k : ℂ) * ((‖(Uᴴ.mulVec v) k‖ ^ 2 : ℝ) : ℂ) := by
      have hMv : M.mulVec v = U.mulVec ((Matrix.diagonal (fun i => (hM.1.1.eigenvalues i : ℂ))).mulVec (Uᴴ.mulVec v)) := by
        calc M.mulVec v = ((U * Matrix.diagonal (fun i => (hM.1.1.eigenvalues i : ℂ))) * Uᴴ).mulVec v :=
              congrArg (fun A => A.mulVec v) hsp
          _ = (U * Matrix.diagonal (fun i => (hM.1.1.eigenvalues i : ℂ))).mulVec (Uᴴ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = U.mulVec ((Matrix.diagonal (fun i => (hM.1.1.eigenvalues i : ℂ))).mulVec (Uᴴ.mulVec v)) := (Matrix.mulVec_mulVec _ _ _).symm
      rw [hMv, hsw U v _]
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hn : star ((Uᴴ.mulVec v) k) * (Uᴴ.mulVec v) k = ((‖(Uᴴ.mulVec v) k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star ((Uᴴ.mulVec v) k) * ((hM.1.1.eigenvalues k : ℂ) * (Uᴴ.mulVec v) k)
          = (hM.1.1.eigenvalues k : ℂ) * (star ((Uᴴ.mulVec v) k) * (Uᴴ.mulVec v) k) := by ring
        _ = _ := by rw [hn]
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm : ∑ k : I, ‖(Uᴴ.mulVec v) k‖ ^ 2 = ∑ i : I, ‖v i‖ ^ 2 := by
    have hd : star (Uᴴ.mulVec v) ⬝ᵥ Uᴴ.mulVec v = star v ⬝ᵥ v := by
      calc star (Uᴴ.mulVec v) ⬝ᵥ Uᴴ.mulVec v
          = star v ⬝ᵥ U.mulVec (Uᴴ.mulVec v) := (hsw U v (Uᴴ.mulVec v)).symm
        _ = star v ⬝ᵥ (U * Uᴴ).mulVec v := by rw [Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ v := by rw [hU2, Matrix.one_mulVec]
    have hre := congrArg Complex.re hd
    simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
    have hn : ∀ w : I → ℂ, ∀ k, (star (w k) * w k).re = ‖w k‖ ^ 2 := fun w k => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hn] at hre; exact hre
  rw [h1', ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmin k) (sq_nonneg _)

/-! ### Section 1: Theorem 5, Part 1 — Channel-Level Paired Eigenstate Recovery Gap & Zero-`Q^{(1)}` -/

private lemma stinespring_pure_marginals {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (V : Matrix (B × E) A ℂ) (ψ : A → ℂ) :
    let φ := Matrix.vecMulVec ψ (star ψ)
    (stinespringOut V φ).PosSemidef ∧ (stinespringEnv V φ).PosSemidef ∧
      vnEntropyNat (stinespringOut V φ) = vnEntropyNat (stinespringEnv V φ) := by
  let φ := Matrix.vecMulVec ψ (star ψ)
  let M : Matrix B E ℂ := Matrix.of fun b e => ∑ a : A, V (b, e) a * ψ a
  change (stinespringOut V φ).PosSemidef ∧ (stinespringEnv V φ).PosSemidef ∧
    vnEntropyNat (stinespringOut V φ) = vnEntropyNat (stinespringEnv V φ)
  have hB : stinespringOut V φ = M * Mᴴ := by
    ext b₁ b₂
    simp only [stinespringOut, partialTraceRight, φ, M, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
  have hE : (stinespringEnv V φ)ᵀ = Mᴴ * M := by
    ext e₁ e₂
    simp only [stinespringEnv, Matrix.transpose_apply, φ, M, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
  have hEpsd : (stinespringEnv V φ).PosSemidef := by
    simpa [← hE, Matrix.transpose_transpose] using
      fb_posSemidef_transpose (fb_posSemidef_conjTranspose_mul M)
  refine ⟨hB.symm ▸ fb_posSemidef_mul_conjTranspose M, hEpsd, ?_⟩
  rw [hB, vnEntropyNat_mul_conjTranspose_eq M, ← hE, fb_vnEntropyNat_transpose hEpsd.1]

/-- On a pure-state ensemble the two pure-output entropies agree, so their
Holevo difference is the coherent information of the average input. -/
theorem stinespring_coherentInfo_holevo_of_pure {A B E X : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype X] (V : Matrix (B × E) A ℂ) (w : X → ℝ) (ψ : X → A → ℂ) (hw : ∀ x, 0 ≤ w x) :
    let φ := fun x => Matrix.vecMulVec (ψ x) (star (ψ x))
    coherentInfoNat (stinespringOut V) (stinespringEnv V) (∑ x, (w x : ℂ) • φ x) =
      holevoNat w (fun x => stinespringOut V (φ x)) -
        holevoNat w (fun x => stinespringEnv V (φ x)) := by
  let φ := fun x => Matrix.vecMulVec (ψ x) (star (ψ x))
  let ρ := ∑ x, (w x : ℂ) • φ x
  change coherentInfoNat (stinespringOut V) (stinespringEnv V) ρ =
    holevoNat w (fun x => stinespringOut V (φ x)) -
      holevoNat w (fun x => stinespringEnv V (φ x))
  have hPure (x : X) := stinespring_pure_marginals V (ψ x)
  have hB_lin : ∑ x, (w x : ℂ) • stinespringOut V (φ x) = stinespringOut V ρ := by
    ext i j
    simp only [ρ, stinespringOut, partialTraceRight, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hE_lin : ∑ x, (w x : ℂ) • stinespringEnv V (φ x) = stinespringEnv V ρ := by
    ext i j
    simp only [ρ, stinespringEnv, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hholB := holevoNat_eq_vnEntropyNat hw (fun x => (hPure x).1)
  have hholE := holevoNat_eq_vnEntropyNat hw (fun x => (hPure x).2.1)
  rw [hB_lin] at hholB
  rw [hE_lin] at hholE
  have hsum_ent : (∑ x, w x * vnEntropyNat (stinespringOut V (φ x))) =
      ∑ x, w x * vnEntropyNat (stinespringEnv V (φ x)) :=
    Finset.sum_congr rfl fun x _ => by rw [(hPure x).2.2]
  unfold coherentInfoNat
  linarith

/-- If coherent information is nonpositive on every input, zero is actually attained. -/
theorem stinespring_coherentInfo_max_zero {A B E : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (V : Matrix (B × E) A ℂ)
    (hle : ∀ ρ, IsDensityMatrix ρ →
      coherentInfoNat (stinespringOut V) (stinespringEnv V) ρ ≤ 0) :
    IsGreatest {c : ℝ | ∃ ρ, IsDensityMatrix ρ ∧
      coherentInfoNat (stinespringOut V) (stinespringEnv V) ρ = c} 0 := by
  let a : A := Classical.arbitrary A
  let ψ : A → ℂ := Pi.single a 1
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hρ : IsDensityMatrix ρ := by
    refine ⟨vecMulVec_posSemidef ψ, ?_⟩
    simp [ρ, ψ, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.single_apply]
  refine ⟨⟨ρ, hρ, ?_⟩, ?_⟩
  · exact sub_eq_zero.mpr (stinespring_pure_marginals V ψ).2.2
  · rintro c ⟨X, hX, rfl⟩
    exact hle X hX

/-- Every density input is pure in dimension one. -/
theorem stinespring_coherentInfo_subsingleton_input {A B E : Type*}
    [Fintype A] [DecidableEq A] [Subsingleton A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (V : Matrix (B × E) A ℂ) {ρ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) :
    coherentInfoNat (stinespringOut V) (stinespringEnv V) ρ = 0 := by
  let a : A := Classical.arbitrary A
  let ψ : A → ℂ := Pi.single a 1
  have hdiag : ρ a a = 1 := by
    have hTrace := hρ.2
    change (∑ i, ρ i i) = 1 at hTrace
    rw [Finset.sum_eq_single a] at hTrace
    · exact hTrace
    · intro i _ hi
      exact (hi (Subsingleton.elim i a)).elim
    · simp
  have hPure : ρ = Matrix.vecMulVec ψ (star ψ) := by
    ext i j
    rw [Subsingleton.elim i a, Subsingleton.elim j a]
    simp [ψ, Matrix.vecMulVec_apply, hdiag]
  rw [hPure]
  exact sub_eq_zero.mpr (stinespring_pure_marginals V ψ).2.2

/-- Operator-level paired eigenstate hypothesis Eq. (38) for a channel pair `(chB, chE)`:
for any two orthogonal pure states `|ψ_i⟩⟨ψ_i|, |ψ_j⟩⟨ψ_j|`, `chB(φ_j) ⪰ μ chB(φ_i)` and there
exists a POVM element `0 ⪯ P ⪯ 1` with `Re Tr(P chE(φ_i)) ≥ γ` and `Re Tr(P chE(φ_j)) = 0`. -/
def PairedEigenstateHyp {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (chB : Matrix A A ℂ → Matrix B B ℂ) (chE : Matrix A A ℂ → Matrix E E ℂ)
    (μ γ : ℝ) : Prop :=
  ∀ (ψi ψj : A → ℂ), star ψi ⬝ᵥ ψi = 1 → star ψj ⬝ᵥ ψj = 1 → star ψi ⬝ᵥ ψj = 0 →
    let φi := Matrix.vecMulVec ψi (star ψi)
    let φj := Matrix.vecMulVec ψj (star ψj)
    (chB φj - (μ : ℂ) • chB φi).PosSemidef ∧
    ∃ P : Matrix E E ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      γ ≤ (P * chE φi).trace.re ∧ (P * chE φj).trace.re = 0

/-- An orthogonal pair forces the success threshold of the paired measurement
to be at most one. The dimension-one case is handled by purity. -/
theorem pairedEigenstate_gamma_le_one {A B E : Type*} [Fintype A] [DecidableEq A] [Nontrivial A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {V : Matrix (B × E) A ℂ} (hV : Vᴴ * V = 1) {μ γ : ℝ}
    (hpair : PairedEigenstateHyp (stinespringOut V) (stinespringEnv V) μ γ) :
    γ ≤ 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne A
  let ψ : A → ℂ := Pi.single i 1
  let ξ : A → ℂ := Pi.single j 1
  have hψ : star ψ ⬝ᵥ ψ = 1 := by simp [ψ, dotProduct, Pi.single_apply]
  have hξ : star ξ ⬝ᵥ ξ = 1 := by simp [ξ, dotProduct, Pi.single_apply]
  have horth : star ψ ⬝ᵥ ξ = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i <;> simp [ψ, ξ, Pi.single_apply, hk, hij]
  obtain ⟨_, P, _, hP', hγ, _⟩ := hpair ψ ξ hψ hξ horth
  let φ := Matrix.vecMulVec ψ (star ψ)
  have hE := (stinespring_pure_marginals V ψ).2.1
  have htr : (stinespringEnv V φ).trace = 1 := by
    rw [(stinespring_trace_iso hV φ).2, vecMulVec_trace, hψ]
  have hprob := posSemidef_trace_mul_re_nonneg hP' hE
  change 0 ≤ ((1 - P) * stinespringEnv V φ).trace.re at hprob
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr,
    Complex.sub_re, Complex.one_re] at hprob
  exact hγ.trans (le_of_sub_nonneg hprob)

set_option maxRecDepth 1024 in
/-- The spectral ensemble has its actual eigenvalues as nonnegative weights,
including zero weights, and averages to the input density matrix. -/
theorem density_spectral_pure_ensemble {A : Type*} [Fintype A] [DecidableEq A]
    {ρ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) :
    let ψ : A → A → ℂ := fun i j => (hρ.1.isHermitian.eigenvectorUnitary : Matrix A A ℂ) j i
    let φ := fun i => Matrix.vecMulVec (ψ i) (star (ψ i))
    let w := hρ.1.isHermitian.eigenvalues
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, IsDensityMatrix (φ i)) ∧
      ρ = ∑ i, (w i : ℂ) • φ i := by
  let hH := hρ.1.isHermitian
  let ψ : A → A → ℂ := fun i j => (hH.eigenvectorUnitary : Matrix A A ℂ) j i
  let φ := fun i => Matrix.vecMulVec (ψ i) (star (ψ i))
  let w := hH.eigenvalues
  have hψ (i : A) : star (ψ i) ⬝ᵥ ψ i = 1 := eigenvec_norm_one hH i
  have hφ (i : A) : IsDensityMatrix (φ i) :=
    ⟨vecMulVec_posSemidef (ψ i), by rw [show φ i = Matrix.vecMulVec (ψ i) (star (ψ i)) by rfl,
      vecMulVec_trace, hψ]⟩
  have hSpec : ρ = ∑ i, (w i : ℂ) • φ i := by
    have hst := spectral_decomp_mat hH
    ext a b
    have hab := congrFun (congrFun hst a) b
    rw [hab]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, φ, Matrix.vecMulVec_apply, Pi.star_apply, ψ, w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSum : ∑ i, w i = 1 := by
    have htr := congrArg Matrix.trace hSpec
    rw [hρ.2, Matrix.trace_sum] at htr
    have ht (i : A) : ((w i : ℂ) • φ i).trace = (w i : ℂ) := by
      rw [Matrix.trace_smul, smul_eq_mul, (hφ i).2, mul_one]
    simp_rw [ht, ← Complex.ofReal_sum] at htr
    exact (Complex.ofReal_injective htr).symm
  exact ⟨hρ.1.eigenvalues_nonneg, hSum, hφ, hSpec⟩

set_option maxRecDepth 1024 in
/-- **Theorem 5, Part 1a (Channel-level paired eigenstate recovery gap, Eq. (39))**:
For any channel pair `(chB, chE)` induced by a Stinespring isometry `V` (`Vᴴ * V = 1`),
satisfying `PairedEigenstateHyp chB chE μ γ` (`μ > 0, γ ≥ 0`) and `JungeUniversalRecoveryHyp chB chE ρ`,
every density matrix `ρ` with largest eigenvalue `≤ lam` satisfies
`coherentInfoNat chB chE ρ ≤ -(μ * γ / (2 * (1 + μ))) * (1 - lam)`. -/
theorem thm_finite_block_paired_gap_channel {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {V : Matrix (B × E) A ℂ} (hV : Vᴴ * V = 1)
    {μ γ lam : ℝ} (hμ : 0 < μ) (hγ : 0 ≤ γ)
    {ρ : Matrix A A ℂ} (hρ_dm : IsDensityMatrix ρ)
    (hlam : ∀ i : A, hρ_dm.1.1.eigenvalues i ≤ lam)
    (hpair : PairedEigenstateHyp (stinespringOut V) (stinespringEnv V) μ γ)
    (hjunge : JungeUniversalRecoveryHyp (stinespringOut V) (stinespringEnv V) ρ) :
    coherentInfoNat (stinespringOut V) (stinespringEnv V) ρ ≤
      -(μ * γ / (2 * (1 + μ))) * (1 - lam) := by
  have hH := hρ_dm.1.1
  let ψ : A → A → ℂ := fun i j => (hH.eigenvectorUnitary : Matrix A A ℂ) j i
  let φ : A → Matrix A A ℂ := fun i => Matrix.vecMulVec (ψ i) (star (ψ i))
  let w : A → ℝ := hH.eigenvalues
  obtain ⟨hw0, hw1, hφ_dm, hρ_spec⟩ := density_spectral_pure_ensemble hρ_dm
  change (∀ i : A, 0 ≤ w i) at hw0
  change (∑ i : A, w i) = 1 at hw1
  change (∀ i : A, IsDensityMatrix (φ i)) at hφ_dm
  change ρ = ∑ i : A, (w i : ℂ) • φ i at hρ_spec
  have hψ_norm : ∀ i : A, star (ψ i) ⬝ᵥ ψ i = 1 := fun i => eigenvec_norm_one hH i
  have hψ_orth : ∀ i j : A, i ≠ j → star (ψ i) ⬝ᵥ ψ j = 0 := fun i j hij => by
    have hU := hH.eigenvectorUnitary.2.1
    have h := congrFun (congrFun hU i) j
    simpa [ψ, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hij] using h
  have hPure (i : A) := stinespring_pure_marginals V (ψ i)
  have hB_psd : ∀ i : A, (stinespringOut V (φ i)).PosSemidef := fun i => (hPure i).1
  have hE_psd : ∀ i : A, (stinespringEnv V (φ i)).PosSemidef := fun i => (hPure i).2.1
  -- Express `coherentInfoNat` as `-∑_i w_i D_i` via `holevoNat_eq_vnEntropyNat`!
  let D : A → ℝ := fun i =>
    if 0 < w i then
      relEntNat (stinespringEnv V (φ i)) (stinespringEnv V ρ) -
      relEntNat (stinespringOut V (φ i)) (stinespringOut V ρ)
    else 0
  have hB_lin : ∑ i : A, (w i : ℂ) • stinespringOut V (φ i) = stinespringOut V ρ := by
    rw [hρ_spec]; ext b1 b2
    simp only [stinespringOut, partialTraceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hE_lin : ∑ i : A, (w i : ℂ) • stinespringEnv V (φ i) = stinespringEnv V ρ := by
    rw [hρ_spec]; ext e1 e2
    simp only [stinespringEnv, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hic_eq : coherentInfoNat (stinespringOut V) (stinespringEnv V) ρ = -(∑ i : A, w i * D i) := by
    have hinfo := stinespring_coherentInfo_holevo_of_pure V w ψ hw0
    change coherentInfoNat (stinespringOut V) (stinespringEnv V) (∑ i : A, (w i : ℂ) • φ i) =
      holevoNat w (fun i => stinespringOut V (φ i)) - holevoNat w (fun i => stinespringEnv V (φ i)) at hinfo
    rw [← hρ_spec] at hinfo
    rw [hinfo]
    unfold holevoNat
    rw [hB_lin, hE_lin, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_lt_of_le (hw0 i) with h0 | hpos
    · simp [← h0, D]
    · simp only [D, hpos, ↓reduceIte]; ring
  -- Verify `suppIncluded (φ i) ρ` when `w i > 0`, hence `D i ≥ 0` and the paired POVM bounds!
  have hsupp : ∀ i : A, 0 < w i → suppIncluded (φ i) ρ := by
    intro i hwi
    rw [hρ_spec]
    exact suppIncluded_positive_weight hw0 (fun k => vecMulVec_posSemidef (ψ k)) hwi
  have hD0 : ∀ i : A, 0 ≤ D i := fun i => by
    dsimp only [D]; split_ifs with hwi
    · have h := hjunge.traceDist_bound (φ i) (hφ_dm i) (hsupp i hwi)
      have hnn : 0 ≤ (1 / 4 : ℝ) * traceNorm (stinespringEnv V (φ i) - hjunge.R (stinespringOut V (φ i))) ^ 2 := by positivity
      linarith
    · exact le_rfl
  -- Apply `paired_eigenstate_recovery_gap` on the support `{i : A // 0 < w i}` (or directly on `A` with `D_ext`!)
  -- Even cleaner: restrict to `I := {i : A // 0 < w i}` so every `i ∈ I` has `0 < w i`!
  let I := { i : A // 0 < w i }
  have hsum_I_eq : ∀ f : A → ℝ, (∀ i, w i = 0 → f i = 0) → ∑ i : A, f i = ∑ i : I, f i.1 := fun f hf => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : A => 0 < w i)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : A => ¬ 0 < w i), f i = 0 :=
      Finset.sum_eq_zero fun i hi => hf i (le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hw0 i))
    rw [h0, add_zero]
    symm
    exact Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hw1_I : ∑ i : I, w i.1 = 1 := (hsum_I_eq w (fun _ h => h)).symm.trans hw1
  have hsum_I : ∑ i : A, w i * D i = ∑ i : I, w i.1 * D i.1 :=
    hsum_I_eq (fun i => w i * D i) (fun i hi => by simp [hi])
  rw [hic_eq, hsum_I]
  -- Check `hpair` hypothesis of `paired_eigenstate_recovery_gap` on `I`!
  -- Note: if `rj = 1` or `√(s ri) + √((1-s)(1-ri)) = 0`, we handle the boundary case via `traceDist_bound`!
  -- Actually `paired_eigenstate_recovery_gap` only needs `D i + D j ≥ μ γ / (1 + μ)`!
  -- Let's check: when `rj < 1` AND `√(s ri) + √((1-s)(1-ri)) > 0`, `povm_bound` gives it;
  -- when `rj = 1` or `√(s ri) + √((1-s)(1-ri)) = 0`, `traceDist_bound` gives `D j ≥ (1/4)(2 rj)^2 = 1` (since `E φ_j` has 0 on `P` while `R B φ_j` has `rj = 1` on `P`, so `‖E φ_j - R B φ_j‖_1 ≥ 2 rj = 2`, hence `D j ≥ 1 ≥ μ γ / (1 + μ)` when `γ ≤ 1`)!
  -- Even better: for `rj = 1`, `traceDist_bound` gives `D j ≥ (1/4) * (2)^2 = 1 ≥ μ γ / (1 + μ)`!
  -- Let's prove `hDij : ∀ i j : I, i ≠ j → μ * γ / (1 + μ) ≤ D i.1 + D j.1` directly (15 lines) and reuse the exact averaging!
  have hB_tr1 (i : A) : (stinespringOut V (φ i)).trace = 1 :=
    (stinespring_trace_iso hV (φ i)).1.trans (hφ_dm i).2
  have hE_tr1 (i : A) : (stinespringEnv V (φ i)).trace = 1 :=
    (stinespring_trace_iso hV (φ i)).2.trans (hφ_dm i).2
  have hDij : ∀ i j : I, i ≠ j → μ * γ / (1 + μ) ≤ D i.1 + D j.1 := by
    intro i j hij
    have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    obtain ⟨hdom, P, hP, h1P, hs_ge, hsj0⟩ := hpair (ψ i.1) (ψ j.1) (hψ_norm i.1) (hψ_norm j.1) (hψ_orth i.1 j.1 hij')
    set s := (P * stinespringEnv V (φ i.1)).trace.re
    set ri := (P * hjunge.R (stinespringOut V (φ i.1))).trace.re
    set rj := (P * hjunge.R (stinespringOut V (φ j.1))).trace.re
    have hs1 : s ≤ 1 := by
      have h1 : 0 ≤ ((1 - P) * stinespringEnv V (φ i.1)).trace.re :=
        posSemidef_trace_mul_re_nonneg h1P (hE_psd i.1)
      have heq : ((1 - P) * stinespringEnv V (φ i.1)).trace.re = 1 - s := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hE_tr1 i.1, Complex.sub_re, Complex.one_re]
      linarith
    have hR_psd : ∀ k : A, (hjunge.R (stinespringOut V (φ k))).PosSemidef := fun k => hjunge.R_pos _ (hB_psd k)
    have hR_tr1 : ∀ k : A, (hjunge.R (stinespringOut V (φ k))).trace = 1 := fun k => by rw [hjunge.R_tp, hB_tr1 k]
    have hri0 : 0 ≤ ri := posSemidef_trace_mul_re_nonneg hP (hR_psd i.1)
    have hri1 : ri ≤ 1 := by
      have h1 : 0 ≤ ((1 - P) * hjunge.R (stinespringOut V (φ i.1))).trace.re :=
        posSemidef_trace_mul_re_nonneg h1P (hR_psd i.1)
      have heq : ((1 - P) * hjunge.R (stinespringOut V (φ i.1))).trace.re = 1 - ri := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hR_tr1 i.1, Complex.sub_re, Complex.one_re]
      linarith
    have hrj0 : 0 ≤ rj := posSemidef_trace_mul_re_nonneg hP (hR_psd j.1)
    have hrj1 : rj ≤ 1 := by
      have h1 : 0 ≤ ((1 - P) * hjunge.R (stinespringOut V (φ j.1))).trace.re :=
        posSemidef_trace_mul_re_nonneg h1P (hR_psd j.1)
      have heq : ((1 - P) * hjunge.R (stinespringOut V (φ j.1))).trace.re = 1 - rj := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hR_tr1 j.1, Complex.sub_re, Complex.one_re]
      linarith
    have hdom_r : μ * ri ≤ rj := by
      have hpos : (hjunge.R (stinespringOut V (φ j.1) - (μ : ℂ) • stinespringOut V (φ i.1))).PosSemidef :=
        hjunge.R_pos _ hdom
      have htr : 0 ≤ (P * hjunge.R (stinespringOut V (φ j.1) - (μ : ℂ) • stinespringOut V (φ i.1))).trace.re :=
        posSemidef_trace_mul_re_nonneg hP hpos
      rw [map_sub, map_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr
      linarith
    -- First bound: `D i.1 ≥ (√s - √ri)^2` (if `√(s ri) + √((1-s)(1-ri)) > 0` by `povm_bound`, else `s = 1, ri = 0` or `s = 0, ri = 1` by `traceDist_bound`)!
    have hDi : (Real.sqrt s - Real.sqrt ri) ^ 2 ≤ D i.1 := by
      have hDi_eq : D i.1 = relEntNat (stinespringEnv V (φ i.1)) (stinespringEnv V ρ) -
          relEntNat (stinespringOut V (φ i.1)) (stinespringOut V ρ) := if_pos i.2
      rw [hDi_eq]
      by_cases hfpos : 0 < Real.sqrt (s * ri) + Real.sqrt ((1 - s) * (1 - ri))
      · have hp := hjunge.povm_bound (φ i.1) (hφ_dm i.1) (hsupp i.1 i.2) P hP h1P hfpos
        have hlog := neg_log_ge_one_sub hfpos
        have hs0 : 0 ≤ s := le_trans hγ hs_ge
        have hsq : 2 * (1 - (Real.sqrt (s * ri) + Real.sqrt ((1 - s) * (1 - ri)))) =
            (Real.sqrt s - Real.sqrt ri) ^ 2 + (Real.sqrt (1 - s) - Real.sqrt (1 - ri)) ^ 2 := by
          rw [Real.sqrt_mul hs0, Real.sqrt_mul (by linarith : 0 ≤ 1 - s)]
          linear_combination -(Real.sq_sqrt hs0) - (Real.sq_sqrt hri0) -
            (Real.sq_sqrt (show 0 ≤ 1 - s by linarith)) - (Real.sq_sqrt (show 0 ≤ 1 - ri by linarith))
        linarith [sq_nonneg (Real.sqrt (1 - s) - Real.sqrt (1 - ri))]
      · -- Boundary: `√(s ri) = 0` and `√((1-s)(1-ri)) = 0`, so `|s - ri| = 1`, hence `‖E φ_i - R B φ_i‖_1 ≥ 2` and `D i ≥ 1 ≥ (√s - √ri)^2`!
        have hs0 : 0 ≤ s := le_trans hγ hs_ge
        have h1 : Real.sqrt (s * ri) = 0 := by
          nlinarith [Real.sqrt_nonneg (s * ri), Real.sqrt_nonneg ((1 - s) * (1 - ri))]
        have h2 : Real.sqrt ((1 - s) * (1 - ri)) = 0 := by
          nlinarith [Real.sqrt_nonneg (s * ri), Real.sqrt_nonneg ((1 - s) * (1 - ri))]
        have h1' : s * ri = 0 := by
          have := congrArg (· ^ 2) h1; rwa [Real.sq_sqrt (mul_nonneg hs0 hri0), zero_pow (by norm_num)] at this
        have h2' : (1 - s) * (1 - ri) = 0 := by
          have := congrArg (· ^ 2) h2; rwa [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith)), zero_pow (by norm_num)] at this
        have hdiff1 : |s - ri| = 1 := by
          rcases mul_eq_zero.mp h1' with hs0' | hri0'
          · rcases mul_eq_zero.mp h2' with h1s | h1r
            · linarith
            · rw [hs0', show ri = 1 by linarith]; norm_num
          · rcases mul_eq_zero.mp h2' with h1s | h1r
            · rw [hri0', show s = 1 by linarith]; norm_num
            · linarith
        have htd := hjunge.traceDist_bound (φ i.1) (hφ_dm i.1) (hsupp i.1 i.2)
        have htn : 2 ≤ traceNorm (stinespringEnv V (φ i.1) - hjunge.R (stinespringOut V (φ i.1))) := by
          -- Test against `2 P - 1`: `-1 ≤ 2 P - 1 ≤ 1`!
          have hlo : (1 + ((2 : ℂ) • P - 1)).PosSemidef := by
            have heq : (1 : Matrix E E ℂ) + ((2 : ℂ) • P - 1) = (2 : ℂ) • P := by abel
            rw [heq]; exact hP.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
          have hhi : (1 - ((2 : ℂ) • P - 1)).PosSemidef := by
            have heq : (1 : Matrix E E ℂ) - ((2 : ℂ) • P - 1) = (2 : ℂ) • (1 - P) := by
              ext a b; simp; ring
            rw [heq]; exact h1P.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
          have hHsub : (stinespringEnv V (φ i.1) - hjunge.R (stinespringOut V (φ i.1))).IsHermitian := by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (hE_psd i.1).1.eq, (hR_psd i.1).1.eq]
          have hbd := abs_trace_re_mul_le_traceNorm hHsub hlo hhi
          have hval : (((2 : ℂ) • P - 1) * (stinespringEnv V (φ i.1) - hjunge.R (stinespringOut V (φ i.1)))).trace.re =
              2 * (s - ri) := by
            rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub,
              Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, hE_tr1 i.1, hR_tr1 i.1,
              sub_self, sub_zero, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
              Complex.sub_re]
          rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdiff1, mul_one] at hbd
          exact hbd
        have hsq_le : (Real.sqrt s - Real.sqrt ri) ^ 2 ≤ 1 := by
          have h1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
          have h2 : Real.sqrt ri ≤ 1 := Real.sqrt_le_one.mpr hri1
          nlinarith [Real.sqrt_nonneg s, Real.sqrt_nonneg ri]
        nlinarith [htd, htn]
    -- Second bound: `D j.1 ≥ μ * ri` (via `povm_bound` if `rj < 1`, else `traceDist_bound` gives `D j.1 ≥ 1 ≥ rj ≥ μ * ri`)!
    have hDj : μ * ri ≤ D j.1 := by
      have hDj_eq : D j.1 = relEntNat (stinespringEnv V (φ j.1)) (stinespringEnv V ρ) -
          relEntNat (stinespringOut V (φ j.1)) (stinespringOut V ρ) := if_pos j.2
      rw [hDj_eq]
      by_cases hrj_lt : rj < 1
      · have hfpos : 0 < Real.sqrt ((P * stinespringEnv V (φ j.1)).trace.re * rj) +
            Real.sqrt ((1 - (P * stinespringEnv V (φ j.1)).trace.re) * (1 - rj)) := by
          rw [hsj0]; simp only [zero_mul, Real.sqrt_zero, sub_zero, one_mul, zero_add]
          exact Real.sqrt_pos.mpr (by linarith)
        have hp := hjunge.povm_bound (φ j.1) (hφ_dm j.1) (hsupp j.1 j.2) P hP h1P hfpos
        rw [hsj0] at hp
        simp only [zero_mul, Real.sqrt_zero, sub_zero, one_mul, zero_add] at hp
        have hlog : -2 * Real.log (Real.sqrt (1 - rj)) = -Real.log (1 - rj) := by
          rw [Real.log_sqrt (by linarith)]; ring
        have hge := neg_log_ge_one_sub (by linarith : 0 < 1 - rj)
        linarith
      · have hrj_eq : rj = 1 := le_antisymm hrj1 (not_lt.mp hrj_lt)
        have htd := hjunge.traceDist_bound (φ j.1) (hφ_dm j.1) (hsupp j.1 j.2)
        have hlo : (1 + ((2 : ℂ) • P - 1)).PosSemidef := by
          have heq : (1 : Matrix E E ℂ) + ((2 : ℂ) • P - 1) = (2 : ℂ) • P := by abel
          rw [heq]; exact hP.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
        have hhi : (1 - ((2 : ℂ) • P - 1)).PosSemidef := by
          have heq : (1 : Matrix E E ℂ) - ((2 : ℂ) • P - 1) = (2 : ℂ) • (1 - P) := by
            ext a b; simp; ring
          rw [heq]; exact h1P.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
        have hHsub : (stinespringEnv V (φ j.1) - hjunge.R (stinespringOut V (φ j.1))).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (hE_psd j.1).1.eq, (hR_psd j.1).1.eq]
        have hbd := abs_trace_re_mul_le_traceNorm hHsub hlo hhi
        have hval : (((2 : ℂ) • P - 1) * (stinespringEnv V (φ j.1) - hjunge.R (stinespringOut V (φ j.1)))).trace.re =
            -2 := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub,
            Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, hE_tr1 j.1, hR_tr1 j.1,
            sub_self, sub_zero, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
            Complex.sub_re, hsj0, show (P * hjunge.R (stinespringOut V (φ j.1))).trace.re = rj from rfl, hrj_eq]
          norm_num
        rw [hval] at hbd
        have htn : 2 ≤ traceNorm (stinespringEnv V (φ j.1) - hjunge.R (stinespringOut V (φ j.1))) := by
          simpa using hbd
        nlinarith [htd, htn, hdom_r, hrj_eq]
    have hmin := paired_min_bound hγ hs_ge hri0 hμ
    linarith
  -- Average `hDij` over ordered distinct pairs `(i, j)` in `I`:
  have hsum_pairs : ∑ i : I, ∑ j : I, (if i ≠ j then w i.1 * w j.1 * (D i.1 + D j.1) else 0) ≤
      2 * ∑ i : I, w i.1 * D i.1 := by
    have hle : ∑ i : I, ∑ j : I, (if i ≠ j then w i.1 * w j.1 * (D i.1 + D j.1) else 0) ≤
        ∑ i : I, ∑ j : I, w i.1 * w j.1 * (D i.1 + D j.1) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (hw0 i.1) (hw0 j.1)) (add_nonneg (hD0 i.1) (hD0 j.1))
    have heq : ∑ i : I, ∑ j : I, w i.1 * w j.1 * (D i.1 + D j.1) = 2 * ∑ i : I, w i.1 * D i.1 := by
      have hs : ∀ i j : I, w i.1 * w j.1 * (D i.1 + D j.1) = (w i.1 * D i.1) * w j.1 + w i.1 * (w j.1 * D j.1) :=
        fun i j => by ring
      simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1_I, mul_one, one_mul]; ring
    linarith
  have hsum_lb : (μ * γ / (1 + μ)) * (1 - lam) ≤
      ∑ i : I, ∑ j : I, (if i ≠ j then w i.1 * w j.1 * (D i.1 + D j.1) else 0) := by
    have h1 : (μ * γ / (1 + μ)) * ∑ i : I, ∑ j : I, (if i ≠ j then w i.1 * w j.1 else 0) ≤
        ∑ i : I, ∑ j : I, (if i ≠ j then w i.1 * w j.1 * (D i.1 + D j.1) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · nlinarith [hDij i j hij, mul_nonneg (hw0 i.1) (hw0 j.1)]
      · simp
    have h2 : 1 - lam ≤ ∑ i : I, ∑ j : I, (if i ≠ j then w i.1 * w j.1 else 0) := by
      have htot : ∑ i : I, ∑ j : I, (if i ≠ j then w i.1 * w j.1 else 0) + ∑ i : I, w i.1 ^ 2 = 1 := by
        have hsq : ∑ i : I, w i.1 ^ 2 = ∑ i : I, ∑ j : I, (if i = j then w i.1 * w j.1 else 0) :=
          Finset.sum_congr rfl fun i _ => by simp [Finset.sum_ite_eq, sq]
        rw [hsq, ← Finset.sum_add_distrib]
        have hc : ∀ i : I, (∑ j : I, if i ≠ j then w i.1 * w j.1 else 0) +
            (∑ j : I, if i = j then w i.1 * w j.1 else 0) = w i.1 * ∑ j : I, w j.1 := fun i => by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
        simp_rw [hc, hw1_I, mul_one, hw1_I]
      have hsq_le : ∑ i : I, w i.1 ^ 2 ≤ lam := by
        calc ∑ i : I, w i.1 ^ 2 ≤ ∑ i : I, lam * w i.1 := Finset.sum_le_sum fun i _ => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hlam i.1) (hw0 i.1)
          _ = lam * ∑ i : I, w i.1 := (Finset.mul_sum _ _ _).symm
          _ = lam := by rw [hw1_I, mul_one]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
  have hdiv : μ * γ / (2 * (1 + μ)) * (1 - lam) = (μ * γ / (1 + μ) * (1 - lam)) / 2 := by
    have : 1 + μ ≠ 0 := by linarith
    field_simp [this]
  linarith

/-- **Theorem 5, Part 1b (Channel-level open zero-`Q^{(1)}` neighborhood)**:
If a perturbed `n`-copy channel `(M_n, M_n^c)` satisfies the convex-mixture Holevo upper bound
`χ_{M_n}(ρ) ≤ A χ_B(ρ) + (1 - A)(1 - λ) n ln C` and environment lower bound
`χ_{M_n^c}(ρ) ≥ T χ_E(ρ)` (with `A = (1 - 2e)^n ≤ T = (1 - e)^n`, `C = 2 d_B / β ≥ 2`),
and `0 ≤ e ≤ g_n / (4 n^2 ln C)` (where `g_n = μ γ / (2(1 + μ)) ≤ 1/2`), then
`coherentInfoNat M_n M_n^c ρ ≤ 0` for every density matrix `ρ`, so `singleLetterCoherentInfo M_n M_n^c ≤ 0`. -/
theorem thm_finite_block_zero_Q1_channel {A B E E' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {V : Matrix (B × E) A ℂ} (hV : Vᴴ * V = 1)
    {M_n : Matrix A A ℂ → Matrix B B ℂ} {M_nc : Matrix A A ℂ → Matrix E' E' ℂ}
    {n : ℕ} {μ γ C e : ℝ}
    (hn : 1 ≤ n) (hμ : 0 < μ) (hγ : 0 < γ) (hg_le : μ * γ / (2 * (1 + μ)) ≤ 1 / 2)
    (hC : 2 ≤ C) (he0 : 0 ≤ e)
    (he_le : e ≤ (μ * γ / (2 * (1 + μ))) / (4 * (n : ℝ) ^ 2 * Real.log C))
    (hpair : PairedEigenstateHyp (stinespringOut V) (stinespringEnv V) μ γ)
    (hjunge : ∀ ρ : Matrix A A ℂ, IsDensityMatrix ρ →
      JungeUniversalRecoveryHyp (stinespringOut V) (stinespringEnv V) ρ)
    (hmix : ∀ (ρ : Matrix A A ℂ) (hρ : IsDensityMatrix ρ) (lam : ℝ),
      (∀ i, hρ.1.1.eigenvalues i ≤ lam) → (∃ i, hρ.1.1.eigenvalues i = lam) → lam ≤ 1 →
      coherentInfoNat M_n M_nc ρ ≤
        (1 - e) ^ n * coherentInfoNat (stinespringOut V) (stinespringEnv V) ρ +
        (1 - (1 - 2 * e) ^ n) * (1 - lam) * (n : ℝ) * Real.log C) :
    ∀ ρ : Matrix A A ℂ, IsDensityMatrix ρ → coherentInfoNat M_n M_nc ρ ≤ 0 := by
  intro ρ hρ
  set g_n := μ * γ / (2 * (1 + μ))
  have hg0 : 0 < g_n := by positivity
  obtain ⟨_, hT_gt, _, hpref_neg⟩ := open_zero_Q1_neighborhood hn hg0 hg_le hC he0 he_le
  -- Choose `lam := max_i λ_i(ρ) ≤ 1` (if `A` is empty, `IsDensityMat ρ` is impossible since `Tr ρ = 1`).
  have hne : Nonempty A := by
    by_contra h
    haveI : IsEmpty A := not_nonempty_iff.mp h
    have htr := hρ.2
    simp [Matrix.trace] at htr
  let s : Finset ℝ := Finset.univ.image hρ.1.1.eigenvalues
  set lam := s.max' (Finset.univ_nonempty.image _)
  have hlam : ∀ i : A, hρ.1.1.eigenvalues i ≤ lam := fun i =>
    Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hlamAttained : ∃ i : A, hρ.1.1.eigenvalues i = lam := by
    rcases Finset.mem_image.mp (Finset.max'_mem s (Finset.univ_nonempty.image _)) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hlam1 : lam ≤ 1 := by
    obtain ⟨i0, hi0⟩ := hlamAttained
    have hsum : ∑ i : A, hρ.1.1.eigenvalues i = 1 := by
      have h := hρ.2.symm.trans hρ.1.1.trace_eq_sum_eigenvalues
      simpa [Complex.re_sum] using congrArg Complex.re h.symm
    have hle := Finset.single_le_sum (f := hρ.1.1.eigenvalues)
      (fun i _ => hρ.1.eigenvalues_nonneg i) (Finset.mem_univ i0)
    linarith only [hi0, hsum, hle]
  have hgap := thm_finite_block_paired_gap_channel hV hμ hγ.le hρ hlam hpair (hjunge ρ hρ)
  have hmix_ρ := hmix ρ hρ lam hlam hlamAttained hlam1
  have hT_pos : 0 < (1 - e) ^ n := by linarith
  have h1 : (1 - e) ^ n * coherentInfoNat (stinespringOut V) (stinespringEnv V) ρ ≤
      (1 - e) ^ n * (-g_n * (1 - lam)) :=
    mul_le_mul_of_nonneg_left hgap hT_pos.le
  have h2 : (1 - e) ^ n * (-g_n * (1 - lam)) + (1 - (1 - 2 * e) ^ n) * (1 - lam) * (n : ℝ) * Real.log C =
      (1 - lam) * (-(1 - e) ^ n * g_n + (1 - (1 - 2 * e) ^ n) * (n : ℝ) * Real.log C) := by ring
  have h3 : (1 - lam) * (-(1 - e) ^ n * g_n + (1 - (1 - 2 * e) ^ n) * (n : ℝ) * Real.log C) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hpref_neg.le
  linarith

/-! ### Section 2: Theorem 5, Part 3 — Operator-Level Doeblin Contraction & Less-Noisy Neighborhood -/

/-- **Theorem 5, Part 3a (Operator-level BKM floor bound)**:
If `B_α(ρ) ⪰ μ_0 • 1` (`μ_0 > 0`) for all `ρ ∈ D(A)`, then for any two density matrices `ρ, σ`
with `IsStrictlyPos (B_α ρ)` and `IsStrictlyPos (B_α σ)`:
`relEntNat (B_α ρ) (B_α σ) ≤ (1 / (2 * μ_0)) * traceNorm (ρ - σ) ^ 2`
(via the integral identity `relEntNat_eq_bkm_integral` and `bkm_floor_bound`). -/
theorem relEntNat_floor_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S1 S0 : Matrix I I ℂ} {μ0 : ℝ} (hμ0 : 0 < μ0)
    (h1 : IsStrictlyPos S1) (h0 : IsStrictlyPos S0)
    (h1tr : S1.trace = 1) (h0tr : S0.trace = 1)
    (hmin0 : ∀ i : I, μ0 ≤ h0.1.1.eigenvalues i)
    (hmin1 : ∀ i : I, μ0 ≤ h1.1.1.eigenvalues i) :
    relEntNat S1 S0 ≤ (1 / (2 * μ0)) * traceNorm (S1 - S0) ^ 2 := by
  have hX_H : (S1 - S0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, h1.1.1.eq, h0.1.1.eq]
  have hω_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsStrictlyPos (((1 - t : ℝ) : ℂ) • S0 + (t : ℂ) • S1) := by
    intro t ht
    have h1t : ((1 - t : ℝ) : ℂ) = 1 - (t : ℂ) := by push_cast; rfl
    have hmat_eq : ((1 - t : ℝ) : ℂ) • S0 + (t : ℂ) • S1 = (1 - (t : ℂ)) • S0 + (t : ℂ) • S1 := by rw [h1t]
    rw [hmat_eq]
    have hq : ∀ v : I → ℂ, μ0 * (∑ i : I, ‖v i‖ ^ 2) ≤
        (star v ⬝ᵥ ((1 - (t : ℂ)) • S0 + (t : ℂ) • S1).mulVec v).re := fun v => by
      have h0' := quad_ge_min_eig h0 hmin0 v
      have h1' := quad_ge_min_eig h1 hmin1 v
      have hsplit : (star v ⬝ᵥ ((1 - (t : ℂ)) • S0 + (t : ℂ) • S1).mulVec v).re =
          (1 - t) * (star v ⬝ᵥ S0.mulVec v).re + t * (star v ⬝ᵥ S1.mulVec v).re := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re]
        rw [← h1t, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsplit]
      nlinarith [ht.1, ht.2]
    have hHω : ((1 - (t : ℂ)) • S0 + (t : ℂ) • S1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, h0.1.1.eq, h1.1.1.eq]
      have h1ts : star (1 - (t : ℂ)) = 1 - (t : ℂ) := by simp
      rw [h1ts, Complex.star_def, Complex.conj_ofReal]
    have hpsd : ((1 - (t : ℂ)) • S0 + (t : ℂ) • S1).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hHω, fun v => ?_⟩
      rw [Complex.le_def]
      exact ⟨le_trans (mul_nonneg hμ0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hq v),
        (hermitian_quad_im_zero hHω v).symm⟩
    refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
    have hpos : 0 < ∑ i : I, ‖v i‖ ^ 2 := by
      have ⟨i0, hi0⟩ : ∃ i : I, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_pos (norm_pos_iff.mpr hi0)⟩
    exact lt_of_lt_of_le (mul_pos hμ0 hpos) (hq v)
  -- Pointwise BKM bound `bkmMetric (S1 - S0) ω(t) ≤ μ0⁻¹ * traceNorm (S1 - S0) ^ 2`!
  have hbkm_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      bkmMetric (S1 - S0) (((1 - t : ℝ) : ℂ) • S0 + (t : ℂ) • S1) ≤ μ0⁻¹ * traceNorm (S1 - S0) ^ 2 := by
    intro t ht
    have hω := hω_pos t ht
    have hHω := hω.1.1
    have h1t_eq : ((1 - t : ℝ) : ℂ) = 1 - (t : ℂ) := by push_cast; rfl
    have hmin_ω : ∀ i : I, μ0 ≤ hHω.eigenvalues i := fun i => by
      let w : I → ℂ := fun j => (hHω.eigenvectorUnitary : Matrix I I ℂ) j i
      have hw1 : star w ⬝ᵥ w = 1 := eigenvec_norm_one hHω i
      have hq : (star w ⬝ᵥ (((1 - t : ℝ) : ℂ) • S0 + (t : ℂ) • S1).mulVec w).re = hHω.eigenvalues i := by
        rw [eigenvec_mulVec hHω i, dotProduct_smul, hw1, smul_eq_mul, mul_one, Complex.ofReal_re]
      have hq_ge : μ0 ≤ (star w ⬝ᵥ (((1 - t : ℝ) : ℂ) • S0 + (t : ℂ) • S1).mulVec w).re := by
        have hsum1 : ∑ j : I, ‖w j‖ ^ 2 = 1 := by
          have hre := congrArg Complex.re hw1
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
          have hn : ∀ j, (star (w j) * w j).re = ‖w j‖ ^ 2 := fun j => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          simp_rw [hn] at hre; exact hre
        have hq0 : μ0 ≤ (star w ⬝ᵥ S0.mulVec w).re := by
          simpa [hsum1] using quad_ge_min_eig h0 hmin0 w
        have hq1 : μ0 ≤ (star w ⬝ᵥ S1.mulVec w).re := by
          simpa [hsum1] using quad_ge_min_eig h1 hmin1 w
        have hsplit : (star w ⬝ᵥ (((1 - t : ℝ) : ℂ) • S0 + (t : ℂ) • S1).mulVec w).re =
            (1 - t) * (star w ⬝ᵥ S0.mulVec w).re + t * (star w ⬝ᵥ S1.mulVec w).re := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
            Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hsplit]; nlinarith [ht.1, ht.2]
      linarith
    -- Now use `bkmMetric` definition: `∑_{j, k} |X'_{jk}|^2 / L(λ_j, λ_k) ≤ μ0⁻¹ * ∑_{j, k} |X'_{jk}|^2 = μ0⁻¹ * Tr(X^2) ≤ μ0⁻¹ * (traceNorm X)^2`!
    unfold bkmMetric; rw [dif_pos hHω]
    set U : Matrix I I ℂ := (hHω.eigenvectorUnitary : Matrix I I ℂ)
    set X' := Uᴴ * (S1 - S0) * U
    have hlog_ge : ∀ j k : I, μ0 ≤ logMean (hHω.eigenvalues j) (hHω.eigenvalues k) := fun j k =>
      le_trans (le_min (hmin_ω j) (hmin_ω k)) (min_le_logMean (hω.2 j) (hω.2 k))
    have hle1 : ∑ j : I, ∑ k : I, Complex.normSq (X' j k) / logMean (hHω.eigenvalues j) (hHω.eigenvalues k) ≤
        μ0⁻¹ * ∑ j : I, ∑ k : I, Complex.normSq (X' j k) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hμ0 (hlog_ge j k)) (Complex.normSq_nonneg _)
    have hfrob_eq : ∑ j : I, ∑ k : I, Complex.normSq (X' j k) = ∑ i : I, (hX_H.eigenvalues i) ^ 2 := by
      have h1' : ∑ j : I, ∑ k : I, Complex.normSq (X' j k) = (X'ᴴ * X').trace.re := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have h2' : (X'ᴴ * X').trace = ((S1 - S0) * (S1 - S0)).trace := by
        have hU1 : Uᴴ * U = 1 := hHω.eigenvectorUnitary.2.1
        have hU2 : U * Uᴴ = 1 := hHω.eigenvectorUnitary.2.2
        have hX'H : X'ᴴ = X' := by
          simp only [X', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX_H.eq, Matrix.mul_assoc]
        rw [hX'H]
        calc (X' * X').trace = (Uᴴ * ((S1 - S0) * (U * Uᴴ) * (S1 - S0)) * U).trace := by
              simp only [X', Matrix.mul_assoc]
          _ = (Uᴴ * ((S1 - S0) * (S1 - S0)) * U).trace := by rw [hU2, Matrix.mul_one]
          _ = ((S1 - S0) * (S1 - S0)).trace := by
              rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
      have h3' : ((S1 - S0) * (S1 - S0)).trace.re = ∑ i : I, (hX_H.eigenvalues i) ^ 2 := by
        have hsp := spectral_decomp_mat hX_H
        have hW1 : (hX_H.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hX_H.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
          hX_H.eigenvectorUnitary.2.1
        generalize (hX_H.eigenvectorUnitary : Matrix I I ℂ) = W at hsp hW1
        conv_lhs => rw [hsp]
        have hp : W * Matrix.diagonal (fun i => (hX_H.eigenvalues i : ℂ)) * Wᴴ *
            (W * Matrix.diagonal (fun i => (hX_H.eigenvalues i : ℂ)) * Wᴴ) =
            W * Matrix.diagonal (fun i => ((hX_H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Wᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul,
            ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases h : i = j <;> simp [h, sq]
        rw [hp, Matrix.trace_mul_cycle, hW1, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag, Complex.re_sum, ← Complex.ofReal_pow]
      rw [h1', h2', h3']
    have hsq_le : ∑ i : I, (hX_H.eigenvalues i) ^ 2 ≤ traceNorm (S1 - S0) ^ 2 := by
      unfold traceNorm; rw [dif_pos hX_H]
      have h1' : ∑ i : I, (hX_H.eigenvalues i) ^ 2 = ∑ i : I, |hX_H.eigenvalues i| ^ 2 := by
        simp_rw [sq_abs]
      rw [h1']
      -- `∑ a_i^2 ≤ (∑ a_i)^2` for `a_i ≥ 0`:
      have hnonneg : ∀ i : I, 0 ≤ |hX_H.eigenvalues i| := fun _ => abs_nonneg _
      have hsq_sum : (∑ i : I, |hX_H.eigenvalues i|) ^ 2 =
          ∑ i : I, |hX_H.eigenvalues i| ^ 2 +
          ∑ i : I, ∑ j : I, (if i ≠ j then |hX_H.eigenvalues i| * |hX_H.eigenvalues j| else 0) := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hsplit : ∀ i : I, ∑ j : I, |hX_H.eigenvalues i| * |hX_H.eigenvalues j| =
            |hX_H.eigenvalues i| ^ 2 + ∑ j : I, (if i ≠ j then |hX_H.eigenvalues i| * |hX_H.eigenvalues j| else 0) := fun i => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ => rfl
        simp_rw [hsplit, Finset.sum_add_distrib]
      have hnn2 : 0 ≤ ∑ i : I, ∑ j : I, (if i ≠ j then |hX_H.eigenvalues i| * |hX_H.eigenvalues j| else 0) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact mul_nonneg (hnonneg i) (hnonneg j)
          · exact le_rfl
      linarith
    exact hle1.trans (by rw [hfrob_eq]; exact mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hμ0.le))
  -- Integrate `relEntNat_eq_bkm_integral` over `[0, 1]`!
  rw [relEntNat_eq_bkm_integral h1 h0 h1tr h0tr]
  have hint_const : ∫ t in (0 : ℝ)..1, (1 - t) * (μ0⁻¹ * traceNorm (S1 - S0) ^ 2) =
      (1 / (2 * μ0)) * traceNorm (S1 - S0) ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := fun t _ => by
        have h := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
        convert h using 1
        · ext x; rfl
        · norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    rw [h1]; field_simp [hμ0.ne']
  rw [← hint_const]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((continuousOn_const.sub continuousOn_id).mul
      (bkmMetric_continuousOn_segment h1 h0 hX_H)).intervalIntegrable_of_Icc zero_le_one)
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1) fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (hbkm_bd t ht) (by linarith [ht.2])

/-- **Theorem 5, Part 3b (Channel-level open finite-blocklength less-noisy and zero-`P^{(1)}` neighborhood)**:
For any channel pair `(M_n, M_n^c)` obeying the mixture dominance
`relEntNat (M_n^c ρ) (M_n^c σ) - relEntNat (M_n ρ) (M_n σ) ≥ (T b^2 v^8 / 16 - (1 - A) / (2 μ_0)) ‖ρ - σ‖_1^2`
(where `T = (1 - e)^n`, `A = (1 - 2e)^n`, `0 < b, v, μ_0 ≤ 1`, and `0 ≤ e ≤ b^2 v^8 μ_0 / (32 n)`),
we have `relEntNat (M_n ρ) (M_n σ) ≤ relEntNat (M_n^c ρ) (M_n^c σ)` for all density matrices `ρ, σ`,
so `M_n^c` is less noisy than `M_n` and `P^{(1)}(M_n) = 0`. -/
theorem thm_finite_block_less_noisy_channel {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {M_n : FaithfulChannelMap A B} {M_nc : FaithfulChannelMap A E}
    {n : ℕ} {b v μ0 e : ℝ}
    (hn : 1 ≤ n) (hb0 : 0 < b) (hb1 : b ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hμ0 : 0 < μ0) (hμ1 : μ0 ≤ 1) (he0 : 0 ≤ e)
    (he_le : e ≤ b ^ 2 * v ^ 8 * μ0 / (32 * (n : ℝ)))
    (hgap : ∀ ρ σ : Matrix A A ℂ, IsDensityMatrix ρ → IsDensityMatrix σ →
      ((1 - e) ^ n * b ^ 2 * v ^ 8 / 16 - (1 - (1 - 2 * e) ^ n) / (2 * μ0)) *
        traceNorm (ρ - σ) ^ 2 ≤
      relEntNat (M_nc.toFun ρ) (M_nc.toFun σ) - relEntNat (M_n.toFun ρ) (M_n.toFun σ)) :
    IsLessNoisy M_n M_nc := by
  have hpref := (open_less_noisy_neighborhood_prefactor hn hb0 hb1 hv0 hv1 hμ0 hμ1 he0 he_le).2.2.2
  -- Prove Condition 2 (`IsRelEntDominated M_n M_nc`) and convert via `lem_bkm_equiv_2_to_1`!
  refine lem_bkm_equiv_2_to_1 fun ρ σ hρ hσ _ _ => ?_
  have h := hgap ρ σ hρ hσ
  have hnn : 0 ≤ ((1 - e) ^ n * b ^ 2 * v ^ 8 / 16 - (1 - (1 - 2 * e) ^ n) / (2 * μ0)) *
      traceNorm (ρ - σ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- For Theorem 5(3), the finite-block mixture gap need only be proved on faithful inputs.
The regularization used in Lemma 1 then gives the operational less-noisy conclusion. -/
theorem finite_block_less_noisy_of_faithful_gap
    {A B E : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] [Nonempty E]
    {M : FaithfulChannelMap A B} {Mc : FaithfulChannelMap A E}
    {n : ℕ} {b v μ0 e : ℝ}
    (hn : 1 ≤ n) (hb0 : 0 < b) (hb1 : b ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hμ0 : 0 < μ0) (hμ1 : μ0 ≤ 1) (he0 : 0 ≤ e)
    (he_le : e ≤ b ^ 2 * v ^ 8 * μ0 / (32 * (n : ℝ)))
    (hgap : ∀ {ρ σ : Matrix A A ℂ}, IsStrictlyPos ρ → IsStrictlyPos σ →
      ρ.trace = 1 → σ.trace = 1 →
      ((1 - e) ^ n * b ^ 2 * v ^ 8 / 16 - (1 - (1 - 2 * e) ^ n) / (2 * μ0)) *
        traceNorm (ρ - σ) ^ 2 ≤
      relEntNat (Mc.toFun ρ) (Mc.toFun σ) - relEntNat (M.toFun ρ) (M.toFun σ)) :
    IsLessNoisy M Mc := by
  have hpref :=
    (open_less_noisy_neighborhood_prefactor hn hb0 hb1 hv0 hv1 hμ0 hμ1 he0 he_le).2.2.2
  apply lem_bkm_equiv_2_to_1
  apply relEntDominated_of_faithful_pairs
  intro ρ σ hρ hσ hρtrace hσtrace
  have hnonneg : 0 ≤
      ((1 - e) ^ n * b ^ 2 * v ^ 8 / 16 - (1 - (1 - 2 * e) ^ n) / (2 * μ0)) *
        traceNorm (ρ - σ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith [hgap hρ hσ hρtrace hσtrace]

/-- The less-noisy conclusion gives the claimed zero optimized private information. -/
theorem singleLetterPrivateInfo_eq_zero_of_faithful_less_noisy
    {A B E : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {M : FaithfulChannelMap A B} {Mc : FaithfulChannelMap A E} (h : IsLessNoisy M Mc) :
    singleLetterPrivateInfo M.toFun Mc.toFun = 0 := by
  exact singleLetterPrivateInfo_eq_zero_of_isLessNoisyRaw h
    (fun ρ hρ => ⟨M.map_posSemidef hρ.1, (M.map_trace ρ).trans hρ.2⟩)
    (fun ρ hρ => ⟨Mc.map_posSemidef hρ.1, (Mc.map_trace ρ).trans hρ.2⟩)

end

run_cmd do
  for result in #[``stinespring_coherentInfo_subsingleton_input, ``pairedEigenstate_gamma_le_one,
      ``density_spectral_pure_ensemble, ``thm_finite_block_paired_gap_channel,
      ``thm_finite_block_zero_Q1_channel, ``relEntNat_floor_bound,
      ``stinespring_coherentInfo_max_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
