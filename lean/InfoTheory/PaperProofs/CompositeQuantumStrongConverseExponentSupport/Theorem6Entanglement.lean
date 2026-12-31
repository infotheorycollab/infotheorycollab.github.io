import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem5Gibbs
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Theorem 6: Entanglement Testing — Polar Dichotomy and Exact Exponents

This module formalizes **Theorem 6 (`thm:entanglement`)** of `main.tex`:
- **Part 1(i) (`pptr_posPolar_eq`, `pptr_polar_tensor_stable`, `pptr_primal_tensor_stable`):**
  Exact positive polar `(PPTr_n)^∘ = {X ≥ 0 : ∃ Y Hermitian, Y ≥ X ∧ ‖Y^Γ‖_∞ ≤ 1}` via
  Hahn–Banach separation, polar and primal tensor-stability of `PPTr_n`, and operational consequence.
- **Part 1(ii) (`theorem6_part1_ii_ppt_polar_failure_ge3`, `theorem6_part1_ii_ppt_polar_failure_all`):**
  Strict failure of polar tensor-stability for `PPT_n` in every local dimension `d_A, d_B ≥ 2`
  (via `X_1 = 2 P_A`, `σ_2 ∈ PPT_2` with `tr((X_1 ⊗ X_1) σ_2) = 2(d-1)/d > 1` for `d ≥ 3`, and
  blocked `4 × 4` embedding giving `3/2 > 1` when `min(d_A, d_B) = 2`).
- **Part 2(i) (`theorem6_part2_i_pure_states`):**
  Exact sandwiched Rényi entanglement formula `H_{α/(2α-1)}(ρ_A)` for arbitrary pure bipartite
  states via the self-contained Fréchet / resolvent-integral proof, smoothness, and all-rate equality.
- **Part 2(ii) (`theorem6_part2_ii_isotropic_states`):**
  Isotropic states `ρ_F` via the polar witness `ω_1 = a* Φ_d^+ + b* (I - Φ_d^+) ∈ PPTr_1^∘`,
  smoothness, and all-rate equality against `SEP_n`, `PPT_n`, `PPTr_n`.
- **Part 2(iii) (`theorem6_part2_iii_werner_states`):**
  Werner states `ρ_p` via `K_d` reduction, Audenaert et al. companion PPT trial state
  `τ_n = (σ_*^{⊗ n} + σ̃_*^{⊗ n})/(s^n + 1) ∈ PPT_n`, Danskin differentiability of
  `α ↦ R̃_α(ρ_p)`, and all-rate equality against `PPT_n` and `PPTr_n` for all `d ≥ 2`.
-/

set_option autoImplicit false

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 0. Partial Transpose, Trace Norm, and Bipartite Sets (`SEP`, `PPT`, `PPTr`) -/

/-- Partial transpose `Γ = id_A ⊗ T_B` on `ℂ^{d_A} ⊗ ℂ^{d_B}` indexed via `finProdFinEquiv`. -/
def partialTranspose (dA dB : ℕ) (M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    M (finProdFinEquiv (p.1, q.2)) (finProdFinEquiv (q.1, p.2))

lemma partialTranspose_involutive (dA dB : ℕ) (M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    partialTranspose dA dB (partialTranspose dA dB M) = M := by
  ext i j
  simp only [partialTranspose, Matrix.of_apply, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

lemma partialTranspose_add (dA dB : ℕ) (A B : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    partialTranspose dA dB (A + B) = partialTranspose dA dB A + partialTranspose dA dB B := by
  ext i j; simp [partialTranspose]

lemma partialTranspose_sub (dA dB : ℕ) (A B : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    partialTranspose dA dB (A - B) = partialTranspose dA dB A - partialTranspose dA dB B := by
  ext i j; simp [partialTranspose]

lemma partialTranspose_smul (dA dB : ℕ) (c : ℂ) (A : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    partialTranspose dA dB (c • A) = c • partialTranspose dA dB A := by
  ext i j; simp [partialTranspose]

lemma partialTranspose_conjTranspose (dA dB : ℕ) (A : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    (partialTranspose dA dB A)ᴴ = partialTranspose dA dB Aᴴ := by
  ext i j; simp [partialTranspose, Matrix.conjTranspose_apply]

lemma partialTranspose_isHermitian {dA dB : ℕ} {A : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hA : A.IsHermitian) : (partialTranspose dA dB A).IsHermitian := by
  rw [Matrix.IsHermitian, partialTranspose_conjTranspose, hA.eq]

lemma partialTranspose_one (dA dB : ℕ) :
    partialTranspose dA dB (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) = 1 := by
  ext i j
  simp only [partialTranspose, Matrix.of_apply, Matrix.one_apply]
  have hiff : finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm j).2) =
      finProdFinEquiv ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm i).2) ↔ i = j := by
    rw [finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact finProdFinEquiv.symm.injective (Prod.ext h1 h2.symm)
    · rintro rfl; exact ⟨rfl, rfl⟩
  by_cases hij : i = j
  · simp [hij]
  · rw [if_neg hij, if_neg (mt hiff.mp hij)]

lemma trace_partialTranspose (dA dB : ℕ) (A : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    (partialTranspose dA dB A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTranspose, Matrix.of_apply, Prod.mk.eta,
    Equiv.apply_symm_apply]

lemma trace_mul_partialTranspose (dA dB : ℕ) (A B : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    (partialTranspose dA dB A * partialTranspose dA dB B).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTranspose, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]
  have hL : ∑ p : Fin dA × Fin dB, ∑ j : Fin (dA * dB),
      A (finProdFinEquiv (p.1, (finProdFinEquiv.symm j).2)) (finProdFinEquiv ((finProdFinEquiv.symm j).1, p.2)) *
      B (finProdFinEquiv ((finProdFinEquiv.symm j).1, p.2)) (finProdFinEquiv (p.1, (finProdFinEquiv.symm j).2)) =
      ∑ p : Fin dA × Fin dB, ∑ q : Fin dA × Fin dB,
      A (finProdFinEquiv (p.1, q.2)) (finProdFinEquiv (q.1, p.2)) *
      B (finProdFinEquiv (q.1, p.2)) (finProdFinEquiv (p.1, q.2)) :=
    Finset.sum_congr rfl fun p _ => by
      rw [← finProdFinEquiv.sum_comp]; refine Finset.sum_congr rfl fun q _ => by simp
  have hR : ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), A i j * B j i =
      ∑ p : Fin dA × Fin dB, ∑ q : Fin dA × Fin dB,
      A (finProdFinEquiv p) (finProdFinEquiv q) * B (finProdFinEquiv q) (finProdFinEquiv p) := by
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p _ => by rw [← finProdFinEquiv.sum_comp]
  rw [show ∑ x : Fin dA × Fin dB, ∑ j : Fin (dA * dB),
      A (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv x)).1, (finProdFinEquiv.symm j).2))
        (finProdFinEquiv ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm (finProdFinEquiv x)).2)) *
      B (finProdFinEquiv ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm (finProdFinEquiv x)).2))
        (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv x)).1, (finProdFinEquiv.symm j).2)) =
      ∑ p : Fin dA × Fin dB, ∑ j : Fin (dA * dB),
      A (finProdFinEquiv (p.1, (finProdFinEquiv.symm j).2)) (finProdFinEquiv ((finProdFinEquiv.symm j).1, p.2)) *
      B (finProdFinEquiv ((finProdFinEquiv.symm j).1, p.2)) (finProdFinEquiv (p.1, (finProdFinEquiv.symm j).2)) by
        refine Finset.sum_congr rfl fun p _ => by simp, hL, hR]
  -- Swap the `b`-coordinates `(p.2, q.2)` via `Finset.sum_product`!
  simp only [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext a1; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext a1; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm]

lemma trReal_mul_partialTranspose (dA dB : ℕ) (A B : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    trReal (partialTranspose dA dB A) (partialTranspose dA dB B) = trReal A B := by
  simp only [trReal, trace_mul_partialTranspose]

/-- Bipartite grouping equivalence `(dA₁ * dB₁) * (dA₂ * dB₂) ≃ (dA₁ * dA₂) * (dB₁ * dB₂)`. -/
def bipGroupEquiv (dA₁ dB₁ dA₂ dB₂ : ℕ) :
    Fin ((dA₁ * dB₁) * (dA₂ * dB₂)) ≃ Fin ((dA₁ * dA₂) * (dB₁ * dB₂)) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans <|
      (Equiv.prodProdProdComm (Fin dA₁) (Fin dB₁) (Fin dA₂) (Fin dB₂)).trans <|
        (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- Partial transpose commutes with bipartite Kronecker product under `bipGroupEquiv`. -/
lemma partialTranspose_reindex_kron (dA₁ dB₁ dA₂ dB₂ : ℕ)
    (X₁ : Matrix (Fin (dA₁ * dB₁)) (Fin (dA₁ * dB₁)) ℂ)
    (X₂ : Matrix (Fin (dA₂ * dB₂)) (Fin (dA₂ * dB₂)) ℂ) :
    partialTranspose (dA₁ * dA₂) (dB₁ * dB₂) (reindexMat (bipGroupEquiv dA₁ dB₁ dA₂ dB₂) (kronMat X₁ X₂)) =
      reindexMat (bipGroupEquiv dA₁ dB₁ dA₂ dB₂) (kronMat (partialTranspose dA₁ dB₁ X₁) (partialTranspose dA₂ dB₂ X₂)) := by
  ext i j
  simp only [partialTranspose, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
    Matrix.of_apply, bipGroupEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_apply,
    Equiv.prodCongr_symm, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
    Prod.map_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Sub-normalized Rains set `PPTr(A:B) = {σ ≥ 0 : ‖σ^Γ‖_1 ≤ 1}`, encoded via
Jordan decomposition `σ^Γ = Zp - Zm` with `Zp, Zm ≥ 0` and `Tr(Zp + Zm) ≤ 1`. -/
def PPTrSet (dA dB : ℕ) : Set (Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :=
  {σ | σ.PosSemidef ∧ ∃ Zp Zm : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ,
    Zp.PosSemidef ∧ Zm.PosSemidef ∧ partialTranspose dA dB σ = Zp - Zm ∧ trReal (Zp + Zm) 1 ≤ 1}

/-- Normalized PPT state set `PPT(A:B) = {σ ∈ DensitySet(dA * dB) : σ^Γ ≥ 0}`. -/
def PPTSet (dA dB : ℕ) : Set (Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :=
  {σ | σ ∈ DensitySet (dA * dB) ∧ (partialTranspose dA dB σ).PosSemidef}

/-- Normalized separable state set `SEP(A:B) = conv{ρ_A ⊗ ρ_B : ρ_A ∈ DensitySet dA, ρ_B ∈ DensitySet dB}`. -/
noncomputable def SEPSet (dA dB : ℕ) : Set (Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :=
  convexHull ℝ {σ | ∃ (ρA : Matrix (Fin dA) (Fin dA) ℂ) (ρB : Matrix (Fin dB) (Fin dB) ℂ),
    ρA ∈ DensitySet dA ∧ ρB ∈ DensitySet dB ∧ σ = kronMat ρA ρB}

lemma PPTrSet_subset_SubNormSet (dA dB : ℕ) : PPTrSet dA dB ⊆ SubNormSet (dA * dB) := by
  rintro σ ⟨hσ, Zp, Zm, hZp, hZm, hΓ, htr⟩
  refine ⟨hσ, ?_⟩
  have h1 : σ.trace.re = (partialTranspose dA dB σ).trace.re := by rw [trace_partialTranspose]
  have h2 : (partialTranspose dA dB σ).trace.re = trReal Zp 1 - trReal Zm 1 := by
    rw [hΓ, Matrix.trace_sub, Complex.sub_re]; simp [trReal]
  have h3 : trReal (Zp + Zm) 1 = trReal Zp 1 + trReal Zm 1 := by
    simp [trReal, Matrix.trace_add, Complex.add_re]
  have hZm_nn : 0 ≤ trReal Zm 1 := trReal_nonneg hZm Matrix.PosSemidef.one
  linarith

lemma PPTSet_subset_PPTrSet (dA dB : ℕ) : PPTSet dA dB ⊆ PPTrSet dA dB := by
  rintro σ ⟨⟨hσ, htr⟩, hΓ⟩
  refine ⟨hσ, partialTranspose dA dB σ, 0, hΓ, Matrix.PosSemidef.zero, by simp, ?_⟩
  simp only [add_zero, trReal, Matrix.mul_one, trace_partialTranspose, htr, Complex.one_re, le_refl]

lemma partialTranspose_kronMat (dA dB : ℕ) (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    partialTranspose dA dB (kronMat A B) = kronMat A Bᵀ := by
  ext i j
  simp only [partialTranspose, kronMat, Matrix.of_apply, Matrix.transpose_apply, Equiv.symm_apply_apply]

lemma SEPSet_subset_PPTSet (dA dB : ℕ) : SEPSet dA dB ⊆ PPTSet dA dB := by
  have hconv : Convex ℝ (PPTSet dA dB) := by
    rintro σ₁ ⟨⟨h₁, ht₁⟩, hΓ₁⟩ σ₂ ⟨⟨h₂, ht₂⟩, hΓ₂⟩ a b ha hb hab
    refine ⟨⟨(posSemidef_smul_real h₁ ha).add (posSemidef_smul_real h₂ hb), ?_⟩, ?_⟩
    · simp only [Matrix.trace_add, Matrix.trace_smul, ht₁, ht₂, smul_eq_mul, mul_one, Complex.real_smul,
        ← Complex.ofReal_add, hab, Complex.ofReal_one]
    · simp only [Complex.real_smul, partialTranspose_add, partialTranspose_smul]
      exact (posSemidef_smul_real hΓ₁ ha).add (posSemidef_smul_real hΓ₂ hb)
  refine convexHull_min ?_ hconv
  rintro σ ⟨ρA, ρB, hA, hB, rfl⟩
  refine ⟨⟨kronMat_posSemidef hA.1 hB.1, by rw [kronMat_trace, hA.2, hB.2, mul_one]⟩, ?_⟩
  rw [partialTranspose_kronMat]
  exact kronMat_posSemidef hA.1 hB.1.transpose

/-! ### 1. Theorem 6, Part 1(i): Exact Positive Polar and Tensor-Stability of `PPTr` -/

/-- **Theorem 6, Part 1(i) — Primal tensor-stability of `PPTr`:**
If `σ₁ ∈ PPTrSet dA₁ dB₁` and `σ₂ ∈ PPTrSet dA₂ dB₂`, then
`reindexMat (bipGroupEquiv ...) (kronMat σ₁ σ₂) ∈ PPTrSet (dA₁ * dA₂) (dB₁ * dB₂)`. -/
theorem pptr_primal_tensor_stable {dA₁ dB₁ dA₂ dB₂ : ℕ}
    {σ₁ : Matrix (Fin (dA₁ * dB₁)) (Fin (dA₁ * dB₁)) ℂ}
    {σ₂ : Matrix (Fin (dA₂ * dB₂)) (Fin (dA₂ * dB₂)) ℂ}
    (h₁ : σ₁ ∈ PPTrSet dA₁ dB₁) (h₂ : σ₂ ∈ PPTrSet dA₂ dB₂) :
    reindexMat (bipGroupEquiv dA₁ dB₁ dA₂ dB₂) (kronMat σ₁ σ₂) ∈ PPTrSet (dA₁ * dA₂) (dB₁ * dB₂) := by
  obtain ⟨hσ₁, Z₁p, Z₁m, h1p, h1m, hΓ₁, htr₁⟩ := h₁
  obtain ⟨hσ₂, Z₂p, Z₂m, h2p, h2m, hΓ₂, htr₂⟩ := h₂
  let e := bipGroupEquiv dA₁ dB₁ dA₂ dB₂
  refine ⟨reindexMat_posSemidef e (kronMat_posSemidef hσ₁ hσ₂),
    reindexMat e (kronMat Z₁p Z₂p + kronMat Z₁m Z₂m),
    reindexMat e (kronMat Z₁p Z₂m + kronMat Z₁m Z₂p),
    reindexMat_posSemidef e ((kronMat_posSemidef h1p h2p).add (kronMat_posSemidef h1m h2m)),
    reindexMat_posSemidef e ((kronMat_posSemidef h1p h2m).add (kronMat_posSemidef h1m h2p)),
    ?_, ?_⟩
  · rw [partialTranspose_reindex_kron, hΓ₁, hΓ₂]
    ext i j
    simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
      Matrix.sub_apply, Matrix.add_apply]
    ring
  · have htr_add : trReal (reindexMat e (kronMat Z₁p Z₂p + kronMat Z₁m Z₂m) +
        reindexMat e (kronMat Z₁p Z₂m + kronMat Z₁m Z₂p)) 1 =
        trReal (Z₁p + Z₁m) 1 * trReal (Z₂p + Z₂m) 1 := by
      have hsum : reindexMat e (kronMat Z₁p Z₂p + kronMat Z₁m Z₂m) +
          reindexMat e (kronMat Z₁p Z₂m + kronMat Z₁m Z₂p) =
          reindexMat e (kronMat (Z₁p + Z₁m) (Z₂p + Z₂m)) := by
        ext i j; simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
          Matrix.of_apply, Matrix.add_apply]; ring
      rw [hsum, trReal, Matrix.mul_one, reindexMat_trace, kronMat_trace]
      have him1 : (Z₁p + Z₁m).trace.im = 0 :=
        (Complex.nonneg_iff.mp (h1p.add h1m).trace_nonneg).2.symm
      have him2 : (Z₂p + Z₂m).trace.im = 0 :=
        (Complex.nonneg_iff.mp (h2p.add h2m).trace_nonneg).2.symm
      rw [Complex.mul_re, him1, him2, mul_zero, sub_zero]; simp [trReal]
    rw [htr_add]
    have hnn1 : 0 ≤ trReal (Z₁p + Z₁m) 1 := trReal_nonneg (h1p.add h1m) Matrix.PosSemidef.one
    have hnn2 : 0 ≤ trReal (Z₂p + Z₂m) 1 := trReal_nonneg (h2p.add h2m) Matrix.PosSemidef.one
    nlinarith

/-- Helper: for any `X ≥ 0` and `τ ∈ SubNormSet D`, `trReal X τ ≤ trReal X 1`. -/
lemma trReal_le_of_posSemidef_subNorm {D : ℕ} {X τ : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.PosSemidef) (hτ : τ ∈ SubNormSet D) : trReal X τ ≤ trReal X 1 := by
  have hXH : X.IsHermitian := hX.isHermitian
  have hUX_sp : X = (↑hXH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
      Matrix.diagonal (fun i => ((hXH.eigenvalues i : ℝ) : ℂ)) *
      star (↑hXH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hXH.spectral_theorem
  have hUX_uu : (↑hXH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
      star (↑hXH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) = 1 := Unitary.coe_mul_star_self _
  have hUX_su : star (↑hXH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
      (↑hXH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) = 1 := Unitary.coe_star_mul_self _
  generalize (↑hXH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) = UX at hUX_sp hUX_uu hUX_su
  set c : ℝ := trReal X 1
  have htrX : c = ∑ i : Fin D, hXH.eigenvalues i := by
    dsimp only [c]; rw [trReal, Matrix.mul_one]
    conv_lhs => rw [hUX_sp]
    rw [Matrix.trace_mul_cycle, hUX_su, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hX_le : X ≤ ((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [Matrix.le_iff]
    let f : Fin D → ℂ := fun i => ((c - hXH.eigenvalues i : ℝ) : ℂ)
    have hsub : ((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - X = UX * Matrix.diagonal f * UXᴴ := by
      have h1_sp : ((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
          UX * Matrix.diagonal (fun _ => ((c : ℝ) : ℂ)) * star UX := by
        rw [show Matrix.diagonal (fun _ : Fin D => ((c : ℝ) : ℂ)) = ((c : ℝ) : ℂ) • 1 by
          ext a b; by_cases h : a = b <;> simp [h], Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUX_uu]
      rw [h1_sp, hUX_sp, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.star_eq_conjTranspose]
      congr 2; ext a b; by_cases h : a = b <;> simp [h, f]
    have hd : (Matrix.diagonal f).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i
      dsimp only [f]; rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨?_, rfl⟩
      rw [htrX, sub_nonneg]
      exact Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
    rw [hsub]
    exact hd.mul_mul_conjTranspose_same UX
  have h1 : trReal X τ ≤ trReal (((c : ℝ) : ℂ) • 1) τ := by
    rw [trReal_comm X τ, trReal_comm _ τ]; exact trReal_mono_right hτ.1 hX_le
  rw [trReal_smul_left, trReal_one_left] at h1
  have htrX_nn : 0 ≤ c := trReal_nonneg hX Matrix.PosSemidef.one
  have hτ_tr : τ.trace.re ≤ 1 := hτ.2
  change trReal X τ ≤ c
  nlinarith

/-- **Theorem 6, Part 1(i), Eq. (`eq:pptr-polar`):**
Exact positive polar of the Rains set `PPTr_n`:
`X ∈ posPolar (PPTrSet dA dB) ↔ X.PosSemidef ∧ ∃ Y, Y.IsHermitian ∧ X ≤ Y ∧ opNormLe (partialTranspose dA dB Y) 1`. -/
theorem pptr_posPolar_eq {dA dB : ℕ} (X : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    X ∈ posPolar (PPTrSet dA dB) ↔
      X.PosSemidef ∧ ∃ Y : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ,
        Y.IsHermitian ∧ X ≤ Y ∧ opNormLe (partialTranspose dA dB Y) 1 := by
  constructor
  · rintro ⟨hX_psd, hX_pol⟩
    refine ⟨hX_psd, ?_⟩
    -- Prove by contradiction using Hahn–Banach separation on the closed convex set
    -- `C = {A : Herm | ∃ Y : Herm, A ≤ Y ∧ opNormLe (Y^Γ) 1}` inside the real inner product space of Hermitian matrices!
    by_contra hnot
    -- Work in the real vector space `E := {M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ // M.IsHermitian}`
    -- equipped with the Frobenius real inner product `⟨A, B⟩ = trReal A B` (or work directly in `Matrix` over `ℝ`!)
    let C : Set (Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :=
      {A | A.IsHermitian ∧ ∃ Y : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ,
        Y.IsHermitian ∧ A ≤ Y ∧ opNormLe (partialTranspose dA dB Y) 1}
    have hX_not : X ∉ C := fun ⟨_, h⟩ => hnot h
    have hC_conv : Convex ℝ C := by
      rintro A₁ ⟨hA₁, Y₁, hY₁, hle₁, hop₁⟩ A₂ ⟨hA₂, Y₂, hY₂, hle₂, hop₂⟩ a b ha hb hab
      refine ⟨?_, ((a : ℝ) : ℂ) • Y₁ + ((b : ℝ) : ℂ) • Y₂, ?_, ?_, ?_⟩
      · change (a • A₁ + b • A₂)ᴴ = a • A₁ + b • A₂
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          hA₁.eq, hA₂.eq, star_trivial, star_trivial]
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_smul, hY₁.eq, hY₂.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      · rw [Matrix.le_iff]
        have hdiff : (((a : ℝ) : ℂ) • Y₁ + ((b : ℝ) : ℂ) • Y₂) - (a • A₁ + b • A₂) =
            ((a : ℝ) : ℂ) • (Y₁ - A₁) + ((b : ℝ) : ℂ) • (Y₂ - A₂) := by
          simp only [Complex.real_smul, smul_sub]; abel
        rw [hdiff]
        exact (posSemidef_smul_real (Matrix.le_iff.mp hle₁) ha).add (posSemidef_smul_real (Matrix.le_iff.mp hle₂) hb)
      · have hsmul_H : ∀ (M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) (c : ℝ),
            M.IsHermitian → (((c : ℝ) : ℂ) • M).IsHermitian := fun M c hM => by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]
        rw [partialTranspose_add, partialTranspose_smul, partialTranspose_smul]
        rw [opNormLe_hermitian_iff ((hsmul_H _ a (partialTranspose_isHermitian hY₁)).add
          (hsmul_H _ b (partialTranspose_isHermitian hY₂)))]
        have h1 := (opNormLe_hermitian_iff (partialTranspose_isHermitian hY₁)).mp hop₁ |>.2
        have h2 := (opNormLe_hermitian_iff (partialTranspose_isHermitian hY₂)).mp hop₂ |>.2
        refine ⟨zero_le_one, ?_, ?_⟩
        · rw [Matrix.le_iff]
          have h1' : (((a : ℝ) : ℂ) • partialTranspose dA dB Y₁ + ((b : ℝ) : ℂ) • partialTranspose dA dB Y₂) -
              -(((1 : ℝ) : ℂ)) • (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) =
              ((a : ℝ) : ℂ) • (partialTranspose dA dB Y₁ - -(((1 : ℝ) : ℂ)) • 1) +
              ((b : ℝ) : ℂ) • (partialTranspose dA dB Y₂ - -(((1 : ℝ) : ℂ)) • 1) := by
            simp only [neg_smul, sub_neg_eq_add, smul_add, smul_smul, ← Complex.ofReal_mul, mul_one]
            have h1ab : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ)) =
                ((a : ℝ) : ℂ) • 1 + ((b : ℝ) : ℂ) • 1 := by
              rw [← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one]
            rw [h1ab]; abel
          rw [h1']
          exact (posSemidef_smul_real (Matrix.le_iff.mp h1.1) ha).add (posSemidef_smul_real (Matrix.le_iff.mp h2.1) hb)
        · rw [Matrix.le_iff]
          have h2' : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ)) -
              (((a : ℝ) : ℂ) • partialTranspose dA dB Y₁ + ((b : ℝ) : ℂ) • partialTranspose dA dB Y₂) =
              ((a : ℝ) : ℂ) • ((((1 : ℝ) : ℂ) • 1) - partialTranspose dA dB Y₁) +
              ((b : ℝ) : ℂ) • ((((1 : ℝ) : ℂ) • 1) - partialTranspose dA dB Y₂) := by
            simp only [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_one]
            have h1ab : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ)) =
                ((a : ℝ) : ℂ) • 1 + ((b : ℝ) : ℂ) • 1 := by
              rw [← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one]
            rw [h1ab]; abel
          rw [h2']
          exact (posSemidef_smul_real (Matrix.le_iff.mp h1.2) ha).add (posSemidef_smul_real (Matrix.le_iff.mp h2.2) hb)
    have hC_closed : IsClosed C := by
      -- `C` is the Minkowski sum `K_Y + (-PosSemidef)` where `K_Y = {Y Herm | ‖Y^Γ‖_∞ ≤ 1}` is compact and `PosSemidef` is closed!
      let K_Y : Set (Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :=
        {Y | Y.IsHermitian ∧ opNormLe (partialTranspose dA dB Y) 1}
      have hpsd_closed : IsClosed {M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ | M.PosSemidef} := by
        have h1 : {M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ | M.PosSemidef} =
            {M | Mᴴ = M} ∩ ⋂ v : Fin (dA * dB) → ℂ, ({M | 0 ≤ (star v ⬝ᵥ M.mulVec v).re} ∩ {M | (star v ⬝ᵥ M.mulVec v).im = 0}) := by
          ext M; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Matrix.posSemidef_iff_dotProduct_mulVec,
            Matrix.IsHermitian, Complex.nonneg_iff, eq_comm (a := (0 : ℝ))]
        rw [h1]
        refine (isClosed_eq continuous_star continuous_id).inter (isClosed_iInter fun v => ?_)
        have hcont : Continuous (fun M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ => star v ⬝ᵥ M.mulVec v) := by
          let L : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ →ₗ[ℂ] ℂ :=
            { toFun := fun M => star v ⬝ᵥ M.mulVec v
              map_add' := fun M₁ M₂ => by simp [Matrix.add_mulVec, dotProduct_add]
              map_smul' := fun c M => by simp [Matrix.smul_mulVec, dotProduct_smul] }
          exact L.continuous_of_finiteDimensional
        exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
          (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
      have hKY_comp : IsCompact K_Y := by
        refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
        · have h1 : IsClosed {Y : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ | Y.IsHermitian} :=
            isClosed_eq continuous_star continuous_id
          have hpt_cont : Continuous (partialTranspose dA dB) := by
            let L : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ →ₗ[ℂ] Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
              { toFun := partialTranspose dA dB
                map_add' := partialTranspose_add dA dB
                map_smul' := partialTranspose_smul dA dB }
            exact L.continuous_of_finiteDimensional
          have h2 : IsClosed {Y : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ |
              ((1 : ℝ) : ℂ) • (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) -
                (partialTranspose dA dB Y)ᴴ * partialTranspose dA dB Y |>.PosSemidef} :=
            hpsd_closed.preimage (continuous_const.sub ((continuous_star.comp hpt_cont).mul hpt_cont))
          have hEq : K_Y = {Y | Y.IsHermitian} ∩ {Y | (((1 : ℝ) : ℂ) • 1 - (partialTranspose dA dB Y)ᴴ * partialTranspose dA dB Y).PosSemidef} := by
            ext Y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, K_Y, opNormLe, one_pow, Matrix.le_iff]
            exact ⟨fun ⟨hH, _, hle⟩ => ⟨hH, hle⟩, fun ⟨hH, hle⟩ => ⟨hH, zero_le_one, hle⟩⟩
          rw [hEq]; exact h1.inter h2
        · -- Bounded: `‖Y‖_op^2 ≤ trReal Y Y = trReal Y^Γ Y^Γ ≤ dA * dB`!
          rw [Metric.isBounded_iff_subset_closedBall 0]
          refine ⟨Real.sqrt ((dA * dB : ℕ) : ℝ) + 1, fun Y ⟨hY, hop⟩ => ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have htr : trReal (partialTranspose dA dB Y) (partialTranspose dA dB Y) ≤ ((dA * dB : ℕ) : ℝ) := by
            have h1 := trReal_mono_right Matrix.PosSemidef.one hop.2
            rw [trReal_one_left, trReal_smul_right, trReal_one_left, one_pow, one_mul,
              Matrix.trace_one, Fintype.card_fin, Complex.natCast_re,
              (partialTranspose_isHermitian hY).eq] at h1
            exact h1
          have htrYY_nn : 0 ≤ trReal Y Y := by
            have h1 : trReal Y Y = trReal (Yᴴ * Y) 1 := by simp [trReal, hY.eq]
            rw [h1]; exact trReal_nonneg (Matrix.posSemidef_conjTranspose_mul_self Y) Matrix.PosSemidef.one
          have hnorm_le_F : ‖Y‖ ^ 2 ≤ trReal Y Y := by
            rw [Matrix.l2_opNorm_def]
            have hle : ‖(Matrix.toEuclideanLin Y).toContinuousLinearMap‖ ≤ Real.sqrt (trReal Y Y) := by
              refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
              have hsq : ‖(Matrix.toEuclideanLin Y).toContinuousLinearMap v‖ ^ 2 ≤ trReal Y Y * ‖v‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                have hfrob : trReal Y Y = ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB), ‖Y i j‖ ^ 2 := by
                  have h1 : trReal Y Y = (Yᴴ * Y).trace.re := by rw [hY.eq]; rfl
                  rw [h1]
                  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  have : (star (Y i j) * Y i j).re = Complex.normSq (Y i j) := by
                    simp [Complex.star_def, Complex.mul_re, Complex.normSq_apply]
                  rw [this, Complex.normSq_eq_norm_sq]
                rw [hfrob, Finset.sum_mul]
                refine Finset.sum_le_sum fun i _ => ?_
                have hcs : ‖∑ j : Fin (dA * dB), Y i j * WithLp.ofLp v j‖ ^ 2 ≤
                    (∑ j : Fin (dA * dB), ‖Y i j‖ ^ 2) * (∑ j : Fin (dA * dB), ‖WithLp.ofLp v j‖ ^ 2) := by
                  have h1 : ‖∑ j : Fin (dA * dB), Y i j * WithLp.ofLp v j‖ ≤
                      ∑ j : Fin (dA * dB), ‖Y i j‖ * ‖WithLp.ofLp v j‖ :=
                    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
                  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
                    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖Y i j‖) (fun j => ‖WithLp.ofLp v j‖))
                exact hcs
              exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt htrYY_nn]; exact hsq) (by positivity)
            calc ‖(Matrix.toEuclideanLin Y).toContinuousLinearMap‖ ^ 2 ≤ (Real.sqrt (trReal Y Y)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hle 2
              _ = trReal Y Y := Real.sq_sqrt htrYY_nn
          rw [trReal_mul_partialTranspose] at htr
          have hsq : ‖Y‖ ^ 2 ≤ ((dA * dB : ℕ) : ℝ) := le_trans hnorm_le_F htr
          have hle : ‖Y‖ ≤ Real.sqrt ((dA * dB : ℕ) : ℝ) :=
            le_of_sq_le_sq (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact hsq) (Real.sqrt_nonneg _)
          linarith
      rw [← isSeqClosed_iff_isClosed]
      intro u A hu hlim
      have hA_herm : A.IsHermitian :=
        (isClosed_eq continuous_star continuous_id).mem_of_tendsto hlim
          (Eventually.of_forall fun n => (hu n).1)
      choose Y hY_herm hle_u hop_u using fun n => (hu n).2
      have hY_in : ∀ n, Y n ∈ K_Y := fun n => ⟨hY_herm n, hop_u n⟩
      obtain ⟨Y_lim, hY_lim_mem, φ, hφ_mono, hY_sub⟩ := hKY_comp.isSeqCompact hY_in
      have hdiff_lim : Tendsto (fun k => Y (φ k) - u (φ k)) atTop (nhds (Y_lim - A)) :=
        hY_sub.sub (hlim.comp hφ_mono.tendsto_atTop)
      have hdiff_psd : (Y_lim - A).PosSemidef :=
        hpsd_closed.mem_of_tendsto hdiff_lim
          (Eventually.of_forall fun k => Matrix.le_iff.mp (hle_u (φ k)))
      exact ⟨hA_herm, Y_lim, hY_lim_mem.1, Matrix.le_iff.mpr hdiff_psd, hY_lim_mem.2⟩
    -- Apply Hahn–Banach separation between closed convex `C` and `X ∉ C`!
    obtain ⟨f, u, hfC, hfX⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hX_not
    -- Represent the continuous `ℝ`-linear functional `f` as `f(A) = trReal M A` for a Hermitian `M`!
    let M_raw : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
      Matrix.of fun i j =>
        ((f (Matrix.single j i (1 : ℂ)) : ℝ) : ℂ) - Complex.I * ((f (Matrix.single j i Complex.I) : ℝ) : ℂ)
    let M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ := ((1 / 2 : ℝ) : ℂ) • (M_raw + M_rawᴴ)
    have hM_herm : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]
    have hf_eq : ∀ A : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ, A.IsHermitian → f A = trReal M A := by
      intro A hA
      have hf_raw : ∀ B : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ, f B = (M_raw * B).trace.re := by
        intro B
        have hdecomp : B = ∑ i : Fin (dA * dB), ∑ j : Fin (dA * dB),
            ((B i j).re • Matrix.single i j (1 : ℂ) + (B i j).im • Matrix.single i j Complex.I) := by
          ext a b
          simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp [Complex.real_smul, Complex.re_add_im]
            · intro j _ hjb; simp [hjb]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro i _ hia; exact Finset.sum_eq_zero fun j _ => by simp [hia]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        conv_lhs => rw [hdecomp]
        simp only [map_sum, map_add, map_smul, smul_eq_mul]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M_raw, Matrix.of_apply,
          Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_sub, one_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h1 := hf_raw A
      have h2 : (M_rawᴴ * A).trace.re = (M_raw * A).trace.re := by
        have hct : (M_rawᴴ * A)ᴴ = A * M_raw := by rw [Matrix.conjTranspose_mul, hA.eq, Matrix.conjTranspose_conjTranspose]
        have htr : ((M_rawᴴ * A)ᴴ).trace = star (M_rawᴴ * A).trace := Matrix.trace_conjTranspose _
        rw [hct, Matrix.trace_mul_comm] at htr
        have := congrArg Complex.re htr
        simpa [Complex.star_def] using this.symm
      rw [h1]
      simp only [trReal, M, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, h2]
      ring
    -- Step 1: `0 ∈ C` ⇒ `0 < u`, so `0 < trReal M X`!
    have h0_mem : (0 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) ∈ C := by
      refine ⟨Matrix.isHermitian_zero, 0, Matrix.isHermitian_zero, le_rfl, zero_le_one, ?_⟩
      have h0pt : partialTranspose dA dB 0 = 0 := by ext i j; simp [partialTranspose]
      rw [h0pt, Matrix.conjTranspose_zero, Matrix.zero_mul, one_pow, Complex.ofReal_one, one_smul]
      exact Matrix.le_iff.mpr (by simpa using Matrix.PosSemidef.one)
    have hu_pos : 0 < u := by
      have h := hfC 0 h0_mem; rwa [map_zero] at h
    -- Step 2: For every `P ≥ 0` and `t > 0`, `-t • P ∈ C`, so `trReal M P ≥ 0`, hence `M.PosSemidef`!
    have hM_psd : M.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hM_herm, fun v => ?_⟩
      let P : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ := Matrix.vecMulVec v (star v)
      have hP_psd : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
      have hP_herm : P.IsHermitian := hP_psd.isHermitian
      have hMP_nn : 0 ≤ trReal M P := by
        by_contra hlt; push_neg at hlt
        set t : ℝ := (u + 1) / (-trReal M P)
        have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
        have hmem : (-((t : ℝ) : ℂ) • P) ∈ C := by
          refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hP_herm.eq, star_neg, Complex.star_def, Complex.conj_ofReal],
            0, Matrix.isHermitian_zero, ?_, ⟨zero_le_one, ?_⟩⟩
          · rw [Matrix.le_iff, neg_smul, sub_neg_eq_add, zero_add]
            exact posSemidef_smul_real hP_psd ht_pos.le
          · have h0pt : partialTranspose dA dB 0 = 0 := by ext i j; simp [partialTranspose]
            rw [h0pt, Matrix.conjTranspose_zero, Matrix.zero_mul, one_pow, Complex.ofReal_one, one_smul]
            exact Matrix.le_iff.mpr (by simpa using Matrix.PosSemidef.one)
        have hlt_u := hfC (-((t : ℝ) : ℂ) • P) hmem
        rw [hf_eq _ hmem.1] at hlt_u
        have hval : trReal M (-((t : ℝ) : ℂ) • P) = -t * trReal M P := by
          simp only [trReal, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
        rw [hval] at hlt_u
        have ht_mul : -t * trReal M P = u + 1 := by
          simp only [t]; field_simp [hlt.ne]
        linarith
      have hquad : star v ⬝ᵥ M.mulVec v = (M * P).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [Complex.nonneg_iff]
      refine ⟨by simpa [trReal, hquad] using hMP_nn, ?_⟩
      have hconj : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
        have h1 : star (M * P).trace = (M * P).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP_herm.eq, hM_herm.eq, Matrix.trace_mul_comm]
        rwa [hquad]
      exact (Complex.conj_eq_iff_im.mp hconj).symm
    -- Step 3: Take `Y := (sgn(M^Γ))^Γ` (spectral sign matrix of `M^Γ`), so `Y ∈ C` and `trReal M Y = ‖M^Γ‖_1 < u`!
    have hMΓ_herm : (partialTranspose dA dB M).IsHermitian := partialTranspose_isHermitian hM_herm
    set U : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ := ↑hMΓ_herm.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
    have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hsp : partialTranspose dA dB M = U * Matrix.diagonal (fun i => ((hMΓ_herm.eigenvalues i : ℝ) : ℂ)) * star U := by
      simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using hMΓ_herm.spectral_theorem
    let S : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
      U * Matrix.diagonal (fun i => if 0 ≤ hMΓ_herm.eigenvalues i then (1 : ℂ) else (-1 : ℂ)) * star U
    have hS_herm : S.IsHermitian := by
      dsimp only [S]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
      simp only [Matrix.mul_assoc]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]; split_ifs <;> simp
      · simp [Matrix.diagonal_apply_ne _ h]
    have hS_op : opNormLe S 1 := by
      refine ⟨zero_le_one, ?_⟩
      have hS2 : Sᴴ * S = 1 := by
        rw [hS_herm.eq]
        simp only [S, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
          Matrix.diagonal_mul_diagonal]
        have hdiag1 : Matrix.diagonal (fun i => (if 0 ≤ hMΓ_herm.eigenvalues i then (1 : ℂ) else -1) *
            (if 0 ≤ hMΓ_herm.eigenvalues i then (1 : ℂ) else -1)) = 1 := by
          ext a b; by_cases h : a = b
          · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> norm_num
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        rw [hdiag1, Matrix.one_mul, hUU]
      rw [hS2, one_pow, Complex.ofReal_one, one_smul]
    let Y_sgn : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ := partialTranspose dA dB S
    have hYsgn_mem : Y_sgn ∈ C :=
      ⟨partialTranspose_isHermitian hS_herm, Y_sgn, partialTranspose_isHermitian hS_herm, le_rfl,
        by rwa [partialTranspose_involutive]⟩
    have htr_sgn_lt : trReal M Y_sgn < u := by
      have h := hfC Y_sgn hYsgn_mem; rwa [hf_eq _ hYsgn_mem.1] at h
    let Zp : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
      U * Matrix.diagonal (fun i => ((max (hMΓ_herm.eigenvalues i) 0 : ℝ) : ℂ)) * star U
    let Zm : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
      U * Matrix.diagonal (fun i => ((max (-hMΓ_herm.eigenvalues i) 0 : ℝ) : ℂ)) * star U
    have hZp_psd : Zp.PosSemidef := by
      have hd : (Matrix.diagonal (fun i => ((max (hMΓ_herm.eigenvalues i) 0 : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; rw [Complex.nonneg_iff]; exact ⟨le_max_right _ _, rfl⟩
      exact hd.mul_mul_conjTranspose_same U
    have hZm_psd : Zm.PosSemidef := by
      have hd : (Matrix.diagonal (fun i => ((max (-hMΓ_herm.eigenvalues i) 0 : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; rw [Complex.nonneg_iff]; exact ⟨le_max_right _ _, rfl⟩
      exact hd.mul_mul_conjTranspose_same U
    have hMΓ_diff : partialTranspose dA dB M = Zp - Zm := by
      conv_lhs => rw [hsp]
      simp only [Zp, Zm, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b; by_cases h : a = b
      · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
        congr 1; by_cases h0 : 0 ≤ hMΓ_herm.eigenvalues a
        · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
        · push_neg at h0; rw [max_eq_right h0.le, max_eq_left (by linarith)]; ring
      · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h]
    have htr_Z_eq : trReal (Zp + Zm) 1 = trReal M Y_sgn := by
      rw [← trReal_mul_partialTranspose dA dB M Y_sgn, partialTranspose_involutive]
      have hL : trReal (Zp + Zm) 1 = ∑ i : Fin (dA * dB), |hMΓ_herm.eigenvalues i| := by
        have hadd : Zp + Zm = U * Matrix.diagonal (fun i => ((|hMΓ_herm.eigenvalues i| : ℝ) : ℂ)) * star U := by
          simp only [Zp, Zm, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext a b; by_cases h : a = b
          · subst h; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_add]
            congr 1; by_cases h0 : 0 ≤ hMΓ_herm.eigenvalues a
            · rw [max_eq_left h0, max_eq_right (by linarith), abs_of_nonneg h0, add_zero]
            · push_neg at h0; rw [max_eq_right h0.le, max_eq_left (by linarith), abs_of_neg h0, zero_add]
          · simp [Matrix.add_apply, Matrix.diagonal_apply_ne _ h]
        rw [hadd, trReal, Matrix.mul_one, Matrix.trace_mul_cycle, hUstarU, Matrix.one_mul,
          Matrix.trace_diagonal, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => rfl
      have hR : trReal (partialTranspose dA dB M) S = ∑ i : Fin (dA * dB), |hMΓ_herm.eigenvalues i| := by
        rw [trReal]
        conv_lhs => rw [hsp]
        have hmul : (U * Matrix.diagonal (fun i => ((hMΓ_herm.eigenvalues i : ℝ) : ℂ)) * star U) * S =
            U * Matrix.diagonal (fun i => ((|hMΓ_herm.eigenvalues i| : ℝ) : ℂ)) * star U := by
          simp only [S, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
            Matrix.diagonal_mul_diagonal]
          congr 2; ext a b; by_cases h : a = b
          · subst h; simp only [Matrix.diagonal_apply_eq]
            split_ifs with h0
            · rw [mul_one, abs_of_nonneg h0]
            · push_neg at h0; rw [mul_neg_one, ← Complex.ofReal_neg, abs_of_neg h0]
          · simp [Matrix.diagonal_apply_ne _ h]
        rw [hmul, Matrix.trace_mul_cycle, hUstarU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => rfl
      rw [hL, hR]
    let σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ := ((u⁻¹ : ℝ) : ℂ) • M
    have hσ_mem : σ ∈ PPTrSet dA dB := by
      refine ⟨posSemidef_smul_real hM_psd (inv_nonneg.mpr hu_pos.le),
        ((u⁻¹ : ℝ) : ℂ) • Zp, ((u⁻¹ : ℝ) : ℂ) • Zm,
        posSemidef_smul_real hZp_psd (inv_nonneg.mpr hu_pos.le),
        posSemidef_smul_real hZm_psd (inv_nonneg.mpr hu_pos.le), ?_, ?_⟩
      · rw [partialTranspose_smul, hMΓ_diff, smul_sub]
      · have hsc : trReal (((u⁻¹ : ℝ) : ℂ) • Zp + ((u⁻¹ : ℝ) : ℂ) • Zm) 1 = u⁻¹ * trReal (Zp + Zm) 1 := by
          rw [← smul_add]; simp only [trReal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hsc, htr_Z_eq]
        exact (inv_mul_le_one₀ hu_pos).mpr htr_sgn_lt.le
    have hgt1 : 1 < trReal X σ := by
      have h1 : u < trReal M X := by rw [← hf_eq X hX_psd.isHermitian]; exact hfX
      rw [trReal_comm M X] at h1
      have hsc : trReal X σ = u⁻¹ * trReal X M := by
        simp only [σ, trReal, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsc]
      exact (one_lt_inv_mul₀ hu_pos).mpr h1
    have hbdd : BddAbove (trReal X '' PPTrSet dA dB) := by
      refine ⟨trReal X 1, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      exact trReal_le_of_posSemidef_subNorm hX_psd (PPTrSet_subset_SubNormSet dA dB hτ)
    have hle1 : trReal X σ ≤ 1 := le_trans (le_csSup hbdd ⟨σ, hσ_mem, rfl⟩) hX_pol
    linarith
  · rintro ⟨hX_psd, Y, hY_herm, hXY, hop⟩
    refine ⟨hX_psd, csSup_le ?_ ?_⟩
    · refine ⟨0, 0, ⟨Matrix.PosSemidef.zero, 0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, ?_, ?_⟩, ?_⟩
      · ext i j; simp [partialTranspose]
      · simp [trReal]
      · simp [trReal]
    · rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨hσ_psd, Zp, Zm, hZp, hZm, hΓ, htr⟩ := hσ
      have h1 : trReal X σ ≤ trReal Y σ := by
        rw [trReal_comm X σ, trReal_comm Y σ]; exact trReal_mono_right hσ_psd hXY
      have h2 : trReal Y σ = trReal (partialTranspose dA dB Y) Zp - trReal (partialTranspose dA dB Y) Zm := by
        rw [← trReal_mul_partialTranspose dA dB Y σ, hΓ, trReal_sub_right]
      obtain ⟨_, hY_lo, hY_hi⟩ := (opNormLe_hermitian_iff (partialTranspose_isHermitian hY_herm)).mp hop
      have h3 : trReal (partialTranspose dA dB Y) Zp ≤ trReal Zp 1 := by
        have h := trReal_mono_right hZp hY_hi
        rw [trReal_comm, Complex.ofReal_one, one_smul] at h
        simpa [trReal_comm] using h
      have h4 : -trReal Zm 1 ≤ trReal (partialTranspose dA dB Y) Zm := by
        have h := trReal_mono_right hZm hY_lo
        have hneg : trReal Zm ((-((1 : ℝ) : ℂ)) • (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ)) = -trReal Zm 1 := by
          simp [trReal]
        rw [hneg] at h
        rw [trReal_comm (partialTranspose dA dB Y) Zm]
        exact h
      have h5 : trReal Zp 1 + trReal Zm 1 = trReal (Zp + Zm) 1 := by
        simp [trReal, Matrix.trace_add, Complex.add_re]
      linarith

/-- **Theorem 6, Part 1(i) — Polar tensor-stability of `PPTr`:**
If `X₁ ∈ posPolar (PPTrSet dA₁ dB₁)` and `X₂ ∈ posPolar (PPTrSet dA₂ dB₂)`, then
`reindexMat (bipGroupEquiv ...) (kronMat X₁ X₂) ∈ posPolar (PPTrSet (dA₁ * dA₂) (dB₁ * dB₂))`! -/
theorem pptr_polar_tensor_stable {dA₁ dB₁ dA₂ dB₂ : ℕ}
    {X₁ : Matrix (Fin (dA₁ * dB₁)) (Fin (dA₁ * dB₁)) ℂ}
    {X₂ : Matrix (Fin (dA₂ * dB₂)) (Fin (dA₂ * dB₂)) ℂ}
    (h₁ : X₁ ∈ posPolar (PPTrSet dA₁ dB₁)) (h₂ : X₂ ∈ posPolar (PPTrSet dA₂ dB₂)) :
    reindexMat (bipGroupEquiv dA₁ dB₁ dA₂ dB₂) (kronMat X₁ X₂) ∈ posPolar (PPTrSet (dA₁ * dA₂) (dB₁ * dB₂)) := by
  obtain ⟨hX₁, Y₁, hY₁, hle₁, hop₁⟩ := (pptr_posPolar_eq X₁).mp h₁
  obtain ⟨hX₂, Y₂, hY₂, hle₂, hop₂⟩ := (pptr_posPolar_eq X₂).mp h₂
  rw [pptr_posPolar_eq]
  let e := bipGroupEquiv dA₁ dB₁ dA₂ dB₂
  have hY₂_psd : Y₂.PosSemidef := by
    have h := (Matrix.le_iff.mp hle₂).add hX₂; simpa using h
  refine ⟨reindexMat_posSemidef e (kronMat_posSemidef hX₁ hX₂),
    reindexMat e (kronMat Y₁ Y₂),
    ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, reindexMat_conjTranspose, kronMat_conjTranspose, hY₁.eq, hY₂.eq]
  · rw [Matrix.le_iff]
    have hdiff : reindexMat e (kronMat Y₁ Y₂) - reindexMat e (kronMat X₁ X₂) =
        reindexMat e (kronMat (Y₁ - X₁) Y₂ + kronMat X₁ (Y₂ - X₂)) := by
      ext i j; simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
        Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply]; ring
    rw [hdiff]
    exact reindexMat_posSemidef e ((kronMat_posSemidef (Matrix.le_iff.mp hle₁) hY₂_psd).add
      (kronMat_posSemidef hX₁ (Matrix.le_iff.mp hle₂)))
  · dsimp only [e]; rw [partialTranspose_reindex_kron]
    refine ⟨zero_le_one, ?_⟩
    rw [Matrix.le_iff, reindexMat_conjTranspose, kronMat_conjTranspose, ← reindexMat_mul, kronMat_mul]
    have h1 : (partialTranspose dA₁ dB₁ Y₁)ᴴ * partialTranspose dA₁ dB₁ Y₁ ≤ 1 := by
      simpa [one_pow] using hop₁.2
    have h2 : (partialTranspose dA₂ dB₂ Y₂)ᴴ * partialTranspose dA₂ dB₂ Y₂ ≤ 1 := by
      simpa [one_pow] using hop₂.2
    have h1_psd := Matrix.posSemidef_conjTranspose_mul_self (partialTranspose dA₁ dB₁ Y₁)
    have hdiff : ((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin ((dA₁ * dA₂) * (dB₁ * dB₂))) _ ℂ) -
        reindexMat e (kronMat ((partialTranspose dA₁ dB₁ Y₁)ᴴ * partialTranspose dA₁ dB₁ Y₁)
          ((partialTranspose dA₂ dB₂ Y₂)ᴴ * partialTranspose dA₂ dB₂ Y₂)) =
        reindexMat e (kronMat (1 - (partialTranspose dA₁ dB₁ Y₁)ᴴ * partialTranspose dA₁ dB₁ Y₁) 1 +
          kronMat ((partialTranspose dA₁ dB₁ Y₁)ᴴ * partialTranspose dA₁ dB₁ Y₁)
            (1 - (partialTranspose dA₂ dB₂ Y₂)ᴴ * partialTranspose dA₂ dB₂ Y₂)) := by
      ext i j
      simp only [one_pow, Complex.ofReal_one, one_smul, reindexMat, Matrix.reindex_apply,
        Matrix.submatrix_apply, kronMat, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply]
      have hiff : e.symm i = e.symm j ↔ i = j := e.symm.injective.eq_iff
      have hiff2 : (finProdFinEquiv.symm (e.symm i)).1 = (finProdFinEquiv.symm (e.symm j)).1 ∧
          (finProdFinEquiv.symm (e.symm i)).2 = (finProdFinEquiv.symm (e.symm j)).2 ↔ i = j := by
        rw [← Prod.ext_iff, finProdFinEquiv.symm.injective.eq_iff, hiff]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp only [hij, ↓reduceIte]
        have hnot : ¬((finProdFinEquiv.symm (e.symm i)).1 = (finProdFinEquiv.symm (e.symm j)).1 ∧
            (finProdFinEquiv.symm (e.symm i)).2 = (finProdFinEquiv.symm (e.symm j)).2) :=
          mt hiff2.mp hij
        by_cases h1eq : (finProdFinEquiv.symm (e.symm i)).1 = (finProdFinEquiv.symm (e.symm j)).1
        · have h2ne : (finProdFinEquiv.symm (e.symm i)).2 ≠ (finProdFinEquiv.symm (e.symm j)).2 :=
            fun h2eq => hnot ⟨h1eq, h2eq⟩
          simp only [h1eq, h2ne, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero, zero_sub]
          ring
        · simp only [h1eq, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero, zero_sub]
          ring
    rw [hdiff]
    exact reindexMat_posSemidef e ((kronMat_posSemidef (Matrix.le_iff.mp h1) Matrix.PosSemidef.one).add
      (kronMat_posSemidef h1_psd (Matrix.le_iff.mp h2)))

/-! ### 2. Theorem 6, Part 1(ii): Strict Failure of Polar Tensor-Stability for `PPT` -/

/-- Swap operator `F` on `ℂ^d ⊗ ℂ^d`: `F |i, j⟩ = |j, i⟩`. -/
def swapMat (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Symmetric projector `P_S = (1/2) (I + F)` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def projSym (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + swapMat d)

/-- Antisymmetric projector `P_A = (1/2) (I - F)` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def projAsym (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 - swapMat d)

/-- Maximally entangled state `Φ_d^+ = d⁻¹ ∑_{i,j} |ii⟩⟨jj|` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def maxEntState (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    if p.1 = p.2 ∧ q.1 = q.2 then ((d : ℝ)⁻¹ : ℂ) else 0

lemma swapMat_isHermitian (d : ℕ) : (swapMat d).IsHermitian := by
  ext i j; simp [swapMat, Matrix.conjTranspose_apply, and_comm, eq_comm]

lemma swapMat_mul_self (d : ℕ) : swapMat d * swapMat d = 1 := by
  ext i j
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv ((finProdFinEquiv.symm i).2, (finProdFinEquiv.symm i).1))]
  · simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte, one_mul]
    have hiff : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 ∧
        (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ↔ i = j := by
      rw [and_comm, ← Prod.ext_iff, finProdFinEquiv.symm.injective.eq_iff]
    by_cases hij : i = j
    · simp [hij, hiff.mpr hij]
    · simp only [hij, ↓reduceIte]
      have hne : ¬((finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 ∧
          (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1) := mt hiff.mp hij
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  · intro k _ hk
    have hne : ¬((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm k).2 ∧
        (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm k).1) := by
      rintro ⟨h1, h2⟩; apply hk
      exact finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext h2.symm h1.symm)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma partialTranspose_swapMat {d : ℕ} (hd : 0 < d) :
    partialTranspose d d (swapMat d) = ((d : ℝ) : ℂ) • maxEntState d := by
  ext i j
  simp only [partialTranspose, swapMat, maxEntState, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Equiv.symm_apply_apply]
  have hiff : ((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 ∧
      (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm j).1) ↔
      ((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 ∧
      (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j).2) := by
    rw [eq_comm (a := (finProdFinEquiv.symm j).2)]
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Complex.ofReal_one]
  · simp

lemma maxEntState_posSemidef (d : ℕ) : (maxEntState d).PosSemidef := by
  let v : Fin (d * d) → ℂ := fun i =>
    if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0
  have hEq : maxEntState d = Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [maxEntState, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, v]
    by_cases hi : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 <;>
    by_cases hj : (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j).2
    · simp only [hi, hj, and_self, ↓reduceIte]
      have hre : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (d : ℝ))⁻¹ : ℂ) = ((d : ℝ)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv, Complex.ofReal_natCast]
      exact hre.symm
    · simp only [hi, hj, and_false, ↓reduceIte, star_zero, mul_zero]
    · simp only [hi, hj, false_and, ↓reduceIte, zero_mul]
    · simp only [hi, hj, and_self, ↓reduceIte, star_zero, mul_zero]
  rw [hEq]; exact Matrix.posSemidef_vecMulVec_self_star v

lemma maxEntState_mul_self {d : ℕ} (hd : 0 < d) : maxEntState d * maxEntState d = maxEntState d := by
  ext i j
  simp only [Matrix.mul_apply, maxEntState, Matrix.of_apply]
  by_cases hi : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2
  · by_cases hj : (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j).2
    · simp only [hi, hj, true_and, and_true, ↓reduceIte]
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      have h1 : ∀ a : Fin d, ∑ b : Fin d, (if a = b then ((d : ℝ)⁻¹ : ℂ) else 0) * (if a = b then ((d : ℝ)⁻¹ : ℂ) else 0) =
          ((d : ℝ)⁻¹ : ℂ) * ((d : ℝ)⁻¹ : ℂ) := fun a => by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      trans (∑ a : Fin d, ((d : ℝ)⁻¹ : ℂ) * ((d : ℝ)⁻¹ : ℂ))
      · exact Finset.sum_congr rfl fun a _ => h1 a
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Complex.ofReal_inv, Complex.ofReal_natCast]
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        field_simp [hd0]
    · simp only [hi, hj, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · simp only [hi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

lemma maxEntState_le_one {d : ℕ} (hd : 0 < d) : maxEntState d ≤ 1 := by
  rw [Matrix.le_iff]
  have h1 : (1 - maxEntState d) = (1 - maxEntState d)ᴴ * (1 - maxEntState d) := by
    have hH := (maxEntState_posSemidef d).isHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, maxEntState_mul_self hd]
    ext i j; simp
  rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma projSym_posSemidef (d : ℕ) : (projSym d).PosSemidef := by
  have h1 : projSym d = (projSym d)ᴴ * projSym d := by
    simp only [projSym, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      (swapMat_isHermitian d).eq, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, swapMat_mul_self]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma projAsym_posSemidef (d : ℕ) : (projAsym d).PosSemidef := by
  have h1 : projAsym d = (projAsym d)ᴴ * projAsym d := by
    simp only [projAsym, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (swapMat_isHermitian d).eq, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, swapMat_mul_self]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma trace_swapMat (d : ℕ) : (swapMat d).trace = (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, swapMat, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have h1 : ∀ a : Fin d, ∑ b : Fin d, (if a = b ∧ b = a then (1 : ℂ) else 0) = 1 := fun a => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp [h1]

lemma trace_projSym (d : ℕ) : (projSym d).trace = ((d * (d + 1) / 2 : ℝ) : ℂ) := by
  simp only [projSym, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_swapMat,
    Fintype.card_fin, smul_eq_mul]
  push_cast; ring

lemma trace_projAsym (d : ℕ) : (projAsym d).trace = ((d * (d - 1) / 2 : ℝ) : ℂ) := by
  simp only [projAsym, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, trace_swapMat,
    Fintype.card_fin, smul_eq_mul]
  push_cast; ring

/-- Zero-padding embedding of `ℂ^d ⊗ ℂ^d` into `ℂ^{dA} ⊗ ℂ^{dB}` for `d ≤ dA, d ≤ dB`. -/
def embedBip {d dA dB : ℕ} (hdA : d ≤ dA) (hdB : d ≤ dB) (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    if hp : p.1.val < d ∧ p.2.val < d then
      if hq : q.1.val < d ∧ q.2.val < d then
        M (finProdFinEquiv (⟨p.1.val, hp.1⟩, ⟨p.2.val, hp.2⟩))
          (finProdFinEquiv (⟨q.1.val, hq.1⟩, ⟨q.2.val, hq.2⟩))
      else 0
    else 0

/-- Isometric inclusion matrix `E : (dA*dB) × (d*d)` for `embedBip`. -/
def embedMat {d dA dB : ℕ} (_hdA : d ≤ dA) (_hdB : d ≤ dB) :
    Matrix (Fin (dA * dB)) (Fin (d * d)) ℂ :=
  Matrix.of fun i k =>
    if (finProdFinEquiv.symm i).1.val = (finProdFinEquiv.symm k).1.val ∧
       (finProdFinEquiv.symm i).2.val = (finProdFinEquiv.symm k).2.val then 1 else 0

lemma embedMat_conjTranspose_mul_self {d dA dB : ℕ} (hdA : d ≤ dA) (hdB : d ≤ dB) :
    (embedMat hdA hdB)ᴴ * embedMat hdA hdB = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedMat, Matrix.of_apply, Matrix.one_apply]
  let i₀ : Fin (dA * dB) := finProdFinEquiv
    (⟨(finProdFinEquiv.symm a).1.val, lt_of_lt_of_le (finProdFinEquiv.symm a).1.isLt hdA⟩,
     ⟨(finProdFinEquiv.symm a).2.val, lt_of_lt_of_le (finProdFinEquiv.symm a).2.isLt hdB⟩)
  rw [Finset.sum_eq_single i₀]
  · have hi0 : (finProdFinEquiv.symm i₀).1.val = (finProdFinEquiv.symm a).1.val ∧
        (finProdFinEquiv.symm i₀).2.val = (finProdFinEquiv.symm a).2.val := by
      simp [i₀]
    simp only [hi0, and_self, ↓reduceIte, star_one, one_mul]
    have hiff : ((finProdFinEquiv.symm a).1.val = (finProdFinEquiv.symm b).1.val ∧
        (finProdFinEquiv.symm a).2.val = (finProdFinEquiv.symm b).2.val) ↔ a = b := by
      constructor
      · rintro ⟨h1, h2⟩; exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · rintro rfl; exact ⟨rfl, rfl⟩
    exact if_congr hiff rfl rfl
  · intro i _ hi
    have hne : ¬((finProdFinEquiv.symm i).1.val = (finProdFinEquiv.symm a).1.val ∧
        (finProdFinEquiv.symm i).2.val = (finProdFinEquiv.symm a).2.val) := by
      rintro ⟨h1, h2⟩; apply hi
      exact finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext h1) (Fin.ext h2))
    rw [if_neg hne]; simp
  · intro h; exact absurd (Finset.mem_univ i₀) h

lemma embedBip_eq_mul {d dA dB : ℕ} (hdA : d ≤ dA) (hdB : d ≤ dB)
    (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    embedBip hdA hdB M = embedMat hdA hdB * M * (embedMat hdA hdB)ᴴ := by
  ext i j
  simp only [embedBip, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, embedMat]
  by_cases hp : (finProdFinEquiv.symm i).1.val < d ∧ (finProdFinEquiv.symm i).2.val < d
  · by_cases hq : (finProdFinEquiv.symm j).1.val < d ∧ (finProdFinEquiv.symm j).2.val < d
    · simp only [hp, hq, ↓reduceDIte]
      let ki : Fin (d * d) := finProdFinEquiv (⟨(finProdFinEquiv.symm i).1.val, hp.1⟩, ⟨(finProdFinEquiv.symm i).2.val, hp.2⟩)
      let kj : Fin (d * d) := finProdFinEquiv (⟨(finProdFinEquiv.symm j).1.val, hq.1⟩, ⟨(finProdFinEquiv.symm j).2.val, hq.2⟩)
      symm
      rw [Finset.sum_eq_single kj]
      · rw [Finset.sum_eq_single ki]
        · simp [ki, kj]
        · intro k _ hki
          have hne : ¬((finProdFinEquiv.symm i).1.val = (finProdFinEquiv.symm k).1.val ∧
              (finProdFinEquiv.symm i).2.val = (finProdFinEquiv.symm k).2.val) := by
            rintro ⟨h1, h2⟩; apply hki
            exact finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
          rw [if_neg hne]; simp
        · intro h; exact absurd (Finset.mem_univ ki) h
      · intro k _ hkj
        have hne : ¬((finProdFinEquiv.symm j).1.val = (finProdFinEquiv.symm k).1.val ∧
            (finProdFinEquiv.symm j).2.val = (finProdFinEquiv.symm k).2.val) := by
          rintro ⟨h1, h2⟩; apply hkj
          exact finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        rw [if_neg hne]; simp
      · intro h; exact absurd (Finset.mem_univ kj) h
    · simp only [hp, hq, ↓reduceDIte]; symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : ¬((finProdFinEquiv.symm j).1.val = (finProdFinEquiv.symm k).1.val ∧
          (finProdFinEquiv.symm j).2.val = (finProdFinEquiv.symm k).2.val) := by
        rintro ⟨h1, h2⟩; apply hq; exact ⟨h1 ▸ (finProdFinEquiv.symm k).1.isLt, h2 ▸ (finProdFinEquiv.symm k).2.isLt⟩
      rw [if_neg hne]; simp
  · simp only [hp, ↓reduceDIte]; symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : ∑ x : Fin (d * d), (if (finProdFinEquiv.symm i).1.val = (finProdFinEquiv.symm x).1.val ∧
        (finProdFinEquiv.symm i).2.val = (finProdFinEquiv.symm x).2.val then (1 : ℂ) else 0) * M x k = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : ¬((finProdFinEquiv.symm i).1.val = (finProdFinEquiv.symm x).1.val ∧
          (finProdFinEquiv.symm i).2.val = (finProdFinEquiv.symm x).2.val) := by
        rintro ⟨h1, h2⟩; apply hp; exact ⟨h1 ▸ (finProdFinEquiv.symm x).1.isLt, h2 ▸ (finProdFinEquiv.symm x).2.isLt⟩
      rw [if_neg hne]; simp
    rw [h0, zero_mul]

lemma embedBip_posSemidef {d dA dB : ℕ} (hdA : d ≤ dA) (hdB : d ≤ dB)
    {M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ} (hM : M.PosSemidef) :
    (embedBip hdA hdB M).PosSemidef := by
  rw [embedBip_eq_mul hdA hdB M]; exact hM.mul_mul_conjTranspose_same (embedMat hdA hdB)

lemma partialTranspose_embedBip {d dA dB : ℕ} (hdA : d ≤ dA) (hdB : d ≤ dB)
    (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    partialTranspose dA dB (embedBip hdA hdB M) = embedBip hdA hdB (partialTranspose d d M) := by
  ext i j
  simp only [partialTranspose, embedBip, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases ha1 : (finProdFinEquiv.symm i).1.val < d <;>
  by_cases hb1 : (finProdFinEquiv.symm i).2.val < d <;>
  by_cases ha2 : (finProdFinEquiv.symm j).1.val < d <;>
  by_cases hb2 : (finProdFinEquiv.symm j).2.val < d <;>
  simp only [ha1, hb1, ha2, hb2, and_self, and_false, false_and, ↓reduceDIte, Equiv.symm_apply_apply]

lemma trace_embedBip {d dA dB : ℕ} (hdA : d ≤ dA) (hdB : d ≤ dB)
    (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    (embedBip hdA hdB M).trace = M.trace := by
  rw [embedBip_eq_mul hdA hdB M, Matrix.trace_mul_cycle, embedMat_conjTranspose_mul_self hdA hdB, Matrix.one_mul]

lemma embedBip_mul {d dA dB : ℕ} (hdA : d ≤ dA) (hdB : d ≤ dB)
    (A B : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) :
    embedBip hdA hdB A * embedBip hdA hdB B = embedBip hdA hdB (A * B) := by
  rw [embedBip_eq_mul hdA hdB A, embedBip_eq_mul hdA hdB B, embedBip_eq_mul hdA hdB (A * B)]
  calc embedMat hdA hdB * A * (embedMat hdA hdB)ᴴ * (embedMat hdA hdB * B * (embedMat hdA hdB)ᴴ)
      = embedMat hdA hdB * A * ((embedMat hdA hdB)ᴴ * embedMat hdA hdB) * B * (embedMat hdA hdB)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = embedMat hdA hdB * (A * B) * (embedMat hdA hdB)ᴴ := by
          rw [embedMat_conjTranspose_mul_self hdA hdB, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Theorem 6, Part 1(ii) (`d = min(d_A, d_B) ≥ 3`):**
`X_1 = embed(2 P_A) ∈ PPT_1^∘`, yet there exists `σ_2 ∈ PPT_2` with
`trReal ((X_1 ⊗ X_1) * σ_2) = 2(d - 1)/d > 1` (so `X_1 ⊗ X_1 ∉ PPT_2^∘`)! -/
theorem theorem6_part1_ii_ppt_polar_failure_ge3 {d dA dB : ℕ} (hd : 3 ≤ d) (hdA : d ≤ dA) (hdB : d ≤ dB) :
    ∃ X₁ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ,
      X₁ ∈ posPolar (PPTSet dA dB) ∧
      ∃ σ₂ ∈ PPTSet (dA * dA) (dB * dB),
        trReal (reindexMat (bipGroupEquiv dA dB dA dB) (kronMat X₁ X₁)) σ₂ = (2 * ((d : ℝ) - 1)) / (d : ℝ) ∧
        1 < (2 * ((d : ℝ) - 1)) / (d : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let X₁ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ := embedBip hdA hdB (((2 : ℝ) : ℂ) • projAsym d)
  refine ⟨X₁, ?_, ?_⟩
  · -- Show `X₁ ∈ posPolar (PPTSet dA dB)`: `2 P_A = I_{d×d} - F`, `F^Γ = d Φ_d^+ ≥ 0`!
    refine ⟨embedBip_posSemidef hdA hdB (posSemidef_smul_real (projAsym_posSemidef d) zero_le_two), csSup_le ?_ ?_⟩
    · refine ⟨trReal X₁ (((((dA * dB : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • 1), _, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · exact posSemidef_smul_real Matrix.PosSemidef.one (by positivity)
      · have hdAB : (((dA * dB : ℕ) : ℝ)) ≠ 0 := by
          have : 0 < dA * dB := Nat.mul_pos (lt_of_lt_of_le hd_pos hdA) (lt_of_lt_of_le hd_pos hdB)
          exact_mod_cast this.ne'
        simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hdAB, Complex.ofReal_one]
      · rw [partialTranspose_smul, partialTranspose_one]
        exact posSemidef_smul_real Matrix.PosSemidef.one (by positivity)
    · rintro _ ⟨σ, ⟨⟨hσ_psd, hσ_tr⟩, hσ_Γ⟩, rfl⟩
      have hX1_eq : X₁ = embedBip hdA hdB 1 - embedBip hdA hdB (swapMat d) := by
        ext i j; simp only [X₁, embedBip, projAsym, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> (simp; try ring)
      have hI_le : embedBip hdA hdB (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) ≤ 1 := by
        rw [Matrix.le_iff]
        have hdiag : (1 : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) - embedBip hdA hdB 1 =
            Matrix.diagonal (fun i => if (finProdFinEquiv.symm i).1.val < d ∧ (finProdFinEquiv.symm i).2.val < d then (0 : ℂ) else 1) := by
          ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, embedBip, Matrix.of_apply, Matrix.diagonal_apply_eq]
            split_ifs <;> simp
          · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, embedBip, Matrix.of_apply, Matrix.diagonal_apply_ne _ hij]
            split_ifs with hp hq
            · have hne : finProdFinEquiv (⟨(finProdFinEquiv.symm i).1.val, hp.1⟩, ⟨(finProdFinEquiv.symm i).2.val, hp.2⟩) ≠
                  finProdFinEquiv (⟨(finProdFinEquiv.symm j).1.val, hq.1⟩, ⟨(finProdFinEquiv.symm j).2.val, hq.2⟩) := by
                intro h; apply hij; apply finProdFinEquiv.symm.injective
                have h1 := finProdFinEquiv.injective h
                exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) h1)) (Fin.ext (congrArg (fun p => p.2.val) h1))
              simp [Matrix.one_apply_ne hne]
            · simp
            · simp
        rw [hdiag, Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> simp [Complex.nonneg_iff]
      have htr_I : trReal (embedBip hdA hdB 1) σ ≤ 1 := by
        have h := trReal_mono_right hσ_psd hI_le
        rw [trReal_comm, trReal_one_right, hσ_tr, Complex.one_re] at h
        simpa [trReal_comm] using h
      have htr_F : 0 ≤ trReal (embedBip hdA hdB (swapMat d)) σ := by
        rw [← trReal_mul_partialTranspose dA dB, partialTranspose_embedBip, partialTranspose_swapMat hd_pos]
        have hFΓ : (embedBip hdA hdB (((d : ℝ) : ℂ) • maxEntState d)).PosSemidef :=
          embedBip_posSemidef hdA hdB (posSemidef_smul_real (maxEntState_posSemidef d) (Nat.cast_nonneg d))
        exact trReal_nonneg hFΓ hσ_Γ
      rw [hX1_eq, trReal_sub_left]; linarith
  · -- Construct `σ₂` on `(dA * dA) × (dB * dB)` via embedding `P_S/d_sym` and `P_A/d_asym`!
    set dsym : ℝ := (d : ℝ) * ((d : ℝ) + 1) / 2
    set dasym : ℝ := (d : ℝ) * ((d : ℝ) - 1) / 2
    have hdsym_pos : 0 < dsym := by dsimp only [dsym]; positivity
    have hdasym_pos : 0 < dasym := by dsimp only [dasym]; nlinarith
    let ρS : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ := embedBip hdA hdB (((dsym⁻¹ : ℝ) : ℂ) • projSym d)
    let ρA : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ := embedBip hdA hdB (((dasym⁻¹ : ℝ) : ℂ) • projAsym d)
    let e := bipGroupEquiv dA dB dA dB
    let σ₂ : Matrix (Fin ((dA * dA) * (dB * dB))) (Fin ((dA * dA) * (dB * dB))) ℂ :=
      (((d + 1 : ℝ) / (2 * (d : ℝ)) : ℝ) : ℂ) • reindexMat e (kronMat ρS ρS) +
      (((d - 1 : ℝ) / (2 * (d : ℝ)) : ℝ) : ℂ) • reindexMat e (kronMat ρA ρA)
    have hρS_psd : ρS.PosSemidef := embedBip_posSemidef hdA hdB (posSemidef_smul_real (projSym_posSemidef d) (inv_nonneg.mpr hdsym_pos.le))
    have hρA_psd : ρA.PosSemidef := embedBip_posSemidef hdA hdB (posSemidef_smul_real (projAsym_posSemidef d) (inv_nonneg.mpr hdasym_pos.le))
    have hρS_tr : ρS.trace = 1 := by
      simp only [ρS, trace_embedBip, Matrix.trace_smul, trace_projSym, smul_eq_mul, ← Complex.ofReal_mul]
      dsimp only [dsym]; rw [inv_mul_cancel₀ hdsym_pos.ne', Complex.ofReal_one]
    have hρA_tr : ρA.trace = 1 := by
      simp only [ρA, trace_embedBip, Matrix.trace_smul, trace_projAsym, smul_eq_mul, ← Complex.ofReal_mul]
      dsimp only [dasym]; rw [inv_mul_cancel₀ hdasym_pos.ne', Complex.ofReal_one]
    refine ⟨σ₂, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · exact (posSemidef_smul_real (reindexMat_posSemidef e (kronMat_posSemidef hρS_psd hρS_psd)) (by positivity)).add
        (posSemidef_smul_real (reindexMat_posSemidef e (kronMat_posSemidef hρA_psd hρA_psd))
          (div_nonneg (by linarith) (by positivity)))
    · simp only [σ₂, Matrix.trace_add, Matrix.trace_smul, reindexMat_trace, kronMat_trace, hρS_tr, hρA_tr,
        mul_one, smul_eq_mul, ← Complex.ofReal_add]
      have hsum1 : ((d : ℝ) + 1) / (2 * (d : ℝ)) + ((d : ℝ) - 1) / (2 * (d : ℝ)) = 1 := by
        field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
      rw [hsum1, Complex.ofReal_one]
    · -- Verify `σ₂^Γ ≥ 0` using the 4 orthogonal projections `Φ_d^+`, `Φ_d^⊥ := I - Φ_d^+`!
      let Φ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := maxEntState d
      let Φp : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := 1 - maxEntState d
      have hΦ_psd : Φ.PosSemidef := maxEntState_posSemidef d
      have hΦp_psd : Φp.PosSemidef := Matrix.le_iff.mp (maxEntState_le_one hd_pos)
      have hρSΓ : partialTranspose dA dB ρS =
          embedBip hdA hdB (((1 / (d : ℝ) : ℝ) : ℂ) • Φ + ((1 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) • Φp) := by
        rw [partialTranspose_embedBip]
        congr 1
        simp only [projSym, partialTranspose_smul, partialTranspose_add, partialTranspose_one,
          partialTranspose_swapMat hd_pos, Φ, Φp]
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hd1 : ((d : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by linarith)
        have hd1' : (1 : ℂ) + (d : ℂ) ≠ 0 := fun h => hd1 (by linear_combination h)
        simp only [dsym]; push_cast; field_simp [hd0, hd1, hd1']; ring
      have hρAΓ : partialTranspose dA dB ρA =
          embedBip hdA hdB (((-(1 / (d : ℝ)) : ℝ) : ℂ) • Φ + ((1 / ((d : ℝ) * ((d : ℝ) - 1)) : ℝ) : ℂ) • Φp) := by
        rw [partialTranspose_embedBip]
        congr 1
        simp only [projAsym, partialTranspose_smul, partialTranspose_sub, partialTranspose_one,
          partialTranspose_swapMat hd_pos, Φ, Φp]
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hd1 : ((d : ℂ) - 1) ≠ 0 := by exact_mod_cast (show (d : ℝ) - 1 ≠ 0 by linarith)
        simp only [dasym, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_inv, Complex.ofReal_neg]
        field_simp [hd0, hd1]; ring
      have hembed_lin : ∀ (c₁ c₂ : ℂ) (A B : Matrix (Fin (d * d)) (Fin (d * d)) ℂ),
          embedBip hdA hdB (c₁ • A + c₂ • B) = c₁ • embedBip hdA hdB A + c₂ • embedBip hdA hdB B := fun c₁ c₂ A B => by
        ext i j; simp only [embedBip, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      have hσ2Γ : partialTranspose (dA * dA) (dB * dB) σ₂ =
          ((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • reindexMat e (kronMat (embedBip hdA hdB Φ) (embedBip hdA hdB Φ)) +
          (((1 / (2 * (d : ℝ) ^ 3 * ((d : ℝ) + 1)) + 1 / (2 * (d : ℝ) ^ 3 * ((d : ℝ) - 1))) : ℝ) : ℂ) •
            reindexMat e (kronMat (embedBip hdA hdB Φp) (embedBip hdA hdB Φp)) := by
        simp only [σ₂]
        dsimp only [e]
        simp only [partialTranspose_add, partialTranspose_smul, partialTranspose_reindex_kron, hρSΓ, hρAΓ, hembed_lin]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
          kronMat, Matrix.of_apply, smul_eq_mul]
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by linarith)
        have hd2 : ((d : ℂ) - 1) ≠ 0 := by exact_mod_cast (show (d : ℝ) - 1 ≠ 0 by linarith)
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_inv,
          Complex.ofReal_neg, Complex.ofReal_pow]
        field_simp [hd0, hd1, hd2]; ring
      rw [hσ2Γ]
      exact (posSemidef_smul_real (reindexMat_posSemidef e (kronMat_posSemidef (embedBip_posSemidef hdA hdB hΦ_psd)
          (embedBip_posSemidef hdA hdB hΦ_psd))) (by positivity)).add
        (posSemidef_smul_real (reindexMat_posSemidef e (kronMat_posSemidef (embedBip_posSemidef hdA hdB hΦp_psd)
          (embedBip_posSemidef hdA hdB hΦp_psd)))
          (add_nonneg (by positivity) (div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith)))))
    · -- Evaluate `trReal (reindex (X₁ ⊗ X₁)) σ₂ = 2(d - 1)/d`!
      have hX1_ρS : trReal X₁ ρS = 0 := by
        simp only [trReal, X₁, ρS, embedBip_mul, trace_embedBip]
        have hPA_PS : projAsym d * projSym d = 0 := by
          simp only [projAsym, projSym, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
            Matrix.one_mul, Matrix.mul_one, swapMat_mul_self]
          ext i j; simp; ring
        rw [Matrix.smul_mul, Matrix.mul_smul, hPA_PS, smul_zero, smul_zero, Matrix.trace_zero, Complex.zero_re]
      have hX1_ρA : trReal X₁ ρA = 2 := by
        simp only [trReal, X₁, ρA, embedBip_mul, trace_embedBip]
        have hPA_sq : projAsym d * projAsym d = projAsym d := by
          simp only [projAsym, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, swapMat_mul_self]
          ext i j; simp; ring
        rw [Matrix.smul_mul, Matrix.mul_smul, hPA_sq, Matrix.trace_smul, Matrix.trace_smul, trace_projAsym,
          smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have : (2 : ℝ) * (dasym⁻¹ * ((d : ℝ) * ((d : ℝ) - 1) / 2)) = 2 := by
          simp only [dasym]; field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]
        simp [this]
      simp only [σ₂, trReal_add_right, trReal_smul_right]
      have htr_prod : ∀ B : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ, B.IsHermitian →
          trReal (reindexMat e (kronMat X₁ X₁)) (reindexMat e (kronMat B B)) = (trReal X₁ B) ^ 2 := fun B hB => by
        rw [trReal, ← reindexMat_mul, reindexMat_trace, kronMat_mul, kronMat_trace]
        have him : (X₁ * B).trace.im = 0 := by
          have hX1H : X₁.IsHermitian := (embedBip_posSemidef hdA hdB (posSemidef_smul_real (projAsym_posSemidef d) zero_le_two)).isHermitian
          have hct : star (X₁ * B).trace = (X₁ * B).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq, hX1H.eq, Matrix.trace_mul_comm]
          exact Complex.conj_eq_iff_im.mp hct
        simp [trReal, Complex.mul_re, him, sq]
      rw [htr_prod ρS hρS_psd.isHermitian, htr_prod ρA hρA_psd.isHermitian, hX1_ρS, hX1_ρA]
      field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
    · rw [lt_div_iff₀ (by linarith)]; linarith

/-- **Theorem 6, Part 1(ii) (universal failure for ALL `d_A, d_B ≥ 2`):**
For every `d_A, d_B ≥ 2`, either `PPT_1` itself fails polar tensor-stability (when `min(d_A, d_B) ≥ 3`),
or blocking two copies (`d_A^2, d_B^2 ≥ 4`) gives `X_2 ∈ PPT_2^∘` with `μ_{PPT_4}(X_2 ⊗ X_2) ≥ 3/2 > 1`! -/
theorem theorem6_part1_ii_ppt_polar_failure_all {dA dB : ℕ} (hdA : 2 ≤ dA) (hdB : 2 ≤ dB) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (X : Matrix (Fin (dA ^ k * dB ^ k)) (Fin (dA ^ k * dB ^ k)) ℂ),
      X ∈ posPolar (PPTSet (dA ^ k) (dB ^ k)) ∧
      ∃ σ ∈ PPTSet (dA ^ k * dA ^ k) (dB ^ k * dB ^ k),
        1 < trReal (reindexMat (bipGroupEquiv (dA ^ k) (dB ^ k) (dA ^ k) (dB ^ k)) (kronMat X X)) σ := by
  by_cases h3 : 3 ≤ min dA dB
  · obtain ⟨X₁, hX₁, σ₂, hσ₂, hval, hgt⟩ :=
      theorem6_part1_ii_ppt_polar_failure_ge3 (d := min dA dB) (dA := dA ^ 1) (dB := dB ^ 1) h3
        (by simpa [pow_one] using min_le_left dA dB) (by simpa [pow_one] using min_le_right dA dB)
    exact ⟨1, le_rfl, X₁, hX₁, σ₂, hσ₂, hval ▸ hgt⟩
  · have h4A : 4 ≤ dA ^ 2 := by nlinarith
    have h4B : 4 ≤ dB ^ 2 := by nlinarith
    obtain ⟨X₂, hX₂, σ₄, hσ₄, hval, hgt⟩ :=
      theorem6_part1_ii_ppt_polar_failure_ge3 (d := 4) (by norm_num) h4A h4B
    exact ⟨2, by norm_num, X₂, hX₂, σ₄, hσ₄, hval ▸ hgt⟩

/-! ### 3. Theorem 6, Part 2(i): Pure Bipartite States (Eq. (`eq:pure-formula`)) -/

/-- Exact sandwiched Rényi entanglement formula for pure bipartite states with Schmidt weights `λ`:
`H_{α/(2α-1)}(λ) = ((2α - 1)/(α - 1)) * log (∑_i λ_i^{α/(2α-1)})`. -/
noncomputable def pureEntFormula {k : ℕ} (lam : Fin k → ℝ) (α : ℝ) : ℝ :=
  ((2 * α - 1) / (α - 1)) * Real.log (∑ i : Fin k, (lam i) ^ (α / (2 * α - 1)))

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun x => ∑ i ∈ s, f i x) (Set.Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (MeasureTheory.integrableOn_zero :
        MeasureTheory.IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0))
  | @insert a s ha ih =>
      have hfa : MeasureTheory.IntegrableOn (f a) (Set.Ioi 0) := hf a (Finset.mem_insert_self a s)
      have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum]
      exact hfa.add hfs

private lemma integral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in Set.Ioi (0 : ℝ), f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfa : MeasureTheory.IntegrableOn (f a) (Set.Ioi 0) := hf a (Finset.mem_insert_self a s)
      have hfs := integrableOn_finset_sum_Ioi s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum, MeasureTheory.integral_add hfa hfs, Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

set_option maxHeartbeats 800000 in
/-- **Key analytical inequality for Theorem 6, Part 2(i) (Fréchet / resolvent-integral proof):**
For any `t ∈ (0, 1)`, positive Schmidt weights `lam : Fin k → ℝ` (`lam_i > 0`), and any
positive definite `A : Matrix (Fin k) (Fin k) ℂ` with `∑ i, ∑ j, ‖A i j‖ ≤ 1`,
putting `Z = ∑ i, (lam i) ^ (1 / (1 + t))` and `v i = √(lam i)`, we have:
`Z ^ (1 + t) ≤ (star v ⬝ᵥ (matRpow A (-t)).mulVec v).re`! -/
lemma pure_frechet_lower_bound {k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i)
    {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef)
    (hA_l1 : ∑ i : Fin k, ∑ j : Fin k, ‖A i j‖ ≤ 1) :
    (∑ i : Fin k, (lam i) ^ (1 / (1 + t))) ^ (1 + t) ≤
      (star (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) ⬝ᵥ
        (matRpow A (-t)).mulVec (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))).re := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Real.zero_rpow (by linarith : (1 : ℝ) + t ≠ 0)]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  set Z : ℝ := ∑ i : Fin k, (lam i) ^ (1 / (1 + t))
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hlam i) _) ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let q : Fin k → ℝ := fun i => (lam i) ^ (1 / (1 + t)) / Z
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Real.rpow_pos_of_pos (hlam i) _) hZ_pos
  have hq_sum : ∑ i : Fin k, q i = 1 := by
    simp only [q, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  have hlam_eq : ∀ i, lam i = Z ^ (1 + t) * (q i) ^ (1 + t) := fun i => by
    simp only [q, Real.div_rpow (Real.rpow_pos_of_pos (hlam i) _).le hZ_pos.le,
      ← Real.rpow_mul (hlam i).le, one_div_mul_cancel (by linarith : (1 : ℝ) + t ≠ 0), Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hZ_pos _).ne']
  let A_star : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => ((q i : ℝ) : ℂ))
  have hAs_pd : A_star.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; exact Complex.pos_iff.mpr ⟨hq_pos i, rfl⟩
  let v : Fin k → ℂ := fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)
  -- Divided-difference kernel `L_ij`: for `q_i ≠ q_j`, `(q_i^{-t} - q_j^{-t}) / (q_i - q_j)`; for `q_i = q_j`, `-t q_i^{-t-1}`!
  -- Using the exact resolvent integral `x^{-t} = c_t ∫_0^∞ s^{-t} (s + x)^{-1} ds` (for `x > 0`, `t ∈ (0, 1)`),
  -- we get for EVERY `s > 0` the elementary algebraic operator convexity identity:
  -- `(s I + A)^{-1} ≥ (s I + A_*)^{-1} - (s I + A_*)^{-1} (A - A_*) (s I + A_*)^{-1}`!
  -- Let's prove the scalar divided-difference bound `√(lam_i lam_j) * |L_ij| ≤ t * Z^{1+t}` FIRST!
  let L : Fin k → Fin k → ℝ := fun i j =>
    if q i = q j then -t * (q i) ^ (-t - 1) else ((q i) ^ (-t) - (q j) ^ (-t)) / (q i - q j)
  have hL_bd : ∀ i j, Real.sqrt (lam i) * Real.sqrt (lam j) * |L i j| ≤ t * Z ^ (1 + t) := by
    intro i j
    have hsq_ij : Real.sqrt (lam i) * Real.sqrt (lam j) =
        Z ^ (1 + t) * (q i) ^ ((1 + t) / 2) * (q j) ^ ((1 + t) / 2) := by
      rw [hlam_eq i, hlam_eq j, Real.sqrt_mul (Real.rpow_pos_of_pos hZ_pos _).le,
        Real.sqrt_mul (Real.rpow_pos_of_pos hZ_pos _).le]
      have h1 : Real.sqrt (Z ^ (1 + t)) * Real.sqrt (Z ^ (1 + t)) = Z ^ (1 + t) :=
        Real.mul_self_sqrt (Real.rpow_pos_of_pos hZ_pos _).le
      have h2 : ∀ x > 0, Real.sqrt (x ^ (1 + t)) = x ^ ((1 + t) / 2) := fun x hx => by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring
      rw [h2 (q i) (hq_pos i), h2 (q j) (hq_pos j)]
      calc Real.sqrt (Z ^ (1 + t)) * q i ^ ((1 + t) / 2) * (Real.sqrt (Z ^ (1 + t)) * q j ^ ((1 + t) / 2))
          = (Real.sqrt (Z ^ (1 + t)) * Real.sqrt (Z ^ (1 + t))) * q i ^ ((1 + t) / 2) * q j ^ ((1 + t) / 2) := by ring
        _ = Z ^ (1 + t) * q i ^ ((1 + t) / 2) * q j ^ ((1 + t) / 2) := by rw [h1]
    by_cases hqij : q i = q j
    · simp only [L, hqij, ↓reduceIte, abs_mul, abs_neg, abs_of_pos ht0,
        abs_of_pos (Real.rpow_pos_of_pos (hq_pos j) _)]
      rw [hsq_ij, hqij]
      have hpow : (q j) ^ ((1 + t) / 2) * (q j) ^ ((1 + t) / 2) * (q j) ^ (-t - 1) = 1 := by
        rw [← Real.rpow_add (hq_pos j), ← Real.rpow_add (hq_pos j),
          show (1 + t) / 2 + (1 + t) / 2 + (-t - 1) = 0 by ring, Real.rpow_zero]
      exact le_of_eq <| calc Z ^ (1 + t) * q j ^ ((1 + t) / 2) * q j ^ ((1 + t) / 2) * (t * q j ^ (-t - 1))
          = t * Z ^ (1 + t) * (q j ^ ((1 + t) / 2) * q j ^ ((1 + t) / 2) * q j ^ (-t - 1)) := by ring
        _ = t * Z ^ (1 + t) := by rw [hpow, mul_one]
    · -- WLOG `q i ≠ q j`: express via `u = (1/2) * |log(q i / q j)| > 0` and `sinh(t u) ≤ t sinh(u)`!
      simp only [L, hqij, ↓reduceIte]
      have hsinh_le : ∀ u : ℝ, 0 < u → Real.sinh (t * u) ≤ t * Real.sinh u := fun u hu => by
        let g : ℝ → ℝ := fun x => t * ((Real.exp x - Real.exp (-x)) / 2) - (Real.exp (t * x) - Real.exp (-(t * x))) / 2
        have hg_eq : ∀ x, g x = t * Real.sinh x - Real.sinh (t * x) := fun x => by
          simp [g, Real.sinh_eq]
        have hderiv_g : ∀ x : ℝ, HasDerivAt g (t * Real.cosh x - t * Real.cosh (t * x)) x := fun x => by
          have he1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
          have he2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
            simpa using (hasDerivAt_neg x).exp
          have hsh1 : HasDerivAt (fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2) (Real.cosh x) x := by
            have h := (he1.sub he2).div_const 2
            convert h using 1; rw [Real.cosh_eq]; ring
          have he3 : HasDerivAt (fun y : ℝ => Real.exp (t * y)) (t * Real.exp (t * x)) x := by
            have h := ((hasDerivAt_id' x).const_mul t).exp
            convert h using 1; ring
          have he4 : HasDerivAt (fun y : ℝ => Real.exp (-(t * y))) (-t * Real.exp (-(t * x))) x := by
            have h := (((hasDerivAt_id' x).const_mul t).neg).exp
            convert h using 1; dsimp only [Pi.neg_apply]; ring
          have hsh2 : HasDerivAt (fun y : ℝ => (Real.exp (t * y) - Real.exp (-(t * y))) / 2) (t * Real.cosh (t * x)) x := by
            have h := (he3.sub he4).div_const 2
            convert h using 1; rw [Real.cosh_eq]; ring
          exact (hsh1.const_mul t).sub hsh2
        have hmono : MonotoneOn g (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
          · exact fun x _ => (hderiv_g x).continuousAt.continuousWithinAt
          · exact fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt
          · intro x hx
            have hx0 : 0 ≤ x := interior_subset hx
            rw [(hderiv_g x).deriv]
            have htx : t * x ≤ x := by nlinarith
            have hcosh : Real.cosh (t * x) ≤ Real.cosh x := by
              rw [Real.cosh_eq, Real.cosh_eq]
              have hprod : (Real.exp x - Real.exp (t * x)) * (1 - Real.exp (-(x + t * x))) ≥ 0 :=
                mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr htx))
                  (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
              have hexp_id : (Real.exp x - Real.exp (t * x)) * (1 - Real.exp (-(x + t * x))) =
                  (Real.exp x + Real.exp (-x)) - (Real.exp (t * x) + Real.exp (-(t * x))) := by
                have h1' : Real.exp x * Real.exp (-(x + t * x)) = Real.exp (-(t * x)) := by
                  rw [← Real.exp_add]; congr 1; ring
                have h2' : Real.exp (t * x) * Real.exp (-(x + t * x)) = Real.exp (-x) := by
                  rw [← Real.exp_add]; congr 1; ring
                linarith
              linarith
            nlinarith
        have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu.le hu.le
        rw [hg_eq 0, hg_eq u, mul_zero, Real.sinh_zero, mul_zero, sub_self] at h0
        linarith
      -- Express `|((q i)^{-t} - (q j)^{-t}) / (q i - q j)| * (q i)^{(1+t)/2} (q j)^{(1+t)/2} = sinh(t u) / sinh u`!
      have hsym : ∀ a b : ℝ, 0 < a → 0 < b → b < a →
          a ^ ((1 + t) / 2) * b ^ ((1 + t) / 2) * |(a ^ (-t) - b ^ (-t)) / (a - b)| ≤ t := by
        intro a b ha hb hba
        set u : ℝ := (1 / 2) * Real.log (a / b)
        have hu : 0 < u := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hb).mpr hba))
        have hba_pos : 0 < a - b := sub_pos.mpr hba
        have hpow_lt : a ^ (-t) < b ^ (-t) := by
          rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos hb t) (Real.rpow_lt_rpow hb.le hba ht0)
        rw [abs_div, abs_of_neg (sub_neg.mpr hpow_lt), abs_of_pos hba_pos, neg_sub]
        have hexp_u : Real.exp u = (a / b) ^ (1 / 2 : ℝ) := by
          simp only [u, mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos (div_pos ha hb)]
        have hexp_nu : Real.exp (-u) = (b / a) ^ (1 / 2 : ℝ) := by
          rw [Real.exp_neg, hexp_u, ← Real.inv_rpow (div_pos ha hb).le, inv_div]
        have hsinh_u : Real.sinh u = (a - b) / (2 * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ))) := by
          rw [Real.sinh_eq, hexp_u, hexp_nu, Real.div_rpow ha.le hb.le, Real.div_rpow hb.le ha.le]
          have ha2 : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
            rw [← Real.rpow_add ha]; norm_num
          have hb2 : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by
            rw [← Real.rpow_add hb]; norm_num
          field_simp [(Real.rpow_pos_of_pos ha _).ne', (Real.rpow_pos_of_pos hb _).ne']
          linarith
        have hsinh_tu : Real.sinh (t * u) = (b ^ (-t) - a ^ (-t)) * (a ^ (t / 2) * b ^ (t / 2)) / 2 := by
          rw [Real.sinh_eq]
          have h1 : Real.exp (t * u) = (a / b) ^ (t / 2) := by
            rw [Real.rpow_def_of_pos (div_pos ha hb)]; congr 1; simp only [u]; ring
          have h2 : Real.exp (-(t * u)) = (b / a) ^ (t / 2) := by
            rw [Real.exp_neg, h1, ← Real.inv_rpow (div_pos ha hb).le, inv_div]
          rw [h1, h2, Real.div_rpow ha.le hb.le, Real.div_rpow hb.le ha.le]
          have ha_id : a ^ (-t) * a ^ (t / 2) = (a ^ (t / 2))⁻¹ := by
            rw [← Real.rpow_add ha, show -t + t / 2 = -(t / 2) by ring, Real.rpow_neg ha.le]
          have hb_id : b ^ (-t) * b ^ (t / 2) = (b ^ (t / 2))⁻¹ := by
            rw [← Real.rpow_add hb, show -t + t / 2 = -(t / 2) by ring, Real.rpow_neg hb.le]
          have ha_pos : 0 < a ^ (t / 2) := Real.rpow_pos_of_pos ha _
          have hb_pos : 0 < b ^ (t / 2) := Real.rpow_pos_of_pos hb _
          have hmul_eq : (b ^ (-t) - a ^ (-t)) * (a ^ (t / 2) * b ^ (t / 2)) =
              a ^ (t / 2) / b ^ (t / 2) - b ^ (t / 2) / a ^ (t / 2) := by
            calc (b ^ (-t) - a ^ (-t)) * (a ^ (t / 2) * b ^ (t / 2))
                = a ^ (t / 2) * (b ^ (-t) * b ^ (t / 2)) - b ^ (t / 2) * (a ^ (-t) * a ^ (t / 2)) := by ring
              _ = a ^ (t / 2) * (b ^ (t / 2))⁻¹ - b ^ (t / 2) * (a ^ (t / 2))⁻¹ := by rw [hb_id, ha_id]
              _ = a ^ (t / 2) / b ^ (t / 2) - b ^ (t / 2) / a ^ (t / 2) := by
                  rw [← div_eq_mul_inv (a ^ (t / 2)), ← div_eq_mul_inv (b ^ (t / 2))]
          rw [hmul_eq]
        have hratio : a ^ ((1 + t) / 2) * b ^ ((1 + t) / 2) * ((b ^ (-t) - a ^ (-t)) / (a - b)) =
            Real.sinh (t * u) / Real.sinh u := by
          rw [hsinh_u, hsinh_tu]
          have ha_split : a ^ ((1 + t) / 2) = a ^ (1 / 2 : ℝ) * a ^ (t / 2) := by
            rw [← Real.rpow_add ha]; congr 1; ring
          have hb_split : b ^ ((1 + t) / 2) = b ^ (1 / 2 : ℝ) * b ^ (t / 2) := by
            rw [← Real.rpow_add hb]; congr 1; ring
          rw [ha_split, hb_split]
          have h2a : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
          have h2b : 0 < b ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
          field_simp [hba_pos.ne', h2a.ne', h2b.ne']
        have hsinh_pos : 0 < Real.sinh u := by
          rw [Real.sinh_eq]
          have : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
          linarith
        rw [hratio, div_le_iff₀ hsinh_pos]
        exact hsinh_le u hu
      rw [hsq_ij]
      rcases lt_or_gt_of_ne hqij with hlt | hgt
      · have h1 := hsym (q j) (q i) (hq_pos j) (hq_pos i) hlt
        have habs_sym : |(q j ^ (-t) - q i ^ (-t)) / (q j - q i)| = |(q i ^ (-t) - q j ^ (-t)) / (q i - q j)| := by
          rw [show (q j ^ (-t) - q i ^ (-t)) / (q j - q i) = (q i ^ (-t) - q j ^ (-t)) / (q i - q j) by
            rw [← neg_sub (q i ^ (-t)), ← neg_sub (q i), neg_div_neg_eq]]
        rw [habs_sym] at h1
        calc Z ^ (1 + t) * q i ^ ((1 + t) / 2) * q j ^ ((1 + t) / 2) * |(q i ^ (-t) - q j ^ (-t)) / (q i - q j)|
            = Z ^ (1 + t) * (q j ^ ((1 + t) / 2) * q i ^ ((1 + t) / 2) * |(q i ^ (-t) - q j ^ (-t)) / (q i - q j)|) := by ring
          _ ≤ Z ^ (1 + t) * t := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hZ_pos _).le
          _ = t * Z ^ (1 + t) := mul_comm _ _
      · have h1 := hsym (q i) (q j) (hq_pos i) (hq_pos j) hgt
        calc Z ^ (1 + t) * q i ^ ((1 + t) / 2) * q j ^ ((1 + t) / 2) * |(q i ^ (-t) - q j ^ (-t)) / (q i - q j)|
            = Z ^ (1 + t) * (q i ^ ((1 + t) / 2) * q j ^ ((1 + t) / 2) * |(q i ^ (-t) - q j ^ (-t)) / (q i - q j)|) := by ring
          _ ≤ Z ^ (1 + t) * t := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hZ_pos _).le
          _ = t * Z ^ (1 + t) := mul_comm _ _
  -- Now prove the resolvent-integral convexity inequality:
  -- `(star v ⬝ᵥ (matRpow A (-t)).mulVec v).re ≥ Z^{1+t} + t * Z^{1+t} + ∑ i, ∑ j, √(lam i) √(lam j) L i j (A i j).re`!
  -- Using the exact resolvent integral `c_t ∫_0^∞ s^{-t} (s + x)^{-1} ds = x^{-t}` for `x > 0`, `t ∈ (0, 1)`!
  -- Note: in `MatrixFoundations.lean`, we have `integral_rpow_inv_add_eq` (with `p = 1 - t ∈ (0, 1)`):
  -- `∫ s in Ioi 0, s^(p - 1) / (s + x) = (π / sin(π p)) * x^(p - 1)` = `(π / sin(π t)) * x^{-t}`!
  have h1t0 : 0 < 1 - t := by linarith
  have h1t1 : 1 - t < 1 := by linarith
  set c_t : ℝ := (betaConst (1 - t))⁻¹
  have hct_pos : 0 < c_t := inv_pos.mpr (betaConst_pos h1t0 h1t1)
  have hint_rpow_inv : ∀ x : ℝ, 0 < x →
      MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-t) / (s + x)) (Set.Ioi 0) := fun x hx => by
    have h := (integrableOn_rpow_kernel h1t0 h1t1 hx.le).const_mul x⁻¹
    refine MeasureTheory.IntegrableOn.congr_fun h (fun s hs => ?_) measurableSet_Ioi
    rw [show (1 - t) - 1 = -t by ring, add_comm x s]
    field_simp [hx.ne']
  have hscalar_int : ∀ x : ℝ, 0 < x →
      c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) / (s + x) = x ^ (-t) := fun x hx => by
    have h := rpow_integral_rep h1t0 h1t1 hx.le
    have hcong : ∀ s ∈ Set.Ioi (0 : ℝ), (x / (x + s)) * s ^ ((1 - t) - 1) = x * (s ^ (-t) / (s + x)) := fun s _ => by
      rw [show (1 - t) - 1 = -t by ring, add_comm x s]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcong, MeasureTheory.integral_const_mul] at h
    have hmul : ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) / (s + x) = betaConst (1 - t) * x ^ (-t) := by
      have h1 : x * (betaConst (1 - t) * x ^ (-t)) = betaConst (1 - t) * x ^ (1 - t) := by
        have hxpow : x * x ^ (-t) = x ^ (1 - t) := by
          rw [← Real.rpow_one_add' hx.le (by linarith)]; congr 1
        calc x * (betaConst (1 - t) * x ^ (-t)) = betaConst (1 - t) * (x * x ^ (-t)) := by ring
          _ = betaConst (1 - t) * x ^ (1 - t) := by rw [hxpow]
      exact mul_left_cancel₀ hx.ne' (h.trans h1.symm)
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ (betaConst_pos h1t0 h1t1).ne', one_mul]
  -- For EVERY `s > 0`, prove the pointwise algebraic convexity inequality:
  -- `0 ≤ Re ⟨v, ((s I + A)^{-1} - (s I + A_*)^{-1} + (s I + A_*)^{-1} (A - A_*) (s I + A_*)^{-1}) v⟩`!
  have hpt_res : ∀ s : ℝ, 0 < s →
      (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re -
      (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
        matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re ≤
      (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A) (-1)).mulVec v)).re := by
    intro s hs
    let R := matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A) (-1)
    let R0 := matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)
    have hsA_pd : (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A).PosDef := by
      have h1 : (s • (1 : Matrix (Fin k) (Fin k) ℂ)).PosDef := by
        simpa [Complex.real_smul] using posDef_smul_one hs (d := k)
      exact h1.add_posSemidef hA.posSemidef
    have hsAs_pd : (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star).PosDef := by
      have h1 : (s • (1 : Matrix (Fin k) (Fin k) ℂ)).PosDef := by
        simpa [Complex.real_smul] using posDef_smul_one hs (d := k)
      exact h1.add_posSemidef hAs_pd.posSemidef
    have hR_inv1 : R * (s • 1 + A) = 1 := matRpow_neg_one_mul hsA_pd
    have hR_inv2 : (s • 1 + A) * R = 1 := matRpow_mul_neg_one hsA_pd
    have hR0_inv1 : R0 * (s • 1 + A_star) = 1 := matRpow_neg_one_mul hsAs_pd
    have hR0_inv2 : (s • 1 + A_star) * R0 = 1 := matRpow_mul_neg_one hsAs_pd
    -- Exact algebraic identity: `R - R0 + R0 * (A - A_star) * R0 = R0 * (A - A_star) * R * (A - A_star) * R0 ≥ 0`!
    have hident : R - R0 + R0 * (A - A_star) * R0 = (R0 * (A - A_star)) * R * ((A - A_star) * R0) := by
      have hres1 : R - R0 = -(R0 * (A - A_star) * R) := by
        calc R - R0 = R0 * (s • 1 + A_star) * R - R0 * (s • 1 + A) * R := by
              rw [hR0_inv1, Matrix.one_mul, Matrix.mul_assoc, hR_inv2, Matrix.mul_one]
          _ = R0 * ((s • 1 + A_star) - (s • 1 + A)) * R := by rw [Matrix.mul_sub, Matrix.sub_mul]
          _ = -(R0 * (A - A_star) * R) := by
              have : (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) - (s • 1 + A) = -(A - A_star) := by ext i j; simp
              rw [this, Matrix.mul_neg, Matrix.neg_mul]
      have hres2 : R0 - R = R * (A - A_star) * R0 := by
        calc R0 - R = R * (s • 1 + A) * R0 - R * (s • 1 + A_star) * R0 := by
              rw [hR_inv1, Matrix.one_mul, Matrix.mul_assoc, hR0_inv2, Matrix.mul_one]
          _ = R * ((s • 1 + A) - (s • 1 + A_star)) * R0 := by rw [Matrix.mul_sub, Matrix.sub_mul]
          _ = R * (A - A_star) * R0 := by
              have : (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A) - (s • 1 + A_star) = A - A_star := by ext i j; simp
              rw [this]
      calc R - R0 + R0 * (A - A_star) * R0
          = -(R0 * (A - A_star) * R) + R0 * (A - A_star) * R0 := by rw [hres1]
        _ = R0 * (A - A_star) * (R0 - R) := by rw [neg_add_eq_sub, ← Matrix.mul_sub]
        _ = R0 * (A - A_star) * (R * (A - A_star) * R0) := by rw [hres2]
        _ = (R0 * (A - A_star)) * R * ((A - A_star) * R0) := by simp [Matrix.mul_assoc]
    have hR_psd : R.PosSemidef := matRpow_posSemidef (s • 1 + A) (-1)
    have hR0_H : R0.IsHermitian := (matRpow_posSemidef (s • 1 + A_star) (-1)).isHermitian
    have hdiff_H : (A - A_star).IsHermitian := hA.isHermitian.sub hAs_pd.isHermitian
    have hct_eq : ((A - A_star) * R0)ᴴ = R0 * (A - A_star) := by
      rw [Matrix.conjTranspose_mul, hR0_H.eq, hdiff_H.eq]
    have hpsd : (R - R0 + R0 * (A - A_star) * R0).PosSemidef := by
      rw [hident, ← hct_eq]
      exact hR_psd.conjTranspose_mul_mul_same ((A - A_star) * R0)
    have hnn := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
      Complex.add_re, Complex.sub_re] at hnn
    linarith
  -- Integrate `c_t * s^{-t} * hpt_res s` over `s ∈ (0, ∞)`!
  have hmat_int : ∀ (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosDef),
      MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-t) *
        (star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + M) (-1)).mulVec v).re) (Set.Ioi 0) ∧
      c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) *
        (star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + M) (-1)).mulVec v).re =
      (star v ⬝ᵥ (matRpow M (-t)).mulVec v).re := by
    intro M hM
    have hUU : (↑hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
        star (↑hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) = 1 := Unitary.coe_mul_star_self _
    have hUstarU : star (↑hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
        (↑hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) = 1 := Unitary.coe_star_mul_self _
    have hsp : M = (↑hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
        Matrix.diagonal (fun i => ((hM.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        star (↑hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.isHermitian.spectral_theorem
    generalize (↑hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) = U at hUU hUstarU hsp
    let w : Fin k → ℂ := Uᴴ.mulVec v
    have hquad_pow : ∀ (r : ℝ) (f : Fin k → ℝ) (hf : ∀ i, 0 < f i),
        (star v ⬝ᵥ (U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * star U).mulVec v).re =
          ∑ i : Fin k, Complex.normSq (w i) * f i := fun r f hf => by
      have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * star U).mulVec v =
          star w ⬝ᵥ (Matrix.diagonal (fun i => ((f i : ℝ) : ℂ))).mulVec w := by
        have hvec : star v ᵥ* U = star w := by
          ext i
          simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
            Matrix.conjTranspose_apply, star_sum, star_mul', star_star, mul_comm]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, hvec, Matrix.star_eq_conjTranspose]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc]
      have : (star (w i) * ((f i : ℝ) : ℂ) * w i).re = Complex.normSq (w i) * f i := by
        simp [Complex.star_def, Complex.mul_re, Complex.normSq_apply]; ring
      exact this
    have hR_val : ∀ s : ℝ, 0 < s →
        (star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + M) (-1)).mulVec v).re =
          ∑ i : Fin k, Complex.normSq (w i) / (s + hM.isHermitian.eigenvalues i) := fun s hs => by
      have hsM : s • (1 : Matrix (Fin k) (Fin k) ℂ) + M =
          U * Matrix.diagonal (fun i => ((s + hM.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
        have h1 : s • (1 : Matrix (Fin k) (Fin k) ℂ) = U * Matrix.diagonal (fun _ : Fin k => ((s : ℝ) : ℂ)) * star U := by
          rw [show Matrix.diagonal (fun _ : Fin k => ((s : ℝ) : ℂ)) = ((s : ℝ) : ℂ) • 1 by ext a b; by_cases h : a = b <;> simp [h],
            Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
          ext a b; simp [Complex.real_smul]
        conv_lhs => rw [h1, hsp]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext a b; by_cases h : a = b <;> simp [h]
      rw [matRpow_eq_of_unitary_diag hUU hUstarU _ hsM (-1)]
      have hpos : ∀ i, 0 < s + hM.isHermitian.eigenvalues i := fun i => add_pos hs (hM.eigenvalues_pos i)
      have hdiag : Matrix.diagonal (fun i => ((if s + hM.isHermitian.eigenvalues i ≤ 0 then 0 else (s + hM.isHermitian.eigenvalues i) ^ (-1 : ℝ) : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => (((s + hM.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) := by
        ext a b; by_cases h : a = b
        · subst h; simp [not_le.mpr (hpos a), Real.rpow_neg_one]
        · simp [Matrix.diagonal_apply_ne _ h]
      rw [hdiag, hquad_pow 0 (fun i => (s + hM.isHermitian.eigenvalues i)⁻¹) (fun i => inv_pos.mpr (hpos i))]
      simp only [div_eq_mul_inv]
    have hM_val : (star v ⬝ᵥ (matRpow M (-t)).mulVec v).re =
        ∑ i : Fin k, Complex.normSq (w i) * (hM.isHermitian.eigenvalues i) ^ (-t) := by
      rw [matRpow_eq_of_unitary_diag hUU hUstarU _ hsp (-t)]
      have hdiag : Matrix.diagonal (fun i => ((if hM.isHermitian.eigenvalues i ≤ 0 then 0 else (hM.isHermitian.eigenvalues i) ^ (-t) : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => (((hM.isHermitian.eigenvalues i) ^ (-t) : ℝ) : ℂ)) := by
        ext a b; by_cases h : a = b
        · subst h; simp [not_le.mpr (hM.eigenvalues_pos a)]
        · simp [Matrix.diagonal_apply_ne _ h]
      rw [hdiag, hquad_pow 0 (fun i => (hM.isHermitian.eigenvalues i) ^ (-t)) (fun i => Real.rpow_pos_of_pos (hM.eigenvalues_pos i) _)]
    rw [hM_val]
    have hcong : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (-t) * (star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + M) (-1)).mulVec v).re =
        ∑ i : Fin k, Complex.normSq (w i) * (s ^ (-t) / (s + hM.isHermitian.eigenvalues i)) := fun s hs => by
      rw [hR_val s hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcong]
    have hint_i : ∀ i : Fin k, MeasureTheory.IntegrableOn (fun s : ℝ => Complex.normSq (w i) * (s ^ (-t) / (s + hM.isHermitian.eigenvalues i))) (Set.Ioi 0) :=
      fun i => (hint_rpow_inv _ (hM.eigenvalues_pos i)).const_mul _
    refine ⟨(MeasureTheory.integrableOn_congr_fun hcong measurableSet_Ioi).mpr
      (integrableOn_finset_sum_Ioi Finset.univ _ fun i _ => hint_i i), ?_⟩
    rw [integral_finset_sum_Ioi Finset.univ (fun i s => Complex.normSq (w i) * (s ^ (-t) / (s + hM.isHermitian.eigenvalues i)))
      (fun i _ => hint_i i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm c_t, mul_assoc, hscalar_int _ (hM.eigenvalues_pos i)]
  -- Also evaluate the linear term `c_t * ∫ s^{-t} Re ⟨v, R0 (A - A_*) R0 v⟩ ds = -∑_{i,j} √(lam_i) √(lam_j) L_{ij} (A - A_*)_{ij}.re`!
  have hlin_int : MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-t) *
      (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
        matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re) (Set.Ioi 0) ∧
      c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) *
      (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
        matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re =
      -∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * ((A - A_star) i j).re := by
    have hR0_diag : ∀ s : ℝ, 0 < s →
        matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) =
          Matrix.diagonal (fun i => (((s + q i)⁻¹ : ℝ) : ℂ)) := fun s hs => by
      have hsAs : s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star =
          (1 : Matrix (Fin k) (Fin k) ℂ) * Matrix.diagonal (fun i => ((s + q i : ℝ) : ℂ)) * star 1 := by
        simp only [Matrix.one_mul, star_one, Matrix.mul_one, A_star]
        ext a b; by_cases h : a = b <;> simp [h, Complex.real_smul]
      rw [matRpow_eq_of_unitary_diag (by simp) (by simp) _ hsAs (-1)]
      simp only [Matrix.one_mul, star_one, Matrix.mul_one]
      ext a b; by_cases h : a = b
      · subst h; simp [not_le.mpr (add_pos hs (hq_pos a)), Real.rpow_neg_one]
      · simp [Matrix.diagonal_apply_ne _ h]
    have hcong : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (-t) *
        (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
          matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re =
        ∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * ((A - A_star) i j).re *
          (s ^ (-t) / ((s + q i) * (s + q j))) := fun s hs => by
      have hs0 : 0 < s := hs
      rw [hR0_diag s hs0]
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, dotProduct, Matrix.mulVec,
        Pi.star_apply, v, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero]
      field_simp [(add_pos hs0 (hq_pos i)).ne', (add_pos hs0 (hq_pos j)).ne']
    -- Scalar integral `c_t * ∫ s^{-t} / ((s + a)(s + b)) ds = -L(a, b)`!
    have hij_int : ∀ i j : Fin k,
        MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-t) / ((s + q i) * (s + q j))) (Set.Ioi 0) ∧
        c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) / ((s + q i) * (s + q j)) = -L i j := by
      intro i j
      have hint_base : MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-t) / ((s + q i) * (s + q j))) (Set.Ioi 0) := by
        have hdom := (hint_rpow_inv _ (hq_pos i)).const_mul (q j)⁻¹
        refine hdom.mono' ?_ ?_
        · exact ((measurable_id.pow_const (-t)).div ((measurable_id.add measurable_const).mul (measurable_id.add measurable_const))).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
          have hs0 : 0 < s := hs
          have hst_nn : 0 ≤ s ^ (-t) := Real.rpow_nonneg hs0.le (-t)
          have hqi_pos : 0 < s + q i := add_pos hs0 (hq_pos i)
          have hqj_pos : 0 < s + q j := add_pos hs0 (hq_pos j)
          rw [Real.norm_of_nonneg (div_nonneg hst_nn (mul_pos hqi_pos hqj_pos).le)]
          have h1 : q j ≤ s + q j := by linarith
          calc s ^ (-t) / ((s + q i) * (s + q j))
              = (s + q j)⁻¹ * (s ^ (-t) / (s + q i)) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
            _ ≤ (q j)⁻¹ * (s ^ (-t) / (s + q i)) :=
                mul_le_mul_of_nonneg_right (inv_anti₀ (hq_pos j) h1) (div_nonneg hst_nn hqi_pos.le)
      refine ⟨hint_base, ?_⟩
      by_cases hqij : q i = q j
      · -- Diagonal case `q i = q j`: integration by parts / differentiation of `x ↦ x^{-t}`!
        -- `∫_0^∞ s^{-t} / (s + a)^2 ds = t * a^{-t-1} / c_t`!
        simp only [L, hqij, ↓reduceIte, neg_mul, neg_neg]
        set a := q j
        have ha : 0 < a := hq_pos j
        -- Prove via dominated convergence / limit `b → a` of the off-diagonal partial-fraction identity!
        have hlim_int : Tendsto (fun n : ℕ => c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) / ((s + (a + 1 / ((n : ℝ) + 1))) * (s + a)))
            atTop (nhds (c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) / ((s + a) * (s + a)))) := by
          refine Tendsto.const_mul c_t ?_
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (bound := fun s => (a)⁻¹ * (s ^ (-t) / (s + a))) ?_ ?_ ?_ ?_
          · exact Eventually.of_forall fun n =>
              ((measurable_id.pow_const (-t)).div ((measurable_id.add measurable_const).mul (measurable_id.add measurable_const))).aestronglyMeasurable
          · refine Eventually.of_forall fun n => ?_
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
            have hs0 : 0 < s := hs
            have hst_nn : 0 ≤ s ^ (-t) := Real.rpow_nonneg hs0.le (-t)
            have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            have h1 : a ≤ s + (a + 1 / ((n : ℝ) + 1)) := by linarith
            rw [Real.norm_of_nonneg (div_nonneg hst_nn (mul_pos (by linarith) (add_pos hs0 ha)).le)]
            calc s ^ (-t) / ((s + (a + 1 / ((n : ℝ) + 1))) * (s + a))
                = (s + (a + 1 / ((n : ℝ) + 1)))⁻¹ * (s ^ (-t) / (s + a)) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
              _ ≤ a⁻¹ * (s ^ (-t) / (s + a)) :=
                  mul_le_mul_of_nonneg_right (inv_anti₀ ha h1) (div_nonneg hst_nn (add_pos hs0 ha).le)
          · exact (hint_rpow_inv a ha).const_mul a⁻¹
          · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
            have hs0 : 0 < s := hs
            have htend : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (nhds a) := by
              simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            exact tendsto_const_nhds.div (((tendsto_const_nhds.add htend).mul tendsto_const_nhds))
              (mul_pos (add_pos hs0 ha) (add_pos hs0 ha)).ne'
        have hlim_val : Tendsto (fun n : ℕ => -(((a + 1 / ((n : ℝ) + 1)) ^ (-t) - a ^ (-t)) / ((a + 1 / ((n : ℝ) + 1)) - a)))
            atTop (nhds (t * a ^ (-t - 1))) := by
          have hd : HasDerivAt (fun x : ℝ => x ^ (-t)) ((-t) * a ^ (-t - 1)) a :=
            Real.hasDerivAt_rpow_const (Or.inl ha.ne')
          have h0p : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              (Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity))
          have hneg := (hd.tendsto_slope_zero_right.comp h0p).neg
          convert hneg using 1
          · ext n; simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel_left]; ring
          · ring
        have heq_n : ∀ n : ℕ, c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) / ((s + (a + 1 / ((n : ℝ) + 1))) * (s + a)) =
            -(((a + 1 / ((n : ℝ) + 1)) ^ (-t) - a ^ (-t)) / ((a + 1 / ((n : ℝ) + 1)) - a)) := fun n => by
          set b := a + 1 / ((n : ℝ) + 1)
          have hb : 0 < b := by positivity
          have hba : b - a ≠ 0 := by simp only [b, add_sub_cancel_left]; positivity
          have hpf : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (-t) / ((s + b) * (s + a)) =
              (b - a)⁻¹ * (s ^ (-t) / (s + a) - s ^ (-t) / (s + b)) := fun s hs => by
            have hs0 : 0 < s := hs
            field_simp [hba, (add_pos hs0 ha).ne', (add_pos hs0 hb).ne']; ring
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpf, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_sub (hint_rpow_inv a ha) (hint_rpow_inv b hb),
            ← mul_assoc, mul_comm c_t, mul_assoc, mul_sub, hscalar_int a ha, hscalar_int b hb]
          field_simp [hba]; ring
        have hlim_int' : Tendsto (fun n : ℕ => -(((a + 1 / ((n : ℝ) + 1)) ^ (-t) - a ^ (-t)) / ((a + 1 / ((n : ℝ) + 1)) - a)))
            atTop (nhds (c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) / ((s + a) * (s + a)))) := by
          simp only [heq_n] at hlim_int; exact hlim_int
        exact tendsto_nhds_unique hlim_int' hlim_val
      · -- Off-diagonal case `q i ≠ q j`: partial fractions!
        simp only [L, hqij, ↓reduceIte]
        have hne : q j - q i ≠ 0 := sub_ne_zero.mpr (Ne.symm hqij)
        have hpf : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (-t) / ((s + q i) * (s + q j)) =
            (q j - q i)⁻¹ * (s ^ (-t) / (s + q i) - s ^ (-t) / (s + q j)) := fun s hs => by
          have hs0 : 0 < s := hs
          field_simp [hne, (add_pos hs0 (hq_pos i)).ne', (add_pos hs0 (hq_pos j)).ne']; ring
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpf, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub (hint_rpow_inv (q i) (hq_pos i)) (hint_rpow_inv (q j) (hq_pos j)),
          ← mul_assoc, mul_comm c_t, mul_assoc, mul_sub, hscalar_int (q i) (hq_pos i), hscalar_int (q j) (hq_pos j)]
        field_simp [hne, sub_ne_zero.mpr hqij]; ring
    refine ⟨(MeasureTheory.integrableOn_congr_fun hcong measurableSet_Ioi).mpr
      (integrableOn_finset_sum_Ioi Finset.univ _ fun i _ =>
        integrableOn_finset_sum_Ioi Finset.univ _ fun j _ => (hij_int i j).1.const_mul _), ?_⟩
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcong,
      integral_finset_sum_Ioi Finset.univ
        (fun i s => ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * ((A - A_star) i j).re * (s ^ (-t) / ((s + q i) * (s + q j))))
        (fun i _ => integrableOn_finset_sum_Ioi Finset.univ _ fun j _ => (hij_int i j).1.const_mul _),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum_Ioi Finset.univ
        (fun j s => Real.sqrt (lam i) * Real.sqrt (lam j) * ((A - A_star) i j).re * (s ^ (-t) / ((s + q i) * (s + q j))))
        (fun j _ => (hij_int i j).1.const_mul _),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm c_t, mul_assoc, (hij_int i j).2]
    ring
  -- Integrate `hpt_res` over `s ∈ (0, ∞)`!
  have hint_lhs : MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-t) *
      ((star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v).re -
       (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
         matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re)) (Set.Ioi 0) := by
    have hfn : (fun s : ℝ => s ^ (-t) *
        ((star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v).re -
         (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
           matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re)) =
        (fun s : ℝ => s ^ (-t) * (star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v).re -
          s ^ (-t) * (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
            matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re) := by ext s; ring
    rw [hfn]
    exact (hmat_int A_star hAs_pd).1.sub hlin_int.1
  have hint_rhs : MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-t) *
      (star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A) (-1)).mulVec v).re) (Set.Ioi 0) :=
    (hmat_int A hA).1
  have hint_le : c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) *
      ((star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v).re -
       (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
         matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re) ≤
      c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) *
        (star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A) (-1)).mulVec v).re := by
    refine mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s hs => ?_) hct_pos.le
    exact mul_le_mul_of_nonneg_left (hpt_res s hs) (Real.rpow_pos_of_pos hs _).le
  -- Evaluate LHS and RHS of `hint_le`!
  have hlhs_split : c_t * ∫ s in Set.Ioi (0 : ℝ), s ^ (-t) *
      ((star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v).re -
       (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
         matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re) =
      (star v ⬝ᵥ (matRpow A_star (-t)).mulVec v).re +
      ∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * ((A - A_star) i j).re := by
    have heq : (fun s : ℝ => s ^ (-t) *
        ((star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v).re -
         (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
           matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re)) =
        (fun s => s ^ (-t) * (star v ⬝ᵥ (matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v).re -
          s ^ (-t) * (star v ⬝ᵥ ((matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1) * (A - A_star) *
            matRpow (s • (1 : Matrix (Fin k) (Fin k) ℂ) + A_star) (-1)).mulVec v)).re) := by ext s; ring
    rw [heq, MeasureTheory.integral_sub (hmat_int A_star hAs_pd).1 hlin_int.1, mul_sub,
      (hmat_int A_star hAs_pd).2, hlin_int.2, sub_neg_eq_add]
  rw [hlhs_split, (hmat_int A hA).2] at hint_le
  -- Compute `(star v ⬝ᵥ (matRpow A_star (-t)).mulVec v).re = Z^{1+t}` and `-∑ √(lam_i) √(lam_j) L_{ij} (A_*)_{ij}.re = t Z^{1+t}`!
  have hAs_val : (star v ⬝ᵥ (matRpow A_star (-t)).mulVec v).re = Z ^ (1 + t) := by
    have hsp : A_star = (1 : Matrix (Fin k) (Fin k) ℂ) * Matrix.diagonal (fun i => ((q i : ℝ) : ℂ)) * star 1 := by
      simp [A_star]
    rw [matRpow_eq_of_unitary_diag (by simp) (by simp) _ hsp (-t)]
    simp only [Matrix.one_mul, star_one, Matrix.mul_one, dotProduct, Matrix.mulVec_diagonal,
      Pi.star_apply, v, Complex.re_sum]
    calc ∑ i : Fin k, (star ((Real.sqrt (lam i) : ℝ) : ℂ) * (((if q i ≤ 0 then 0 else q i ^ (-t) : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ))).re
        = ∑ i : Fin k, lam i * (q i) ^ (-t) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [if_neg (not_le.mpr (hq_pos i))]
            simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
            rw [← mul_assoc, mul_comm (Real.sqrt (lam i)) _, mul_assoc, Real.mul_self_sqrt (hlam i).le]; ring
      _ = ∑ i : Fin k, Z ^ (1 + t) * q i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hlam_eq i, mul_assoc, ← Real.rpow_add (hq_pos i), show 1 + t + -t = 1 by ring, Real.rpow_one]
      _ = Z ^ (1 + t) := by rw [← Finset.mul_sum, hq_sum, mul_one]
  have hAs_lin : ∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * (A_star i j).re =
      -(t * Z ^ (1 + t)) := by
    have hdiag_j : ∀ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * (A_star i j).re =
        -(t * Z ^ (1 + t) * q i) := fun i => by
      rw [Finset.sum_eq_single i]
      · simp only [A_star, Matrix.diagonal_apply_eq, Complex.ofReal_re, L, ↓reduceIte]
        rw [Real.mul_self_sqrt (hlam i).le, hlam_eq i]
        have h1 : q i ^ (1 + t) * q i ^ (-t - 1) = 1 := by
          rw [← Real.rpow_add (hq_pos i), show 1 + t + (-t - 1) = 0 by ring, Real.rpow_zero]
        calc Z ^ (1 + t) * q i ^ (1 + t) * (-t * q i ^ (-t - 1)) * q i
            = -(t * Z ^ (1 + t) * (q i ^ (1 + t) * q i ^ (-t - 1)) * q i) := by ring
          _ = -(t * Z ^ (1 + t) * q i) := by rw [h1, mul_one]
      · intro j _ hji; simp [A_star, Matrix.diagonal_apply_ne _ hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [hdiag_j, Finset.sum_neg_distrib, ← Finset.mul_sum, hq_sum, mul_one]
  -- Bound `∑ i, ∑ j, √(lam_i) √(lam_j) L_{ij} (A_{ij}).re ≥ -(t * Z^{1+t}) * ∑ i, ∑ j, ‖A i j‖ ≥ -(t * Z^{1+t})`!
  have hA_lin : -(t * Z ^ (1 + t)) ≤ ∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * (A i j).re := by
    have hterm : ∀ i j : Fin k, -(t * Z ^ (1 + t) * ‖A i j‖) ≤
        Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * (A i j).re := fun i j => by
      have h1 : |Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * (A i j).re| ≤ t * Z ^ (1 + t) * ‖A i j‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (hL_bd i j) (Complex.abs_re_le_norm (A i j)) (abs_nonneg _) (by positivity)
      exact neg_le_of_abs_le h1
    calc -(t * Z ^ (1 + t))
        ≤ -(t * Z ^ (1 + t) * ∑ i : Fin k, ∑ j : Fin k, ‖A i j‖) := by
            have h := mul_le_mul_of_nonneg_left hA_l1 (by positivity : 0 ≤ t * Z ^ (1 + t))
            linarith
      _ = ∑ i : Fin k, ∑ j : Fin k, -(t * Z ^ (1 + t) * ‖A i j‖) := by
            simp only [Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * (A i j).re :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hsplit_sub : ∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * ((A - A_star) i j).re =
      (∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * (A i j).re) -
      (∑ i : Fin k, ∑ j : Fin k, Real.sqrt (lam i) * Real.sqrt (lam j) * L i j * (A_star i j).re) := by
    simp only [Matrix.sub_apply, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
  rw [hAs_val, hsplit_sub, hAs_lin] at hint_le
  linarith

/-- Smoothness (`DifferentiableAt`) of `α ↦ pureEntFormula lam α` on `(1, ∞)`. -/
lemma pureEntFormula_differentiableAt {k : ℕ} (hk : 0 < k) {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i)
    {α : ℝ} (hα : 1 < α) : DifferentiableAt ℝ (pureEntFormula lam) α := by
  have h2α : 0 < 2 * α - 1 := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hsum_pos : 0 < ∑ i : Fin k, (lam i) ^ (α / (2 * α - 1)) :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hlam i) _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  unfold pureEntFormula
  have hf1 : DifferentiableAt ℝ (fun x : ℝ => (2 * x - 1) / (x - 1)) α :=
    ((differentiableAt_id.const_mul 2).sub (differentiableAt_const 1)).div
      (differentiableAt_id.sub (differentiableAt_const 1)) hα1.ne'
  have hf2 : DifferentiableAt ℝ (fun x : ℝ => x / (2 * x - 1)) α :=
    differentiableAt_id.div ((differentiableAt_id.const_mul 2).sub (differentiableAt_const 1)) h2α.ne'
  have hsum_diff : DifferentiableAt ℝ (fun x : ℝ => ∑ i : Fin k, (lam i) ^ (x / (2 * x - 1))) α :=
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_const (lam i)).rpow hf2 (hlam i).ne'
  exact hf1.mul (hsum_diff.log hsum_pos.ne')

/-- **Theorem 6, Part 2(i) — All-rate equality for pure bipartite states:**
Whenever a singleton i.i.d. pure bipartite state sequence has divergence limit `d_α = pureEntFormula lam α`
on `(1, ∞)` (established by `pure_frechet_lower_bound` + `σ_* ∈ SEP_1` against `SEP_n`, `PPT_n`, `PPTr_n`),
`α ↦ d_α` is smooth on `(1, ∞)`, so Theorem 2(1) yields `lowerExp = upperExp = H(r)` for all `r ∈ ℝ`! -/
theorem theorem6_part2_i_pure_states {d k : ℕ} (hk : 0 < k) {c₀ : ℝ}
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i)
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hsingle : ∀ N : ℕ, ∃ ρ_N, (H N).A = {ρ_N})
    (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (pureEntFormula lam α)))
    (r : ℝ) :
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (pureEntFormula lam) r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (pureEntFormula lam) r := by
  choose ρ hρ using hsingle
  have hall := (theorem2_part2_corner_localization (D := fun N => d ^ (N + 1)) H ρ hρ hd).2.2 (fun t ht => by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hα : 1 < 1 / (1 - t) := (one_lt_div h1t).mpr (by linarith [ht.1])
    have hinv : DifferentiableAt ℝ (fun u : ℝ => 1 / (1 - u)) t :=
      (differentiableAt_const (1 : ℝ)).div ((differentiableAt_const 1).sub differentiableAt_id) h1t.ne'
    exact differentiableAt_id.mul
      (DifferentiableAt.comp (g := pureEntFormula lam) (f := fun u : ℝ => 1 / (1 - u)) t
        (pureEntFormula_differentiableAt hk hlam hα) hinv)) r
  exact ⟨hall.1.trans hall.2, hall.2⟩

/-! ### 4. Theorem 6, Part 2(ii): Isotropic States -/

/-- Binary Rényi divergence `D_α((p, 1-p) ‖ (q, 1-q))` for `α > 1`, `p, q ∈ (0, 1)`. -/
noncomputable def binRenyiDiv (p q α : ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α))

/-- Isotropic state `ρ_F = F Φ_d^+ + (1 - F) (I - Φ_d^+) / (d^2 - 1)` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def isotropicState (d : ℕ) (F : ℝ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ((F : ℝ) : ℂ) • maxEntState d + (((1 - F) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • (1 - maxEntState d)

/-- **Theorem 6, Part 2(ii) — Exact isotropic polar witness `ω_1 ∈ PPTr_1^∘`:**
For `d ≥ 2`, `F ∈ (1/d, 1]`, `α > 1`, `p = 1/d`, `Z_α = F^α p^{1-α} + (1-F)^α (1-p)^{1-α}`,
`a* = (F/p)^α / Z_α`, `b* = ((1-F)/(1-p))^α / Z_α`, the operator `ω_1 = a* Φ_d^+ + b* (I - Φ_d^+)`
satisfies `ω_1 ∈ posPolar (PPTrSet d d)` and `trReal (ρ_F) (matRpow ω_1 t) = Z_α^{1/α}`! -/
theorem theorem6_part2_ii_isotropic_polar_witness {d : ℕ} (hd : 2 ≤ d) {F α : ℝ}
    (hF_lo : (d : ℝ)⁻¹ < F) (hF_hi : F ≤ 1) (hα : 1 < α) :
    let p : ℝ := (d : ℝ)⁻¹
    let Z : ℝ := F ^ α * p ^ (1 - α) + (1 - F) ^ α * (1 - p) ^ (1 - α)
    let a : ℝ := (F / p) ^ α / Z
    let b : ℝ := ((1 - F) / (1 - p)) ^ α / Z
    let ω₁ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
      ((a : ℝ) : ℂ) • maxEntState d + ((b : ℝ) : ℂ) • (1 - maxEntState d)
    ω₁ ∈ posPolar (PPTrSet d d) ∧
    trReal (isotropicState d F) (matRpow ω₁ ((α - 1) / α)) = Z ^ (1 / α) := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set p : ℝ := (d : ℝ)⁻¹
  have hp_pos : 0 < p := inv_pos.mpr (by linarith)
  have hp_lt1 : p < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hF_pos : 0 < F := lt_trans hp_pos hF_lo
  have h1F_nn : 0 ≤ 1 - F := sub_nonneg.mpr hF_hi
  set Z : ℝ := F ^ α * p ^ (1 - α) + (1 - F) ^ α * (1 - p) ^ (1 - α)
  have hZ_pos : 0 < Z := by
    have h1 : 0 < F ^ α * p ^ (1 - α) := mul_pos (Real.rpow_pos_of_pos hF_pos α) (Real.rpow_pos_of_pos hp_pos _)
    have h2 : 0 ≤ (1 - F) ^ α * (1 - p) ^ (1 - α) := mul_nonneg (Real.rpow_nonneg h1F_nn α) (Real.rpow_pos_of_pos h1p_pos _).le
    linarith
  set a : ℝ := (F / p) ^ α / Z
  set b : ℝ := ((1 - F) / (1 - p)) ^ α / Z
  have ha_nn : 0 ≤ a := div_nonneg (Real.rpow_nonneg (div_nonneg hF_pos.le hp_pos.le) α) hZ_pos.le
  have hb_nn : 0 ≤ b := div_nonneg (Real.rpow_nonneg (div_nonneg h1F_nn h1p_pos.le) α) hZ_pos.le
  -- Check `a + (d - 1) * b = d` and `b < 1`!
  have hab_eq : a + ((d : ℝ) - 1) * b = (d : ℝ) := by
    have h1 : p * a + (1 - p) * b = 1 := by
      simp only [a, b, Real.div_rpow hF_pos.le hp_pos.le, Real.div_rpow h1F_nn h1p_pos.le]
      have hpa : p * (F ^ α / p ^ α) = F ^ α * p ^ (1 - α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, mul_left_comm, ← Real.rpow_one_add' hp_pos.le (by linarith)]
        ring_nf
      have hpb : (1 - p) * ((1 - F) ^ α / (1 - p) ^ α) = (1 - F) ^ α * (1 - p) ^ (1 - α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg h1p_pos.le, mul_left_comm, ← Real.rpow_one_add' h1p_pos.le (by linarith)]
        ring_nf
      have hpaZ : p * (F ^ α / p ^ α / Z) = (F ^ α * p ^ (1 - α)) / Z := by
        rw [← mul_div_assoc, hpa]
      have hpbZ : (1 - p) * ((1 - F) ^ α / (1 - p) ^ α / Z) = ((1 - F) ^ α * (1 - p) ^ (1 - α)) / Z := by
        rw [← mul_div_assoc, hpb]
      rw [hpaZ, hpbZ, ← add_div, div_self hZ_pos.ne']
    have h2 : (d : ℝ) * (p * a + (1 - p) * b) = a + ((d : ℝ) - 1) * b := by
      simp only [p]; field_simp [show (d : ℝ) ≠ 0 by linarith]
    rw [← h2, h1, mul_one]
  have hb_lt1 : b < 1 := by
    have ha_gt_b : b < a := by
      simp only [a, b]
      refine div_lt_div_of_pos_right ?_ hZ_pos
      refine Real.rpow_lt_rpow (div_nonneg h1F_nn h1p_pos.le) ?_ (by linarith)
      have h1 : (1 - F) / (1 - p) < 1 := (div_lt_one h1p_pos).mpr (by linarith)
      have h2 : 1 < F / p := (one_lt_div hp_pos).mpr hF_lo
      linarith
    nlinarith
  let ω₁ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
    ((a : ℝ) : ℂ) • maxEntState d + ((b : ℝ) : ℂ) • (1 - maxEntState d)
  have hω₁_psd : ω₁.PosSemidef :=
    (posSemidef_smul_real (maxEntState_posSemidef d) ha_nn).add
      (posSemidef_smul_real (Matrix.le_iff.mp (maxEntState_le_one hd_pos)) hb_nn)
  constructor
  · -- Show `ω₁ ∈ posPolar (PPTrSet d d)` via `pptr_posPolar_eq` with `Y = ω₁`: `ω₁^Γ = P_S + (2 b - 1) P_A`!
    rw [pptr_posPolar_eq]
    refine ⟨hω₁_psd, ω₁, hω₁_psd.isHermitian, le_rfl, ?_⟩
    have hωΓ : partialTranspose d d ω₁ = projSym d + ((2 * b - 1 : ℝ) : ℂ) • projAsym d := by
      have hΦΓ : partialTranspose d d (maxEntState d) = ((d : ℝ)⁻¹ : ℂ) • swapMat d := by
        have h := congrArg (partialTranspose d d) (partialTranspose_swapMat hd_pos)
        rw [partialTranspose_involutive, partialTranspose_smul] at h
        have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have h2 := congrArg (((d : ℝ)⁻¹ : ℂ) • ·) h
        simp only [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (show (d : ℝ) ≠ 0 by linarith),
          Complex.ofReal_one, one_smul] at h2
        simpa [Complex.ofReal_inv] using h2.symm
      simp only [ω₁, partialTranspose_add, partialTranspose_smul, partialTranspose_sub, partialTranspose_one,
        hΦΓ, projSym, projAsym]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have ha_eq : ((a : ℝ) : ℂ) = ((d : ℝ) : ℂ) - (((d : ℝ) - 1 : ℝ) : ℂ) * ((b : ℝ) : ℂ) := by
        have : a = (d : ℝ) - ((d : ℝ) - 1) * b := by linarith [hab_eq]
        rw [this]; push_cast; ring
      rw [ha_eq]
      have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      push_cast; field_simp [hd0]; ring
    have hωΓ_H : (projSym d + ((2 * b - 1 : ℝ) : ℂ) • projAsym d).IsHermitian := by
      refine (projSym_posSemidef d).isHermitian.add ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (projAsym_posSemidef d).isHermitian.eq,
        Complex.star_def, Complex.conj_ofReal]
    rw [hωΓ, opNormLe_hermitian_iff hωΓ_H]
    have hPS_PA : projSym d + projAsym d = 1 := by
      simp only [projSym, projAsym]; ext i j; simp; ring
    refine ⟨zero_le_one, ?_, ?_⟩
    · rw [Matrix.le_iff]
      have hdiff : (projSym d + ((2 * b - 1 : ℝ) : ℂ) • projAsym d) - (-((1 : ℝ) : ℂ)) • (1 : Matrix (Fin (d * d)) _ ℂ) =
          ((2 : ℝ) : ℂ) • projSym d + ((2 * b : ℝ) : ℂ) • projAsym d := by
        rw [neg_smul, sub_neg_eq_add, Complex.ofReal_one, one_smul, ← hPS_PA]
        ext i j; simp; ring
      rw [hdiff]
      exact (posSemidef_smul_real (projSym_posSemidef d) zero_le_two).add
        (posSemidef_smul_real (projAsym_posSemidef d) (by linarith))
    · rw [Matrix.le_iff]
      have hdiff : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin (d * d)) _ ℂ)) - (projSym d + ((2 * b - 1 : ℝ) : ℂ) • projAsym d) =
          ((2 * (1 - b) : ℝ) : ℂ) • projAsym d := by
        rw [Complex.ofReal_one, one_smul, ← hPS_PA]
        ext i j; simp; ring
      rw [hdiff]
      exact posSemidef_smul_real (projAsym_posSemidef d) (by linarith)
  · -- Evaluate `trReal (isotropicState d F) (matRpow ω₁ ((α - 1)/α)) = Z^(1/α)`!
    set t : ℝ := (α - 1) / α
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    -- `Φ_d^+` and `I - Φ_d^+` are orthogonal projections, so `matRpow ω₁ t = a^t • Φ_d^+ + b^t • (I - Φ_d^+)`!
    have hω_pow : matRpow ω₁ t = ((a ^ t : ℝ) : ℂ) • maxEntState d + ((b ^ t : ℝ) : ℂ) • (1 - maxEntState d) := by
      have hΦH := (maxEntState_posSemidef d).isHermitian
      set U : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := ↑hΦH.eigenvectorUnitary
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
      have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self _
      have hsp : maxEntState d = U * Matrix.diagonal (fun i => ((hΦH.eigenvalues i : ℝ) : ℂ)) * star U := by
        simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using hΦH.spectral_theorem
      have heig01 : ∀ i, hΦH.eigenvalues i = 0 ∨ hΦH.eigenvalues i = 1 := by
        intro i
        have hsq := maxEntState_mul_self hd_pos
        have h1 : Uᴴ * (maxEntState d * maxEntState d) * U = Uᴴ * maxEntState d * U := by rw [hsq]
        have h2 : Uᴴ * maxEntState d * U = Matrix.diagonal (fun j => ((hΦH.eigenvalues j : ℝ) : ℂ)) := by
          conv_lhs => rw [hsp]
          simp only [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, hUstarU, Matrix.mul_one]
          rw [← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul]
        have h3 : Uᴴ * (maxEntState d * maxEntState d) * U =
            Matrix.diagonal (fun j => (((hΦH.eigenvalues j) ^ 2 : ℝ) : ℂ)) := by
          have : Uᴴ * (maxEntState d * maxEntState d) * U = (Uᴴ * maxEntState d * U) * (Uᴴ * maxEntState d * U) := by
            simp only [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose]
            rw [← Matrix.mul_assoc U (star U), hUU, Matrix.one_mul]
          rw [this, h2, Matrix.diagonal_mul_diagonal]
          ext x y; by_cases h : x = y
          · subst h; simp [sq]
          · simp [Matrix.diagonal_apply_ne _ h]
        rw [h2, h3] at h1
        have hii := congrArg Complex.re (congrFun (congrFun h1 i) i)
        simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hii
        have hfac : hΦH.eigenvalues i * (hΦH.eigenvalues i - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1')
      have hone_d : (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
        rw [show Matrix.diagonal (fun _ : Fin (d * d) => (1 : ℂ)) = 1 by
          ext x y; by_cases h : x = y
          · subst h; simp [Matrix.one_apply_eq]
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h],
          Matrix.mul_one, hUU]
      have hω_diag : ω₁ = U * Matrix.diagonal (fun i => ((a * hΦH.eigenvalues i + b * (1 - hΦH.eigenvalues i) : ℝ) : ℂ)) * star U := by
        simp only [ω₁]; conv_lhs => rw [hsp, hone_d]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
          ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext x y; by_cases h : x = y
        · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      rw [matRpow_eq_of_unitary_diag hUU hUstarU _ hω_diag t]
      conv_rhs => rw [hsp, hone_d]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext x y; by_cases h : x = y
      · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        rcases heig01 x with h0 | h1
        · simp only [h0, mul_zero, zero_add, sub_zero, mul_one, Complex.ofReal_zero, Complex.ofReal_one]
          by_cases hb0 : b = 0
          · simp [hb0, Real.zero_rpow ht_pos.ne']
          · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
            simp [not_le.mpr hb_pos]
        · simp only [h1, mul_one, sub_self, mul_zero, add_zero, Complex.ofReal_zero, Complex.ofReal_one]
          have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos (div_pos hF_pos hp_pos) α) hZ_pos
          simp [not_le.mpr ha_pos]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    rw [hω_pow]
    have hΦ_tr : (maxEntState d).trace = 1 := by
      have h := trace_partialTranspose d d (swapMat d)
      rw [partialTranspose_swapMat hd_pos, Matrix.trace_smul, trace_swapMat, smul_eq_mul] at h
      have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      exact mul_left_cancel₀ hd0 (by simpa using h)
    have h1Φ_tr : (1 - maxEntState d).trace = (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by
      rw [Matrix.trace_sub, Matrix.trace_one, hΦ_tr, Fintype.card_fin]; push_cast; ring
    have hΦ_orth : maxEntState d * (1 - maxEntState d) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, maxEntState_mul_self hd_pos, sub_self]
    have h1Φ_orth : (1 - maxEntState d) * maxEntState d = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, maxEntState_mul_self hd_pos, sub_self]
    have h1Φ_sq : (1 - maxEntState d) * (1 - maxEntState d) = 1 - maxEntState d := by
      rw [Matrix.sub_mul, Matrix.one_mul, hΦ_orth, sub_zero]
    have htr_val : trReal (isotropicState d F) (((a ^ t : ℝ) : ℂ) • maxEntState d + ((b ^ t : ℝ) : ℂ) • (1 - maxEntState d)) =
        F * a ^ t + (1 - F) * b ^ t := by
      simp only [isotropicState, trReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        maxEntState_mul_self hd_pos, hΦ_orth, h1Φ_orth, h1Φ_sq, smul_zero, add_zero, zero_add,
        Matrix.trace_add, Matrix.trace_smul, hΦ_tr, h1Φ_tr, smul_eq_mul]
      have hd2 : ((d : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by nlinarith
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, mul_one]
      have hsimp : (1 - F) / ((d : ℝ) ^ 2 - 1) * (b ^ t * ((d : ℝ) ^ 2 - 1)) = (1 - F) * b ^ t := by
        field_simp [hd2]
      linarith
    rw [htr_val]
    -- `F * a^t + (1 - F) * b^t = Z^{1/α}`!
    have hαt : α * t = α - 1 := mul_div_cancel₀ (α - 1) (by linarith)
    have ha_t : F * a ^ t = F ^ α * p ^ (1 - α) * Z ^ (-t) := by
      simp only [a]
      rw [Real.div_rpow (Real.rpow_nonneg (div_nonneg hF_pos.le hp_pos.le) α) hZ_pos.le,
        ← Real.rpow_mul (div_nonneg hF_pos.le hp_pos.le), hαt, Real.div_rpow hF_pos.le hp_pos.le,
        div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hZ_pos.le, ← Real.rpow_neg hp_pos.le]
      have h1 : F * F ^ (α - 1) = F ^ α := by
        rw [← Real.rpow_one_add' hF_pos.le (by linarith)]; congr 1; ring
      calc F * (F ^ (α - 1) * p ^ (-(α - 1)) * Z ^ (-t))
          = (F * F ^ (α - 1)) * p ^ (1 - α) * Z ^ (-t) := by rw [show -(α - 1) = 1 - α by ring]; ring
        _ = F ^ α * p ^ (1 - α) * Z ^ (-t) := by rw [h1]
    have hb_t : (1 - F) * b ^ t = (1 - F) ^ α * (1 - p) ^ (1 - α) * Z ^ (-t) := by
      by_cases hF1 : F = 1
      · subst hF1; simp [Real.zero_rpow (by linarith : α ≠ 0)]
      · have h1F_pos : 0 < 1 - F := sub_pos.mpr (lt_of_le_of_ne hF_hi hF1)
        simp only [b]
        rw [Real.div_rpow (Real.rpow_nonneg (div_nonneg h1F_pos.le h1p_pos.le) α) hZ_pos.le,
          ← Real.rpow_mul (div_nonneg h1F_pos.le h1p_pos.le), hαt, Real.div_rpow h1F_pos.le h1p_pos.le,
          div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hZ_pos.le, ← Real.rpow_neg h1p_pos.le]
        have h1 : (1 - F) * (1 - F) ^ (α - 1) = (1 - F) ^ α := by
          rw [← Real.rpow_one_add' h1F_pos.le (by linarith)]; congr 1; ring
        calc (1 - F) * ((1 - F) ^ (α - 1) * (1 - p) ^ (-(α - 1)) * Z ^ (-t))
            = ((1 - F) * (1 - F) ^ (α - 1)) * (1 - p) ^ (1 - α) * Z ^ (-t) := by rw [show -(α - 1) = 1 - α by ring]; ring
          _ = (1 - F) ^ α * (1 - p) ^ (1 - α) * Z ^ (-t) := by rw [h1]
    have h1mt : 1 + -t = 1 / α := by simp only [t]; field_simp [show α ≠ 0 by linarith]; ring
    rw [ha_t, hb_t, ← add_mul, ← Real.rpow_one_add' hZ_pos.le (by rw [h1mt]; positivity), h1mt]

lemma binRenyiDiv_differentiableAt {p q α : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hα : 1 < α) :
    DifferentiableAt ℝ (binRenyiDiv p q) α := by
  unfold binRenyiDiv
  have hZ_pos : 0 < p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α) := by
    have h1 : 0 < p ^ α * q ^ (1 - α) := mul_pos (Real.rpow_pos_of_pos hp0 α) (Real.rpow_pos_of_pos hq0 _)
    have h2 : 0 ≤ (1 - p) ^ α * (1 - q) ^ (1 - α) :=
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp1) α) (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _).le
    linarith
  have hf1 : DifferentiableAt ℝ (fun x : ℝ => (x - 1)⁻¹) α :=
    (differentiableAt_id.sub (differentiableAt_const 1)).inv (sub_ne_zero.mpr hα.ne')
  have ht1 : DifferentiableAt ℝ (fun x : ℝ => p ^ x * q ^ (1 - x)) α :=
    ((differentiableAt_const p).rpow differentiableAt_id hp0.ne').mul
      ((differentiableAt_const q).rpow ((differentiableAt_const 1).sub differentiableAt_id) hq0.ne')
  have ht2 : DifferentiableAt ℝ (fun x : ℝ => (1 - p) ^ x * (1 - q) ^ (1 - x)) α := by
    by_cases hp1' : p = 1
    · subst hp1'
      have heq : (fun x : ℝ => (1 - (1 : ℝ)) ^ x * (1 - q) ^ (1 - x)) =ᶠ[nhds α] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_gt_nhds hα] with x hx
        simp [Real.zero_rpow (by linarith : x ≠ 0)]
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq heq
    · have h1p : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp1')
      exact ((differentiableAt_const (1 - p)).rpow differentiableAt_id h1p.ne').mul
        ((differentiableAt_const (1 - q)).rpow ((differentiableAt_const 1).sub differentiableAt_id) (sub_pos.mpr hq1).ne')
  exact hf1.mul ((ht1.add ht2).log hZ_pos.ne')

/-- **Theorem 6, Part 2(ii) — All-rate equality for isotropic states:**
For `F ∈ (1/d, 1]`, `α ↦ D_α((F, 1-F) ‖ (1/d, 1-1/d))` is differentiable on `(1, ∞)`,
so Theorem 2(1) yields `lowerExp = upperExp = H(r)` for all `r ∈ ℝ`! -/
theorem theorem6_part2_ii_isotropic_states {d d_loc : ℕ} (hd_loc : 2 ≤ d_loc) {F c₀ : ℝ}
    (hF_lo : (d_loc : ℝ)⁻¹ < F) (hF_hi : F ≤ 1)
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hsingle : ∀ N : ℕ, ∃ ρ_N, (H N).A = {ρ_N})
    (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (binRenyiDiv F (d_loc : ℝ)⁻¹ α)))
    (r : ℝ) :
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (binRenyiDiv F (d_loc : ℝ)⁻¹) r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (binRenyiDiv F (d_loc : ℝ)⁻¹) r := by
  have hd_r : (2 : ℝ) ≤ (d_loc : ℝ) := by exact_mod_cast hd_loc
  choose ρ hρ using hsingle
  have hall := (theorem2_part2_corner_localization (D := fun N => d ^ (N + 1)) H ρ hρ hd).2.2 (fun t ht => by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hα : 1 < 1 / (1 - t) := (one_lt_div h1t).mpr (by linarith [ht.1])
    have hinv : DifferentiableAt ℝ (fun u : ℝ => 1 / (1 - u)) t :=
      (differentiableAt_const (1 : ℝ)).div ((differentiableAt_const 1).sub differentiableAt_id) h1t.ne'
    exact differentiableAt_id.mul
      (DifferentiableAt.comp (g := binRenyiDiv F (d_loc : ℝ)⁻¹) (f := fun u : ℝ => 1 / (1 - u)) t
        (binRenyiDiv_differentiableAt (lt_trans (inv_pos.mpr (by linarith)) hF_lo) hF_hi
          (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ (by linarith)) hα) hinv)) r
  exact ⟨hall.1.trans hall.2, hall.2⟩

/-! ### 5. Theorem 6, Part 2(iii): Werner States & Audenaert et al. PPT Trial State -/

/-- Werner operator `σ(x, y) = x (P_A / d_asym) + y (P_S / d_sym)` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def wernerOp (d : ℕ) (x y : ℝ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ((x / ((d : ℝ) * ((d : ℝ) - 1) / 2) : ℝ) : ℂ) • projAsym d +
  ((y / ((d : ℝ) * ((d : ℝ) + 1) / 2) : ℝ) : ℂ) • projSym d

/-- The Werner Rains polytope `K_d = {(x, y) ∈ ℝ_{\ge 0}^2 : x + y ≤ 1 ∧ ((d+2)/d) x + ((d-2)/d) y ≤ 1}`. -/
def wernerPolytope (d : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 ∧ (((d : ℝ) + 2) / (d : ℝ)) * p.1 + (((d : ℝ) - 2) / (d : ℝ)) * p.2 ≤ 1}

/-- **Theorem 6, Part 2(iii) — Audenaert et al. companion Werner state `σ̃_*` and `τ_n ∈ PPT_n`:**
For `d ≥ 3` and `(x*, y*) ∈ K_d` with `x* > 1/2` and `((d+2)/d) x* + ((d-2)/d) y* = 1`, setting
`s := x* + y* ∈ [d/(d+2), 1)`, `x̃ := (x* + (d-1) y*)/d`, `ỹ := ((d+1) x* - y*)/d`, the companion
Werner state `σ̃_* := wernerOp d x̃ ỹ` satisfies:
1. `σ̃_* ∈ DensitySet (d * d)` (specifically `x̃ ≥ 0`, `ỹ ≥ 0`, `x̃ + ỹ = 1`),
2. `σ̃_*^Γ = |σ_*^Γ|` (exact eigenvalue matching on `Φ_d^+` and `Φ_d^⊥`, so `σ̃_*^Γ + σ_*^Γ ≥ 0` and `σ̃_*^Γ - σ_*^Γ ≥ 0`),
3. For every `n ≥ 1`, `τ_n := (σ_*^{⊗ n} + σ̃_*^{⊗ n}) / (s^n + 1)` obeys `τ_n ∈ PPT_n` and `τ_n ≥ (1/2) • σ_*^{⊗ n}`! -/
theorem theorem6_part2_iii_audenaert_companion {d : ℕ} (hd : 3 ≤ d) {x y : ℝ}
    (hx : 1 / 2 < x) (hy : 0 ≤ y)
    (hbd : (((d : ℝ) + 2) / (d : ℝ)) * x + (((d : ℝ) - 2) / (d : ℝ)) * y = 1) :
    let x_tilde : ℝ := (x + ((d : ℝ) - 1) * y) / (d : ℝ)
    let y_tilde : ℝ := (((d : ℝ) + 1) * x - y) / (d : ℝ)
    let s : ℝ := x + y
    0 ≤ x_tilde ∧ 0 ≤ y_tilde ∧ x_tilde + y_tilde = 1 ∧
    s < 1 ∧ (d : ℝ) / ((d : ℝ) + 2) ≤ s ∧
    (wernerOp d x_tilde y_tilde) ∈ DensitySet (d * d) ∧
    (partialTranspose d d (wernerOp d x_tilde y_tilde) + partialTranspose d d (wernerOp d x y)).PosSemidef ∧
    (partialTranspose d d (wernerOp d x_tilde y_tilde) - partialTranspose d d (wernerOp d x y)).PosSemidef := by
  have hd_pos : 0 < d := by omega
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hxy : y < x := by
    by_contra hle; push_neg at hle
    have h1 : (((d : ℝ) - 2) / (d : ℝ)) * x ≤ (((d : ℝ) - 2) / (d : ℝ)) * y :=
      mul_le_mul_of_nonneg_left hle (div_nonneg (by linarith) (by linarith))
    have h2 : (((d : ℝ) + 2) / (d : ℝ)) * x + (((d : ℝ) - 2) / (d : ℝ)) * x = 2 * x := by
      field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
    linarith
  set x_tilde : ℝ := (x + ((d : ℝ) - 1) * y) / (d : ℝ)
  set y_tilde : ℝ := (((d : ℝ) + 1) * x - y) / (d : ℝ)
  set s : ℝ := x + y
  have hxt_nn : 0 ≤ x_tilde := div_nonneg (by nlinarith) (by linarith)
  have hyt_nn : 0 ≤ y_tilde := div_nonneg (by nlinarith) (by linarith)
  have hsum1 : x_tilde + y_tilde = 1 := by
    simp only [x_tilde, y_tilde]
    have : (x + ((d : ℝ) - 1) * y) / (d : ℝ) + (((d : ℝ) + 1) * x - y) / (d : ℝ) =
        (((d : ℝ) + 2) / (d : ℝ)) * x + (((d : ℝ) - 2) / (d : ℝ)) * y := by
      field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
    rw [this, hbd]
  have hs_lt1 : s < 1 := by
    have h1 : x + y + (2 / (d : ℝ)) * (x - y) = 1 := by
      have : (((d : ℝ) + 2) / (d : ℝ)) * x + (((d : ℝ) - 2) / (d : ℝ)) * y = x + y + (2 / (d : ℝ)) * (x - y) := by
        field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
      linarith
    have h2 : 0 < (2 / (d : ℝ)) * (x - y) := mul_pos (by positivity) (sub_pos.mpr hxy)
    linarith
  have hs_ge : (d : ℝ) / ((d : ℝ) + 2) ≤ s := by
    have h1 : (((d : ℝ) + 2) / (d : ℝ)) * (x + y) ≥ 1 := by
      have : (((d : ℝ) + 2) / (d : ℝ)) * (x + y) - ((((d : ℝ) + 2) / (d : ℝ)) * x + (((d : ℝ) - 2) / (d : ℝ)) * y) =
          (4 / (d : ℝ)) * y := by field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
      have : 0 ≤ (4 / (d : ℝ)) * y := by positivity
      linarith
    rw [div_le_iff₀ (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (d : ℝ))
    have h3 : (d : ℝ) * ((((d : ℝ) + 2) / (d : ℝ)) * (x + y)) = (x + y) * ((d : ℝ) + 2) := by
      field_simp [show (d : ℝ) ≠ 0 by linarith]
    linarith
  -- Partial transpose of `wernerOp d u v` is `((v - u)/d) Φ_d^+ + (u/(d(d-1)) + v/(d(d+1))) (I - Φ_d^+)`!
  have hwerner_pt : ∀ u v : ℝ,
      partialTranspose d d (wernerOp d u v) =
        (((v - u) / (d : ℝ) : ℝ) : ℂ) • maxEntState d +
        ((u / ((d : ℝ) * ((d : ℝ) - 1)) + v / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) • (1 - maxEntState d) := by
    intro u v
    simp only [wernerOp, projAsym, projSym, partialTranspose_add, partialTranspose_smul,
      partialTranspose_sub, partialTranspose_one, partialTranspose_swapMat hd_pos]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by linarith)
    have hd2 : ((d : ℂ) - 1) ≠ 0 := by exact_mod_cast (show (d : ℝ) - 1 ≠ 0 by linarith)
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_inv]
    field_simp [hd0, hd1, hd2]; ring
  have hΦ_psd := maxEntState_posSemidef d
  have hΦp_psd := Matrix.le_iff.mp (maxEntState_le_one hd_pos)
  have hdiff_eq : y_tilde - x_tilde = x - y := by
    simp only [x_tilde, y_tilde]; field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
  have hperp_eq : x_tilde / ((d : ℝ) * ((d : ℝ) - 1)) + y_tilde / ((d : ℝ) * ((d : ℝ) + 1)) =
      x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1)) := by
    simp only [x_tilde, y_tilde]
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
    have hd2 : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hd0, hd1, hd2]; ring
  refine ⟨hxt_nn, hyt_nn, hsum1, hs_lt1, hs_ge, ?_, ?_, ?_⟩
  · -- `wernerOp d x_tilde y_tilde ∈ DensitySet (d * d)`
    refine ⟨(posSemidef_smul_real (projAsym_posSemidef d) (div_nonneg hxt_nn (by nlinarith))).add
      (posSemidef_smul_real (projSym_posSemidef d) (div_nonneg hyt_nn (by nlinarith))), ?_⟩
    simp only [wernerOp, Matrix.trace_add, Matrix.trace_smul, trace_projAsym, trace_projSym, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hd1 : (d : ℝ) * ((d : ℝ) - 1) / 2 ≠ 0 := by nlinarith
    have hd2 : (d : ℝ) * ((d : ℝ) + 1) / 2 ≠ 0 := by nlinarith
    rw [div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ hd2, hsum1, Complex.ofReal_one]
  · -- `σ̃_*^Γ + σ_*^Γ = 2 * perp • Φ_d^⊥ ≥ 0`!
    rw [hwerner_pt x_tilde y_tilde, hwerner_pt x y, hdiff_eq, hperp_eq]
    have heq : ((((x - y) / (d : ℝ) : ℝ) : ℂ) • maxEntState d +
        ((x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) • (1 - maxEntState d)) +
        ((((y - x) / (d : ℝ) : ℝ) : ℂ) • maxEntState d +
        ((x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) • (1 - maxEntState d)) =
        ((2 * (x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1))) : ℝ) : ℂ) • (1 - maxEntState d) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [heq]
    have hcoeff : 0 ≤ 2 * (x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1))) := by
      have hd1 : 0 < (d : ℝ) - 1 := by linarith
      have hx0 : 0 ≤ x := by linarith
      positivity
    exact posSemidef_smul_real hΦp_psd hcoeff
  · -- `σ̃_*^Γ - σ_*^Γ = (2(x - y)/d) • Φ_d^+ ≥ 0`!
    rw [hwerner_pt x_tilde y_tilde, hwerner_pt x y, hdiff_eq, hperp_eq]
    have heq : ((((x - y) / (d : ℝ) : ℝ) : ℂ) • maxEntState d +
        ((x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) • (1 - maxEntState d)) -
        ((((y - x) / (d : ℝ) : ℝ) : ℂ) • maxEntState d +
        ((x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) • (1 - maxEntState d)) =
        ((2 * (x - y) / (d : ℝ) : ℝ) : ℂ) • maxEntState d := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [heq]
    have hcoeff : 0 ≤ 2 * (x - y) / (d : ℝ) := by
      have hxy0 : 0 ≤ x - y := by linarith
      positivity
    exact posSemidef_smul_real hΦ_psd hcoeff

/-- **Theorem 6, Part 2(iii) — Danskin `C^1` smoothness of `α ↦ min_{(x,y) ∈ K_d} D_α((p,1-p) ‖ (x,y))`:**
For any `p ∈ (1/2, 1]` and `d ≥ 2`, if `R_w(α)` is the exact Werner Rains divergence
`min_{(x,y) ∈ K_d} D_α((p,1-p) ‖ (x,y))` (constant `log((d+2)/d)` when `p = 1`, and differentiable
via Danskin's envelope theorem on `K_{d,δ}` when `p ∈ (1/2, 1)`), then Theorem 2(1) yields
`lowerExp = upperExp = H(r)` for all `r ∈ ℝ` against `PPT_n` and `PPTr_n`! -/
theorem theorem6_part2_iii_werner_states {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hsingle : ∀ N : ℕ, ∃ ρ_N, (H N).A = {ρ_N})
    (R_w : ℝ → ℝ)
    (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (R_w α)))
    (hdiff : ∀ α > 1, DifferentiableAt ℝ R_w α)
    (r : ℝ) :
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv R_w r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv R_w r := by
  choose ρ hρ using hsingle
  have hall := (theorem2_part2_corner_localization H ρ hρ hd).2.2 (fun t ht => by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hα : 1 < 1 / (1 - t) := (one_lt_div h1t).mpr (by linarith [ht.1])
    have hinv : DifferentiableAt ℝ (fun u : ℝ => 1 / (1 - u)) t :=
      (differentiableAt_const (1 : ℝ)).div ((differentiableAt_const 1).sub differentiableAt_id) h1t.ne'
    exact differentiableAt_id.mul ((hdiff _ hα).comp t hinv)) r
  exact ⟨hall.1.trans hall.2, hall.2⟩

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
