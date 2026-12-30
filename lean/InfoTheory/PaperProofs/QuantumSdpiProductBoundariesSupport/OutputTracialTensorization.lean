import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.HalfTracialTensorization

/-!
# Output-Tracial Tensorization and Non-Flatness Corollary (Theorem 3 Case 2 & Corollary 1)

This module proves the dual half of **Theorem 3** (Case 2: output-tracial tensorization)
together with factor-swap symmetry and **Corollary 1** (all four states `σ₁, σ₂, N₁(σ₁), N₂(σ₂)`
must be non-maximally-mixed for any strict tensorization violation of `η_{χ²_κ}`).

## Main results
- `petzDualNormSq_pythagoras`: dual Pythagorean identity (eq. (15)).
- `outputTracial_tensorization`: Theorem 3 Case 2 —
  if `N₁(σ₁) = I_{d₁'}/d₁'`, then
  `η_{χ²_κ}(N₁ ⊗ N₂, σ₁ ⊗ σ₂) = max(η_{χ²_κ}(N₁, σ₁), η_{χ²_κ}(N₂, σ₂))`.
- `swap_etaChiSq`: swapping the two tensor factors preserves `η_{χ²_κ}`.
- `halfTracial_tensorization_right`, `outputTracial_tensorization_right`: symmetric versions
  when the second factor has flat input or flat output.
- `nonflat_necessary_for_violation`: **Corollary 1** — if
  `η_{χ²_κ}(N₁ ⊗ N₂, σ₁ ⊗ σ₂) > max(η_{χ²_κ}(N₁, σ₁), η_{χ²_κ}(N₂, σ₂))`, then
  `σ₁ ≠ I_{d₁}/d₁`, `σ₂ ≠ I_{d₂}/d₂`, `N₁(σ₁) ≠ I_{d₁'}/d₁'`, and `N₂(σ₂) ≠ I_{d₂'}/d₂'`.
-/

open InfoTheory InfoTheory.Bridge
open scoped Matrix BigOperators ComplexOrder

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- Conditional expectation over the second factor weighted by `τ₂`:
`(condExpB τ₂ Y)_{r,s} = Tr(τ₂ · matBlock Y r s)`. -/
def condExpB {d₁ d₂ : ℕ} (τ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (Y : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  Matrix.of fun r s => (τ₂ * matBlock Y r s).trace

theorem condExpB_isHermitian {d₁ d₂ : ℕ} {τ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {Y : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ}
    (hτ₂ : τ₂.IsHermitian) (hY : Y.IsHermitian) : (condExpB τ₂ Y).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, condExpB, Matrix.of_apply]
  have hmb : (matBlock Y s r)ᴴ = matBlock Y r s := by
    ext a b
    have := congrFun (congrFun hY.eq (finProdFinEquiv (r, a))) (finProdFinEquiv (s, b))
    simpa [matBlock, Matrix.conjTranspose_apply] using this
  calc star (τ₂ * matBlock Y s r).trace
      = ((τ₂ * matBlock Y s r)ᴴ).trace := by rw [Matrix.trace_conjTranspose]
    _ = ((matBlock Y s r)ᴴ * τ₂ᴴ).trace := by rw [Matrix.conjTranspose_mul]
    _ = (matBlock Y r s * τ₂).trace := by rw [hmb, hτ₂.eq]
    _ = (τ₂ * matBlock Y r s).trace := Matrix.trace_mul_comm _ _

theorem condExpB_trace_mul {d₁ d₂ : ℕ} (τ₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (τ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (Y : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    (τ₁ * condExpB τ₂ Y).trace = (kronMat τ₁ τ₂ * Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, condExpB, Matrix.of_apply,
    matBlock, Finset.mul_sum]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsw1 : ∀ f : Fin d₁ → Fin d₂ → Fin d₂ → ℂ,
      (∑ s, ∑ k, ∑ l, f s k l) = ∑ k, ∑ s, ∑ l, f s k l := fun f => Finset.sum_comm
  rw [hsw1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
  rw [kronMat_finProdFinEquiv]; ring

private theorem trace_conj_mul_conj {d : ℕ} {U A B : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) :
    (Uᴴ * A * U * (Uᴴ * B * U)).trace = (A * B).trace := by
  have h1 : Uᴴ * A * U * (Uᴴ * B * U) = (Uᴴ * A * B) * U := by
    rw [Matrix.mul_assoc (Uᴴ * A) U, Matrix.mul_assoc Uᴴ B U, ← Matrix.mul_assoc U Uᴴ, hU,
      Matrix.one_mul, ← Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- `condExpB` intertwines local unitary conjugation `U₁ ⊗ U₂`. -/
theorem condExpB_conj_kron {d₁ d₂ : ℕ}
    (U₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hU₂_r : U₂ * U₂ᴴ = 1) (τ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (Y : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    condExpB (U₂ᴴ * τ₂ * U₂) ((kronMat U₁ U₂)ᴴ * Y * kronMat U₁ U₂) =
      U₁ᴴ * condExpB τ₂ Y * U₁ := by
  ext r s
  simp only [condExpB, Matrix.of_apply]
  have hmb : matBlock ((kronMat U₁ U₂)ᴴ * Y * kronMat U₁ U₂) r s =
      ∑ p₁ : Fin d₁, ∑ q₁ : Fin d₁,
        (star (U₁ p₁ r) * U₁ q₁ s) • (U₂ᴴ * matBlock Y p₁ q₁ * U₂) := by
    ext a b
    simp only [matBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hsw : ∀ f : Fin d₁ → Fin d₂ → Fin d₁ → Fin d₂ → ℂ,
        (∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, f p₁ p₂ q₁ q₂) = ∑ p₁, ∑ q₁, ∑ q₂, ∑ p₂, f p₁ p₂ q₁ q₂ := by
      intro f
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      calc ∑ p₂, ∑ q₁, ∑ q₂, f p₁ p₂ q₁ q₂
          = ∑ q₁, ∑ p₂, ∑ q₂, f p₁ p₂ q₁ q₂ := Finset.sum_comm
        _ = ∑ q₁, ∑ q₂, ∑ p₂, f p₁ p₂ q₁ q₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ p₁ : Fin d₁, ∑ p₂ : Fin d₂, ∑ q₁ : Fin d₁, ∑ q₂ : Fin d₂,
        star (U₁ p₁ r) * star (U₂ p₂ a) * Y (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
          (U₁ q₁ s * U₂ q₂ b)
    · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
      rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, star_mul]; ring
    · rw [hsw]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
  rw [hmb, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [trace_conj_mul_conj hU₂_r]; ring

private theorem dual_pythagoras_sum_identity {d₁ d₂ : ℕ} (M : PetzMean)
    (ev₁ : Fin d₁ → ℝ) (ev₂ : Fin d₂ → ℝ)
    (hev₁ : ∀ i, 0 < ev₁ i) (hev₂ : ∀ k, 0 < ev₂ k)
    (hsum_ev₂ : ∑ k : Fin d₂, ev₂ k = 1)
    (Ytilde : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
    (Y1tilde : Matrix (Fin d₁) (Fin d₁) ℂ)
    (hY1tilde_eq : ∀ r s : Fin d₁,
      Y1tilde r s = ∑ k : Fin d₂, (ev₂ k : ℂ) * Ytilde (finProdFinEquiv (r, k)) (finProdFinEquiv (s, k))) :
    (∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
      M.m (ev₁ i₁ * ev₂ i₂) (ev₁ j₁ * ev₂ j₂) *
      Complex.normSq (Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)))) =
    (∑ i₁, ∑ j₁, M.m (ev₁ i₁) (ev₁ j₁) * Complex.normSq (Y1tilde i₁ j₁)) +
    (∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
      M.m (ev₁ i₁ * ev₂ i₂) (ev₁ j₁ * ev₂ j₂) *
      Complex.normSq ((Ytilde - kronMat Y1tilde (1 : Matrix (Fin d₂) (Fin d₂) ℂ))
        (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)))) := by
  have hswap : ∀ f : Fin d₁ → Fin d₂ → Fin d₁ → Fin d₂ → ℝ,
      (∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, f i₁ i₂ j₁ j₂) = ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, f i₁ i₂ j₁ j₂ :=
    fun f => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  have hterm : ∀ i₂ j₂ : Fin d₂,
      M.m (ev₁ i₁ * ev₂ i₂) (ev₁ j₁ * ev₂ j₂) *
        Complex.normSq ((Ytilde - kronMat Y1tilde (1 : Matrix (Fin d₂) (Fin d₂) ℂ))
          (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) =
      M.m (ev₁ i₁ * ev₂ i₂) (ev₁ j₁ * ev₂ j₂) *
        Complex.normSq (Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) -
      (if i₂ = j₂ then
        ev₂ i₂ * M.m (ev₁ i₁) (ev₁ j₁) *
          (2 * (star (Y1tilde i₁ j₁) * Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re -
           Complex.normSq (Y1tilde i₁ j₁))
       else 0) := by
    intro i₂ j₂
    simp only [Matrix.sub_apply, kronMat_finProdFinEquiv, Matrix.one_apply]
    by_cases hij : i₂ = j₂
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hhom : M.m (ev₁ i₁ * ev₂ i₂) (ev₁ j₁ * ev₂ i₂) = ev₂ i₂ * M.m (ev₁ i₁) (ev₁ j₁) := by
        rw [mul_comm (ev₁ i₁), mul_comm (ev₁ j₁)]
        exact M.homog (hev₂ i₂) (hev₁ i₁) (hev₁ j₁)
      rw [hhom]
      have hns : Complex.normSq (Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂)) - Y1tilde i₁ j₁) =
          Complex.normSq (Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))) -
          2 * (star (Y1tilde i₁ j₁) * Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re +
          Complex.normSq (Y1tilde i₁ j₁) := by
        rw [Complex.normSq_sub]
        have hre : (Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂)) * (starRingEnd ℂ) (Y1tilde i₁ j₁)).re =
            (star (Y1tilde i₁ j₁) * Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re := by
          rw [mul_comm]; rfl
        linarith
      rw [hns]; ring
    · simp only [hij, ↓reduceIte, mul_zero, sub_zero]
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdiag_sum :
      ∑ i₂ : Fin d₂, ev₂ i₂ * M.m (ev₁ i₁) (ev₁ j₁) *
        (2 * (star (Y1tilde i₁ j₁) * Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re -
         Complex.normSq (Y1tilde i₁ j₁)) =
      M.m (ev₁ i₁) (ev₁ j₁) * Complex.normSq (Y1tilde i₁ j₁) := by
    have hre_sum : ∑ i₂ : Fin d₂, ev₂ i₂ *
        (star (Y1tilde i₁ j₁) * Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re =
        Complex.normSq (Y1tilde i₁ j₁) := by
      calc ∑ i₂ : Fin d₂, ev₂ i₂ *
            (star (Y1tilde i₁ j₁) * Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re
          = ∑ i₂ : Fin d₂, ((ev₂ i₂ : ℂ) * (star (Y1tilde i₁ j₁) *
              Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂)))).re := by
              refine Finset.sum_congr rfl fun i₂ _ => by simp [Complex.mul_re]
        _ = (∑ i₂ : Fin d₂, (ev₂ i₂ : ℂ) * (star (Y1tilde i₁ j₁) *
              Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂)))).re := by
              rw [Complex.re_sum]
        _ = (star (Y1tilde i₁ j₁) * ∑ i₂ : Fin d₂, (ev₂ i₂ : ℂ) *
              Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (star (Y1tilde i₁ j₁) * Y1tilde i₁ j₁).re := by rw [← hY1tilde_eq i₁ j₁]
        _ = Complex.normSq (Y1tilde i₁ j₁) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    calc ∑ i₂ : Fin d₂, ev₂ i₂ * M.m (ev₁ i₁) (ev₁ j₁) *
          (2 * (star (Y1tilde i₁ j₁) * Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re -
           Complex.normSq (Y1tilde i₁ j₁))
        = M.m (ev₁ i₁) (ev₁ j₁) * (2 * ∑ i₂ : Fin d₂, ev₂ i₂ *
            (star (Y1tilde i₁ j₁) * Ytilde (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))).re -
            (∑ i₂ : Fin d₂, ev₂ i₂) * Complex.normSq (Y1tilde i₁ j₁)) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ => by ring
      _ = M.m (ev₁ i₁) (ev₁ j₁) * Complex.normSq (Y1tilde i₁ j₁) := by
            rw [hre_sum, hsum_ev₂]; ring
  linarith

/-- **Dual Pythagorean identity (eq. (15))**: for any full-rank `τ₁, τ₂` with `Tr(τ₂) = 1`
and any `Y`, letting `Y₁ = condExpB τ₂ Y`,
`‖Y‖²_{J_{τ₁ ⊗ τ₂}} = ‖Y₁‖²_{J_{τ₁}} + ‖Y - Y₁ ⊗ I‖²_{J_{τ₁ ⊗ τ₂}}`. -/
theorem petzDualNormSq_pythagoras {d₁ d₂ : ℕ} (M : PetzMean)
    {τ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {τ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hτ₁ : τ₁.PosDef) (hτ₂ : τ₂.PosDef) (hτ₂_tr : τ₂.trace = 1)
    (Y : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    petzDualNormSq M (kronMat τ₁ τ₂) (kronMat_posDef hτ₁ hτ₂) Y =
      petzDualNormSq M τ₁ hτ₁ (condExpB τ₂ Y) +
      petzDualNormSq M (kronMat τ₁ τ₂) (kronMat_posDef hτ₁ hτ₂)
        (Y - kronMat (condExpB τ₂ Y) (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) := by
  let U₁ := hermEigUnitary hτ₁.isHermitian
  let U₂ := hermEigUnitary hτ₂.isHermitian
  let V := kronMat U₁ U₂
  let ev₁ := hτ₁.isHermitian.eigenvalues
  let ev₂ := hτ₂.isHermitian.eigenvalues
  let Ytilde := Vᴴ * Y * V
  let Y₁ := condExpB τ₂ Y
  let Y1tilde := U₁ᴴ * Y₁ * U₁
  have hsum_ev₂ : ∑ k : Fin d₂, ev₂ k = 1 := by
    have h1 := sum_eigenvalues_eq_trace hτ₂.isHermitian
    rw [hτ₂_tr] at h1
    have hre := congrArg Complex.re h1
    simpa [Complex.re_sum, ev₂] using hre
  have hY1tilde_eq : ∀ r s : Fin d₁,
      Y1tilde r s = ∑ k : Fin d₂, (ev₂ k : ℂ) * Ytilde (finProdFinEquiv (r, k)) (finProdFinEquiv (s, k)) := by
    intro r s
    have hce := condExpB_conj_kron U₁ U₂ (hermEigUnitary_self_mul hτ₂.isHermitian) τ₂ Y
    have hentry := congrFun (congrFun hce r) s
    rw [hermEigUnitary_diag hτ₂.isHermitian] at hentry
    dsimp [Y1tilde, Y₁, Ytilde, V]
    rw [← hentry]
    simp only [condExpB, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      matBlock]
    rfl
  have hV_sub : Vᴴ * (Y - kronMat Y₁ 1) * V = Ytilde - kronMat Y1tilde 1 := by
    dsimp [Ytilde, Y1tilde, V]
    rw [Matrix.mul_sub, Matrix.sub_mul, kronMat_conjTranspose, kronMat_mul, kronMat_mul,
      Matrix.mul_one, hermEigUnitary_mul_self]
  rw [petzDualNormSq_kron M hτ₁ hτ₂ Y, petzDualNormSq_kron M hτ₁ hτ₂ (Y - kronMat Y₁ 1)]
  dsimp only [petzDualNormSq, weightedMatrixForm]
  have h1 : (kronMat (hermEigUnitary hτ₁.isHermitian) (hermEigUnitary hτ₂.isHermitian))ᴴ *
      (Y - kronMat (condExpB τ₂ Y) 1) *
      kronMat (hermEigUnitary hτ₁.isHermitian) (hermEigUnitary hτ₂.isHermitian) =
      Ytilde - kronMat Y1tilde (1 : Matrix (Fin d₂) (Fin d₂) ℂ) := hV_sub
  rw [h1]
  exact dual_pythagoras_sum_identity M ev₁ ev₂ hτ₁.eigenvalues_pos hτ₂.eigenvalues_pos
    hsum_ev₂ Ytilde Y1tilde hY1tilde_eq

/-- Adjoint of any quantum channel is unital: `N*(I) = I`. -/
theorem channelAdjoint_one {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    channelAdjoint N (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
  simp only [channelAdjoint, Matrix.mul_one, N.tracePreserving]

/-- Adjoint of `channelTensor N₁ N₂` on a product `A ⊗ B` is `N₁*(A) ⊗ N₂*(B)`. -/
theorem channelAdjoint_channelTensor_kron {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (A : Matrix (Fin d₂) (Fin d₂) ℂ) (B : Matrix (Fin e₂) (Fin e₂) ℂ) :
    channelAdjoint (channelTensor N₁ N₂) (kronMat A B) =
      kronMat (channelAdjoint N₁ A) (channelAdjoint N₂ B) := by
  unfold channelAdjoint channelTensor
  dsimp only
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have hterm : ∀ a : Fin N₁.numKraus, ∀ b : Fin N₂.numKraus,
      (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * kronMat A B * kronMat (N₁.kraus a) (N₂.kraus b) =
        kronMat ((N₁.kraus a)ᴴ * A * N₁.kraus a) ((N₂.kraus b)ᴴ * B * N₂.kraus b) := by
    intro a b
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul]
  simp_rw [hterm]
  ext p q
  simp only [Matrix.sum_apply, kronMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- `condExpB` intertwines `channelAdjoint (channelTensor N₁ N₂)`. -/
theorem condExpB_channelAdjoint_tensor {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (σ₂ : Matrix (Fin e₁) (Fin e₁) ℂ)
    (Y : Matrix (Fin (d₂ * e₂)) (Fin (d₂ * e₂)) ℂ) :
    condExpB σ₂ (channelAdjoint (channelTensor N₁ N₂) Y) =
      channelAdjoint N₁ (condExpB (N₂.applyMat σ₂) Y) := by
  ext r s
  have h1 : (channelAdjoint (channelTensor N₁ N₂) Y) =
      ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
        (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * Y * kronMat (N₁.kraus a) (N₂.kraus b) := by
    unfold channelAdjoint channelTensor
    dsimp only
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
  simp only [condExpB, Matrix.of_apply, h1]
  have hmb_sum : matBlock (∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
      (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * Y * kronMat (N₁.kraus a) (N₂.kraus b)) r s =
      ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
        ∑ p₁ : Fin d₂, ∑ q₁ : Fin d₂,
          (star (N₁.kraus a p₁ r) * N₁.kraus a q₁ s) •
            ((N₂.kraus b)ᴴ * matBlock Y p₁ q₁ * N₂.kraus b) := by
    ext x y
    simp only [matBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hsw : ∀ f : Fin d₂ → Fin e₂ → Fin d₂ → Fin e₂ → ℂ,
        (∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, f p₁ p₂ q₁ q₂) = ∑ p₁, ∑ q₁, ∑ q₂, ∑ p₂, f p₁ p₂ q₁ q₂ := by
      intro f
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      calc ∑ p₂, ∑ q₁, ∑ q₂, f p₁ p₂ q₁ q₂
          = ∑ q₁, ∑ p₂, ∑ q₂, f p₁ p₂ q₁ q₂ := Finset.sum_comm
        _ = ∑ q₁, ∑ q₂, ∑ p₂, f p₁ p₂ q₁ q₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ p₁ : Fin d₂, ∑ p₂ : Fin e₂, ∑ q₁ : Fin d₂, ∑ q₂ : Fin e₂,
        star (N₁.kraus a p₁ r) * star (N₂.kraus b p₂ x) *
          Y (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
          (N₁.kraus a q₁ s * N₂.kraus b q₂ y)
    · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
      rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, star_mul]; ring
    · rw [hsw]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
  rw [hmb_sum, Matrix.mul_sum, Matrix.trace_sum]
  simp only [channelAdjoint, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    condExpB, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hinner : ∀ b : Fin N₂.numKraus,
      (σ₂ * ∑ p₁ : Fin d₂, ∑ q₁ : Fin d₂,
        (star (N₁.kraus a p₁ r) * N₁.kraus a q₁ s) •
          ((N₂.kraus b)ᴴ * matBlock Y p₁ q₁ * N₂.kraus b)).trace =
      ∑ p₁ : Fin d₂, ∑ q₁ : Fin d₂,
        (star (N₁.kraus a p₁ r) * N₁.kraus a q₁ s) *
          (N₂.kraus b * σ₂ * (N₂.kraus b)ᴴ * matBlock Y p₁ q₁).trace := by
    intro b
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc (σ₂ * ((N₂.kraus b)ᴴ * matBlock Y p₁ q₁ * N₂.kraus b)).trace
        = ((σ₂ * (N₂.kraus b)ᴴ * matBlock Y p₁ q₁) * N₂.kraus b).trace := by
            congr 1; repeat rw [Matrix.mul_assoc]
      _ = (N₂.kraus b * (σ₂ * (N₂.kraus b)ᴴ * matBlock Y p₁ q₁)).trace :=
            Matrix.trace_mul_comm _ (N₂.kraus b)
      _ = (N₂.kraus b * σ₂ * (N₂.kraus b)ᴴ * matBlock Y p₁ q₁).trace := by
            congr 1; repeat rw [Matrix.mul_assoc]
  simp_rw [hinner]
  have hsw3 : ∀ f : Fin N₂.numKraus → Fin d₂ → Fin d₂ → ℂ,
      (∑ b, ∑ p₁, ∑ q₁, f b p₁ q₁) = ∑ q₁, ∑ p₁, ∑ b, f b p₁ q₁ := by
    intro f
    calc ∑ b, ∑ p₁, ∑ q₁, f b p₁ q₁
        = ∑ p₁, ∑ b, ∑ q₁, f b p₁ q₁ := Finset.sum_comm
      _ = ∑ p₁, ∑ q₁, ∑ b, f b p₁ q₁ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q₁, ∑ p₁, ∑ b, f b p₁ q₁ := Finset.sum_comm
  rw [hsw3]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [← Finset.mul_sum]
  have hN2_tr : (∑ b : Fin N₂.numKraus, (N₂.kraus b * σ₂ * (N₂.kraus b)ᴴ * matBlock Y p₁ q₁).trace) =
      (N₂.applyMat σ₂ * matBlock Y p₁ q₁).trace := by
    rw [← Matrix.trace_sum, ← Matrix.sum_mul]; rfl
  rw [hN2_tr]; ring

/-- Blockwise action of `channelAdjoint (channelTensor (idQuantumChannel d₁) N₂)`. -/
theorem matBlock_idTensor_adjoint {d₁ e₁ e₂ : ℕ} (N₂ : QuantumChannel e₁ e₂)
    (Z : Matrix (Fin (d₁ * e₂)) (Fin (d₁ * e₂)) ℂ) (i j : Fin d₁) :
    matBlock (channelAdjoint (channelTensor (idQuantumChannel d₁) N₂) Z) i j =
      channelAdjoint N₂ (matBlock Z i j) := by
  have h1 : channelAdjoint (channelTensor (idQuantumChannel d₁) N₂) Z =
      ∑ b : Fin N₂.numKraus,
        (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (N₂.kraus b))ᴴ * Z *
          kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (N₂.kraus b) := by
    unfold channelAdjoint channelTensor
    dsimp only
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [Equiv.symm_apply_apply]
    have hsum1 : ∀ f : Fin (idQuantumChannel d₁).numKraus → Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ,
        (∑ x, f x) = f ⟨0, by simp [idQuantumChannel]⟩ := fun f =>
      Fin.sum_univ_one (f := fun x : Fin 1 => f x)
    rw [hsum1]
    dsimp only [idQuantumChannel]
  rw [h1]
  ext r s
  simp only [matBlock, Matrix.of_apply, Matrix.sum_apply, channelAdjoint]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ q₁ : Fin d₁, ∀ q₂ : Fin e₂, ∀ p₁ : Fin d₁, ∀ p₂ : Fin e₂,
      star (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (N₂.kraus b)
          (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (i, r))) *
        Z (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
        kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (N₂.kraus b)
          (finProdFinEquiv (q₁, q₂)) (finProdFinEquiv (j, s)) =
      (if p₁ = i then 1 else 0) * (if q₁ = j then 1 else 0) *
        (star (N₂.kraus b p₂ r) * Z (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) *
          N₂.kraus b q₂ s) := by
    intro q₁ q₂ p₁ p₂
    rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, star_mul]
    simp only [Matrix.one_apply]
    have hst : star (if p₁ = i then (1 : ℂ) else 0) = if p₁ = i then 1 else 0 := by
      split_ifs <;> simp
    rw [hst]; ring
  simp_rw [hterm]
  trans ∑ q₁ : Fin d₁, (if q₁ = j then (1 : ℂ) else 0) *
      ∑ q₂ : Fin e₂, ∑ p₁ : Fin d₁, (if p₁ = i then (1 : ℂ) else 0) *
        ∑ p₂ : Fin e₂, star (N₂.kraus b p₂ r) *
          Z (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) * N₂.kraus b q₂ s
  · refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.of_apply]

/-- Factorization of the adjoint:
`(N₁ ⊗ N₂)*(Z) = (N₁ ⊗ id_{e₁})*((id_{d₂} ⊗ N₂)*(Z))`. -/
theorem channelAdjoint_channelTensor_comp {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (Z : Matrix (Fin (d₂ * e₂)) (Fin (d₂ * e₂)) ℂ) :
    channelAdjoint (channelTensor N₁ N₂) Z =
      channelAdjoint (channelTensor N₁ (idQuantumChannel e₁))
        (channelAdjoint (channelTensor (idQuantumChannel d₂) N₂) Z) := by
  have h1 : channelAdjoint (channelTensor N₁ N₂) Z =
      ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
        (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * Z * kronMat (N₁.kraus a) (N₂.kraus b) := by
    unfold channelAdjoint channelTensor; dsimp only
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
  have h2 : channelAdjoint (channelTensor (idQuantumChannel d₂) N₂) Z =
      ∑ b : Fin N₂.numKraus,
        (kronMat (1 : Matrix (Fin d₂) (Fin d₂) ℂ) (N₂.kraus b))ᴴ * Z *
          kronMat (1 : Matrix (Fin d₂) (Fin d₂) ℂ) (N₂.kraus b) := by
    unfold channelAdjoint channelTensor; dsimp only
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [Equiv.symm_apply_apply]
    have hsum1 : ∀ f : Fin (idQuantumChannel d₂).numKraus → Matrix (Fin (d₂ * e₁)) (Fin (d₂ * e₁)) ℂ,
        (∑ x, f x) = f ⟨0, by simp [idQuantumChannel]⟩ := fun f =>
      Fin.sum_univ_one (f := fun x : Fin 1 => f x)
    rw [hsum1]; dsimp only [idQuantumChannel]
  have h3 : ∀ W : Matrix (Fin (d₂ * e₁)) (Fin (d₂ * e₁)) ℂ,
      channelAdjoint (channelTensor N₁ (idQuantumChannel e₁)) W =
        ∑ a : Fin N₁.numKraus,
          (kronMat (N₁.kraus a) (1 : Matrix (Fin e₁) (Fin e₁) ℂ))ᴴ * W *
            kronMat (N₁.kraus a) (1 : Matrix (Fin e₁) (Fin e₁) ℂ) := by
    intro W
    unfold channelAdjoint channelTensor; dsimp only
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsum1 : ∀ f : Fin (idQuantumChannel e₁).numKraus → Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ,
        (∑ x, f x) = f ⟨0, by simp [idQuantumChannel]⟩ := fun f =>
      Fin.sum_univ_one (f := fun x : Fin 1 => f x)
    rw [hsum1]; dsimp only [idQuantumChannel]
  rw [h1, h3, h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hR : kronMat (1 : Matrix (Fin d₂) (Fin d₂) ℂ) (N₂.kraus b) *
      kronMat (N₁.kraus a) (1 : Matrix (Fin e₁) (Fin e₁) ℂ) =
      kronMat (N₁.kraus a) (N₂.kraus b) := by
    rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← hR, Matrix.conjTranspose_mul]
  repeat rw [Matrix.mul_assoc]

/-- Half-tracial block decomposition of `petzDualNormSq`. -/
theorem petzDualNormSq_maxMixed_kron {d₁ d₂ : ℕ} (M : PetzMean) (hd₁ : 0 < d₁)
    {τ₂ : Matrix (Fin d₂) (Fin d₂) ℂ} (hτ₂ : τ₂.PosDef)
    (B : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    petzDualNormSq M (kronMat (maxMixedMat d₁) τ₂)
      (kronMat_posDef (maxMixedMat_posDef hd₁) hτ₂) B =
    (d₁ : ℝ)⁻¹ * ∑ i : Fin d₁, ∑ j : Fin d₁, petzDualNormSq M τ₂ hτ₂ (matBlock B i j) := by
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
  rw [petzDualNormSq_of_unitary_diag M (kronMat_posDef (maxMixedMat_posDef hd₁) hτ₂) hV_l hV_r μ hdiag B]
  unfold petzDualNormSq weightedMatrixForm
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
  have hhom : M.m (μ (finProdFinEquiv (i, a))) (μ (finProdFinEquiv (j, b))) =
      (d₁ : ℝ)⁻¹ * M.m (hτ₂.isHermitian.eigenvalues a) (hτ₂.isHermitian.eigenvalues b) := by
    simp only [μ, Equiv.symm_apply_apply]
    exact M.homog (inv_pos.mpr (Nat.cast_pos.mpr hd₁)) (hτ₂.eigenvalues_pos a) (hτ₂.eigenvalues_pos b)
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
          ∑ p₂ : Fin d₂, star (U₂ p₂ a) *
            B (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (q₁, q₂)) * U₂ q₂ b
    · refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        matBlock, Matrix.of_apply]
  rw [hhom, hentry]; ring

/-- Splitting a non-Hermitian matrix `H + i K` into Hermitian parts in `petzDualNormSq`. -/
theorem petzDualNormSq_hermitian_split {d : ℕ} (M : PetzMean)
    {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef)
    {H K : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    petzDualNormSq M τ hτ (H + Complex.I • K) =
      petzDualNormSq M τ hτ H + petzDualNormSq M τ hτ K := by
  let U := hermEigUnitary hτ.isHermitian
  let A := Uᴴ * H * U
  let B := Uᴴ * K * U
  have hA : A.IsHermitian := by
    change (Uᴴ * H * U)ᴴ = Uᴴ * H * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  have hB : B.IsHermitian := by
    change (Uᴴ * K * U)ᴴ = Uᴴ * K * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hK.eq, Matrix.mul_assoc]
  have hU_add : Uᴴ * (H + Complex.I • K) * U = A + Complex.I • B := by
    dsimp [A, B]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  unfold petzDualNormSq weightedMatrixForm
  change (∑ i, ∑ j, M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j) *
      Complex.normSq ((Uᴴ * (H + Complex.I • K) * U) i j)) =
    (∑ i, ∑ j, M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j) *
      Complex.normSq (A i j)) +
    (∑ i, ∑ j, M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j) *
      Complex.normSq (B i j))
  rw [hU_add]
  have hterm : ∀ i j : Fin d,
      Complex.normSq ((A + Complex.I • B) i j) =
        Complex.normSq (A i j) + Complex.normSq (B i j) +
        2 * (A i j * star (Complex.I * B i j)).re := by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_I, one_mul]
    rfl
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hcross : ∑ i : Fin d, ∑ j : Fin d,
      M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j) *
        (2 * (A i j * star (Complex.I * B i j)).re) = 0 := by
    have hantisym : ∀ i j : Fin d,
        M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j) *
          (2 * (A i j * star (Complex.I * B i j)).re) =
        -(M.m (hτ.isHermitian.eigenvalues j) (hτ.isHermitian.eigenvalues i) *
          (2 * (A j i * star (Complex.I * B j i)).re)) := by
      intro i j
      rw [M.symm (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j)]
      have hAji : A j i = star (A i j) := by
        have h := congrFun (congrFun hA.eq j) i
        exact h.symm
      have hBji : B j i = star (B i j) := by
        have h := congrFun (congrFun hB.eq j) i
        exact h.symm
      rw [hAji, hBji]
      have hre : (star (A i j) * star (Complex.I * star (B i j))).re =
          -(A i j * star (Complex.I * B i j)).re := by
        simp [Complex.star_def, Complex.mul_re, Complex.mul_im]
        ring
      rw [hre]; ring
    have hsum_neg : (∑ i : Fin d, ∑ j : Fin d,
        M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j) *
          (2 * (A i j * star (Complex.I * B i j)).re)) =
        -(∑ i : Fin d, ∑ j : Fin d,
          M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j) *
            (2 * (A i j * star (Complex.I * B i j)).re)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => hantisym j i
    linarith
  linarith

/-- **Theorem 3 (Case 2 — Output-tracial, dual upper bound)**:
If `N₁(σ₁) = I_{d₁'}/d₁'`, then for any Hermitian `Y` with `Tr((N₁(σ₁) ⊗ N₂(σ₂)) Y) = 0`,
`‖(N₁* ⊗ N₂*)(Y)‖²_{J_{σ₁ ⊗ σ₂}} ≤ max(C₁, C₂) · ‖Y‖²_{J_{N₁(σ₁) ⊗ N₂(σ₂)}}`. -/
theorem outputTracial_tensorization_upper (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁' : 0 < d₁') (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₂_tr : σ₂.trace = 1)
    (hN₁_flat : N₁.applyMat σ₁ = maxMixedMat d₁')
    (hN₂ : (N₂.applyMat σ₂).PosDef)
    {C₁ C₂ : ℝ}
    (hC₁ : ∀ Y₁ : Matrix (Fin d₁') (Fin d₁') ℂ, Y₁.IsHermitian →
      (maxMixedMat d₁' * Y₁).trace = 0 →
      petzDualNormSq M.toPetzMean σ₁ hσ₁ (channelAdjoint N₁ Y₁) ≤
        C₁ * petzDualNormSq M.toPetzMean (maxMixedMat d₁') (maxMixedMat_posDef hd₁') Y₁)
    (hC₂ : ∀ Y₂ : Matrix (Fin d₂') (Fin d₂') ℂ, Y₂.IsHermitian →
      (N₂.applyMat σ₂ * Y₂).trace = 0 →
      petzDualNormSq M.toPetzMean σ₂ hσ₂ (channelAdjoint N₂ Y₂) ≤
        C₂ * petzDualNormSq M.toPetzMean (N₂.applyMat σ₂) hN₂ Y₂)
    (Y : Matrix (Fin (d₁' * d₂')) (Fin (d₁' * d₂')) ℂ)
    (hY : Y.IsHermitian)
    (hY_orth : ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂) * Y).trace = 0) :
    petzDualNormSq M.toPetzMean (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂)
      (channelAdjoint (channelTensor N₁ N₂) Y) ≤
    max C₁ C₂ * petzDualNormSq M.toPetzMean
      ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂))
      (by rw [channelTensor_applyMat_kron, hN₁_flat]; exact kronMat_posDef (maxMixedMat_posDef hd₁') hN₂)
      Y := by
  have hτ₁ : (maxMixedMat d₁').PosDef := maxMixedMat_posDef hd₁'
  have hN₂_tr : (N₂.applyMat σ₂).trace = 1 := by rw [applyMat_trace, hσ₂_tr]
  have hout_eq : (channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂) =
      kronMat (maxMixedMat d₁') (N₂.applyMat σ₂) := by
    rw [channelTensor_applyMat_kron, hN₁_flat]
  have heq_rhs : petzDualNormSq M.toPetzMean ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂))
      (by rw [hout_eq]; exact kronMat_posDef hτ₁ hN₂) Y =
      petzDualNormSq M.toPetzMean (kronMat (maxMixedMat d₁') (N₂.applyMat σ₂))
        (kronMat_posDef hτ₁ hN₂) Y := by
    congr 1
  rw [heq_rhs]
  let Y₁ := condExpB (N₂.applyMat σ₂) Y
  let Z := Y - kronMat Y₁ (1 : Matrix (Fin d₂') (Fin d₂') ℂ)
  have hY₁_H : Y₁.IsHermitian := condExpB_isHermitian hN₂.isHermitian hY
  have hY₁_orth : (maxMixedMat d₁' * Y₁).trace = 0 := by
    rw [condExpB_trace_mul, ← hout_eq, hY_orth]
  have hZ_H : Z.IsHermitian := by
    change (Y - kronMat Y₁ 1)ᴴ = Y - kronMat Y₁ 1
    rw [Matrix.conjTranspose_sub, hY.eq, (kronMat_isHermitian hY₁_H Matrix.isHermitian_one).eq]
  have hce_in : condExpB σ₂ (channelAdjoint (channelTensor N₁ N₂) Y) = channelAdjoint N₁ Y₁ :=
    condExpB_channelAdjoint_tensor N₁ N₂ σ₂ Y
  have hZ_in : channelAdjoint (channelTensor N₁ N₂) Y -
      kronMat (condExpB σ₂ (channelAdjoint (channelTensor N₁ N₂) Y))
        (1 : Matrix (Fin d₂) (Fin d₂) ℂ) =
      channelAdjoint (channelTensor N₁ N₂) Z := by
    rw [hce_in]
    have hkr : kronMat (channelAdjoint N₁ Y₁) (1 : Matrix (Fin d₂) (Fin d₂) ℂ) =
        channelAdjoint (channelTensor N₁ N₂) (kronMat Y₁ (1 : Matrix (Fin d₂') (Fin d₂') ℂ)) := by
      rw [channelAdjoint_channelTensor_kron, channelAdjoint_one]
    rw [hkr]
    dsimp [Z]
    simp [channelAdjoint, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  rw [petzDualNormSq_pythagoras M.toPetzMean hσ₁ hσ₂ hσ₂_tr
    (channelAdjoint (channelTensor N₁ N₂) Y)]
  rw [hZ_in, hce_in]
  have hterm1 : petzDualNormSq M.toPetzMean σ₁ hσ₁ (channelAdjoint N₁ Y₁) ≤
      C₁ * petzDualNormSq M.toPetzMean (maxMixedMat d₁') hτ₁ Y₁ := hC₁ Y₁ hY₁_H hY₁_orth
  have hterm2_dpi :
      petzDualNormSq M.toPetzMean (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂)
        (channelAdjoint (channelTensor N₁ N₂) Z) ≤
      petzDualNormSq M.toPetzMean (kronMat (maxMixedMat d₁') σ₂) (kronMat_posDef hτ₁ hσ₂)
        (channelAdjoint (channelTensor (idQuantumChannel d₁') N₂) Z) := by
    rw [channelAdjoint_channelTensor_comp N₁ N₂ Z]
    have hst : (channelTensor N₁ (idQuantumChannel d₂)).applyMat (kronMat σ₁ σ₂) =
        kronMat (maxMixedMat d₁') σ₂ := by
      rw [channelTensor_applyMat_kron, hN₁_flat, idQuantumChannel_applyMat]
    have hpos_st : ((channelTensor N₁ (idQuantumChannel d₂)).applyMat (kronMat σ₁ σ₂)).PosDef := by
      rw [hst]; exact kronMat_posDef hτ₁ hσ₂
    have hdpi := M.dual_dpi (channelTensor N₁ (idQuantumChannel d₂))
      (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂) hpos_st
      (channelAdjoint (channelTensor (idQuantumChannel d₁') N₂) Z)
      (channelAdjoint_isHermitian _ hZ_H)
    have hcongr : petzDualNormSq M.toPetzMean
        ((channelTensor N₁ (idQuantumChannel d₂)).applyMat (kronMat σ₁ σ₂)) hpos_st
        (channelAdjoint (channelTensor (idQuantumChannel d₁') N₂) Z) =
      petzDualNormSq M.toPetzMean (kronMat (maxMixedMat d₁') σ₂) (kronMat_posDef hτ₁ hσ₂)
        (channelAdjoint (channelTensor (idQuantumChannel d₁') N₂) Z) := by
      congr 1
    linarith
  have hZ_ce : condExpB (N₂.applyMat σ₂) Z = 0 := by
    ext r s
    change (N₂.applyMat σ₂ * matBlock (Y - kronMat (condExpB (N₂.applyMat σ₂) Y) 1) r s).trace = 0
    have hmb_sub : matBlock (Y - kronMat (condExpB (N₂.applyMat σ₂) Y) 1) r s =
        matBlock Y r s - (condExpB (N₂.applyMat σ₂) Y r s) • (1 : Matrix (Fin d₂') (Fin d₂') ℂ) := by
      ext a b
      simp [matBlock, kronMat_finProdFinEquiv, Matrix.one_apply]
    rw [hmb_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, hN₂_tr, smul_eq_mul, mul_one]
    exact sub_self _
  have hterm2_blocks :
      petzDualNormSq M.toPetzMean (kronMat (maxMixedMat d₁') σ₂) (kronMat_posDef hτ₁ hσ₂)
        (channelAdjoint (channelTensor (idQuantumChannel d₁') N₂) Z) ≤
      C₂ * petzDualNormSq M.toPetzMean (kronMat (maxMixedMat d₁') (N₂.applyMat σ₂))
        (kronMat_posDef hτ₁ hN₂) Z := by
    rw [petzDualNormSq_maxMixed_kron M.toPetzMean hd₁' hσ₂,
        petzDualNormSq_maxMixed_kron M.toPetzMean hd₁' hN₂]
    rw [← mul_assoc, mul_comm C₂ (d₁' : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg d₁'))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [matBlock_idTensor_adjoint]
    let Mij := matBlock Z i j
    let Hij : Matrix (Fin d₂') (Fin d₂') ℂ := ((1 / 2 : ℝ) : ℂ) • (Mij + Mijᴴ)
    let Kij : Matrix (Fin d₂') (Fin d₂') ℂ := (-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (Mij - Mijᴴ)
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
      ext a b; simp [Complex.ofReal_ofNat]; ring
    have hMij_orth : (N₂.applyMat σ₂ * Mij).trace = 0 := by
      have := congrFun (congrFun hZ_ce i) j
      simpa [condExpB, Mij] using this
    have hMijH_orth : (N₂.applyMat σ₂ * Mijᴴ).trace = 0 := by
      have h1 : (N₂.applyMat σ₂ * Mijᴴ).trace = star (N₂.applyMat σ₂ * Mij).trace := by
        calc (N₂.applyMat σ₂ * Mijᴴ).trace
            = (Mijᴴ * N₂.applyMat σ₂).trace := Matrix.trace_mul_comm _ _
          _ = (Mijᴴ * (N₂.applyMat σ₂)ᴴ).trace := by rw [hN₂.isHermitian.eq]
          _ = ((N₂.applyMat σ₂ * Mij)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
          _ = star (N₂.applyMat σ₂ * Mij).trace := Matrix.trace_conjTranspose _
      rw [h1, hMij_orth, star_zero]
    have hHij_orth : (N₂.applyMat σ₂ * Hij).trace = 0 := by
      dsimp [Hij]
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, hMij_orth, hMijH_orth]
      simp
    have hKij_orth : (N₂.applyMat σ₂ * Kij).trace = 0 := by
      dsimp [Kij]
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, hMij_orth, hMijH_orth]
      simp
    have hN2_lin : channelAdjoint N₂ Mij =
        channelAdjoint N₂ Hij + Complex.I • channelAdjoint N₂ Kij := by
      rw [hsplit]
      simp [channelAdjoint, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
    change petzDualNormSq M.toPetzMean σ₂ hσ₂ (channelAdjoint N₂ Mij) ≤
        C₂ * petzDualNormSq M.toPetzMean (N₂.applyMat σ₂) hN₂ Mij
    rw [hN2_lin, petzDualNormSq_hermitian_split M.toPetzMean hσ₂
      (channelAdjoint_isHermitian N₂ hHij_H) (channelAdjoint_isHermitian N₂ hKij_H)]
    rw [hsplit, petzDualNormSq_hermitian_split M.toPetzMean hN₂ hHij_H hKij_H, mul_add]
    exact add_le_add (hC₂ Hij hHij_H hHij_orth) (hC₂ Kij hKij_H hKij_orth)
  rw [petzDualNormSq_pythagoras M.toPetzMean hτ₁ hN₂ hN₂_tr Y, mul_add]
  have h1_le : C₁ * petzDualNormSq M.toPetzMean (maxMixedMat d₁') hτ₁ Y₁ ≤
      max C₁ C₂ * petzDualNormSq M.toPetzMean (maxMixedMat d₁') hτ₁ Y₁ :=
    mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (petzDualNormSq_nonneg M.toPetzMean hτ₁ Y₁)
  have h2_le : C₂ * petzDualNormSq M.toPetzMean (kronMat (maxMixedMat d₁') (N₂.applyMat σ₂))
      (kronMat_posDef hτ₁ hN₂) Z ≤
      max C₁ C₂ * petzDualNormSq M.toPetzMean (kronMat (maxMixedMat d₁') (N₂.applyMat σ₂))
        (kronMat_posDef hτ₁ hN₂) Z :=
    mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (petzDualNormSq_nonneg M.toPetzMean (kronMat_posDef hτ₁ hN₂) Z)
  linarith

/-- **Theorem 3 (Case 2 — Output-tracial, exact equality)**:
If `N₁(σ₁) = I_{d₁'}/d₁'`, then
`η_{χ²_κ}(N₁ ⊗ N₂, σ₁ ⊗ σ₂) = max(η_{χ²_κ}(N₁, σ₁), η_{χ²_κ}(N₂, σ₂))`. -/
theorem outputTracial_tensorization (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : 0 < d₁') (hd₂ : 1 ≤ d₂)
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hN₁_flat : N₁.applyMat σ₁ = maxMixedMat d₁')
    (hN₂ : (N₂.applyMat σ₂).PosDef) :
    etaChiSq M.toPetzMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
      (kronMat_posDef hσ₁ hσ₂)
      (by rw [channelTensor_applyMat_kron, hN₁_flat]; exact kronMat_posDef (maxMixedMat_posDef hd₁') hN₂) =
    max (etaChiSq M.toPetzMean N₁ σ₁ hσ₁ (by rw [hN₁_flat]; exact maxMixedMat_posDef hd₁'))
        (etaChiSq M.toPetzMean N₂ σ₂ hσ₂ hN₂) := by
  have hN₁ : (N₁.applyMat σ₁).PosDef := by rw [hN₁_flat]; exact maxMixedMat_posDef hd₁'
  have hN12 : ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)).PosDef := by
    rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂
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
  have hC₁_primal : ∀ X₁ : Matrix (Fin d₁) (Fin d₁) ℂ, X₁.IsHermitian → X₁.trace = 0 →
      petzPrimalNormSq M.toPetzMean (N₁.applyMat σ₁) hN₁ (N₁.applyMat X₁) ≤
        etaChiSq M.toPetzMean N₁ σ₁ hσ₁ hN₁ * petzPrimalNormSq M.toPetzMean σ₁ hσ₁ X₁ := by
    intro X₁ hX₁ htr
    by_cases hne : X₁ = 0
    · subst hne; simp [QuantumChannel.applyMat, petzPrimalNormSq, weightedMatrixForm]
    · exact (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ₁ hne)).mp
        (le_csSup (hbdd_any N₁ σ₁ hσ₁ hN₁) ⟨X₁, hX₁, htr, hne, rfl⟩)
  have hC₂_primal : ∀ X₂ : Matrix (Fin d₂) (Fin d₂) ℂ, X₂.IsHermitian → X₂.trace = 0 →
      petzPrimalNormSq M.toPetzMean (N₂.applyMat σ₂) hN₂ (N₂.applyMat X₂) ≤
        etaChiSq M.toPetzMean N₂ σ₂ hσ₂ hN₂ * petzPrimalNormSq M.toPetzMean σ₂ hσ₂ X₂ := by
    intro X₂ hX₂ htr
    by_cases hne : X₂ = 0
    · subst hne; simp [QuantumChannel.applyMat, petzPrimalNormSq, weightedMatrixForm]
    · exact (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean hσ₂ hne)).mp
        (le_csSup (hbdd_any N₂ σ₂ hσ₂ hN₂) ⟨X₂, hX₂, htr, hne, rfl⟩)
  have hC₁_dual_raw := (etaChiSq_le_iff_dual M.toPetzMean N₁ σ₁ hσ₁ hN₁
    (etaChiSq_nonneg M.toPetzMean N₁ σ₁ hσ₁ hN₁)).mp hC₁_primal
  have hC₁_dual : ∀ Y₁ : Matrix (Fin d₁') (Fin d₁') ℂ, Y₁.IsHermitian →
      (maxMixedMat d₁' * Y₁).trace = 0 →
      petzDualNormSq M.toPetzMean σ₁ hσ₁ (channelAdjoint N₁ Y₁) ≤
        etaChiSq M.toPetzMean N₁ σ₁ hσ₁ hN₁ *
          petzDualNormSq M.toPetzMean (maxMixedMat d₁') (maxMixedMat_posDef hd₁') Y₁ := by
    intro Y₁ hY₁ htr
    have h1 := hC₁_dual_raw Y₁ hY₁ (by rw [hN₁_flat]; exact htr)
    have hcongr : petzDualNormSq M.toPetzMean (N₁.applyMat σ₁) hN₁ Y₁ =
        petzDualNormSq M.toPetzMean (maxMixedMat d₁') (maxMixedMat_posDef hd₁') Y₁ := by
      congr 1
    rw [← hcongr]; exact h1
  have hC₂_dual := (etaChiSq_le_iff_dual M.toPetzMean N₂ σ₂ hσ₂ hN₂
    (etaChiSq_nonneg M.toPetzMean N₂ σ₂ hσ₂ hN₂)).mp hC₂_primal
  have hdual12 : ∀ Y : Matrix (Fin (d₁' * d₂')) (Fin (d₁' * d₂')) ℂ, Y.IsHermitian →
      ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂) * Y).trace = 0 →
      petzDualNormSq M.toPetzMean (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂)
        (channelAdjoint (channelTensor N₁ N₂) Y) ≤
      max (etaChiSq M.toPetzMean N₁ σ₁ hσ₁ hN₁) (etaChiSq M.toPetzMean N₂ σ₂ hσ₂ hN₂) *
        petzDualNormSq M.toPetzMean ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂)) hN12 Y :=
    outputTracial_tensorization_upper M hd₁' N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hσ₂_tr hN₁_flat hN₂ hC₁_dual hC₂_dual
  have hprimal12 := (etaChiSq_le_iff_dual M.toPetzMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
    (kronMat_posDef hσ₁ hσ₂) hN12
    (le_max_of_le_left (etaChiSq_nonneg M.toPetzMean N₁ σ₁ hσ₁ hN₁))).mpr hdual12
  refine le_antisymm ?_ (tensor_etaChiSq_lower M hd₁ hd₂ N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr hN₁ hN₂)
  refine Real.sSup_le ?_ (le_max_of_le_left (etaChiSq_nonneg M.toPetzMean N₁ _ hσ₁ hN₁))
  rintro r ⟨X, hX, htr, hne, rfl⟩
  exact (div_le_iff₀ (petzPrimalNormSq_pos_of_ne_zero M.toPetzMean (kronMat_posDef hσ₁ hσ₂) hne)).mpr
    (hprimal12 X hX htr)

/-! ### Factor-swap symmetry and Corollary 1 -/

/-- The swap permutation matrix `S_{d₁,d₂} : Fin (d₁ * d₂) × Fin (d₂ * d₁) → ℂ`
sending `(i, j) ↦ (j, i)`. -/
def swapMat (d₁ d₂ : ℕ) : Matrix (Fin (d₁ * d₂)) (Fin (d₂ * d₁)) ℂ :=
  Matrix.of fun p q =>
    if finProdFinEquiv.symm p = (finProdFinEquiv.symm q).swap then 1 else 0

theorem swapMat_conjTranspose_mul (d₁ d₂ : ℕ) :
    (swapMat d₁ d₂)ᴴ * swapMat d₁ d₂ = 1 := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapMat, Matrix.of_apply,
    Matrix.one_apply]
  let p₀ : Fin (d₁ * d₂) := finProdFinEquiv (finProdFinEquiv.symm q₁).swap
  rw [Finset.sum_eq_single p₀]
  · have hp₀ : finProdFinEquiv.symm p₀ = (finProdFinEquiv.symm q₁).swap :=
      Equiv.symm_apply_apply _ _
    simp only [hp₀, ↓reduceIte, star_one, one_mul]
    by_cases h : q₁ = q₂
    · subst h; simp
    · have hne : (finProdFinEquiv.symm q₁).swap ≠ (finProdFinEquiv.symm q₂).swap := by
        intro heq
        apply h
        have := congrArg Prod.swap heq
        simp only [Prod.swap_swap] at this
        exact finProdFinEquiv.symm.injective this
      simp only [h, hne, ↓reduceIte]
  · intro p _ hp
    have hne : finProdFinEquiv.symm p ≠ (finProdFinEquiv.symm q₁).swap := by
      intro heq
      apply hp
      exact finProdFinEquiv.symm.injective (by rw [heq]; exact (Equiv.symm_apply_apply _ _).symm)
    simp only [hne, ↓reduceIte, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapMat_mul_conjTranspose (d₁ d₂ : ℕ) :
    swapMat d₁ d₂ * (swapMat d₁ d₂)ᴴ = 1 := by
  have h1 : (swapMat d₁ d₂)ᴴ = swapMat d₂ d₁ := by
    ext q p
    simp only [Matrix.conjTranspose_apply, swapMat, Matrix.of_apply]
    have hiff : (finProdFinEquiv.symm p = (finProdFinEquiv.symm q).swap) ↔
        (finProdFinEquiv.symm q = (finProdFinEquiv.symm p).swap) := by
      constructor <;> intro h <;> rw [h, Prod.swap_swap]
    by_cases h : finProdFinEquiv.symm p = (finProdFinEquiv.symm q).swap
    · rw [ite_eq_left_iff.mpr (fun hc => absurd h hc),
          ite_eq_left_iff.mpr (fun hc => absurd (hiff.mp h) hc), star_one]
    · have h' : ¬ finProdFinEquiv.symm q = (finProdFinEquiv.symm p).swap := fun hc => h (hiff.mpr hc)
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc h),
          ite_eq_right_iff.mpr (fun hc => absurd hc h'), star_zero]
  calc swapMat d₁ d₂ * (swapMat d₁ d₂)ᴴ
      = (swapMat d₂ d₁)ᴴ * swapMat d₂ d₁ := by rw [← h1, Matrix.conjTranspose_conjTranspose]
    _ = 1 := swapMat_conjTranspose_mul d₂ d₁

theorem swapMat_kronMat {d₁ d₂ e₁ e₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin e₁) ℂ) (B : Matrix (Fin d₂) (Fin e₂) ℂ) :
    (swapMat d₁ d₂)ᴴ * kronMat A B * swapMat e₁ e₂ = kronMat B A := by
  ext p q
  obtain ⟨⟨p₂, p₁⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨q₂, q₁⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapMat, Matrix.of_apply,
    Equiv.symm_apply_apply, Prod.swap_prod_mk]
  rw [Finset.sum_eq_single (finProdFinEquiv (q₁, q₂))]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (finProdFinEquiv (p₁, p₂))]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, star_one, one_mul]
      rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv]; ring
    · intro x _ hx
      have hne : finProdFinEquiv.symm x ≠ (p₁, p₂) := fun h =>
        hx (finProdFinEquiv.symm.injective (by rw [h, Equiv.symm_apply_apply]))
      simp only [hne, ↓reduceIte, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    have hne : finProdFinEquiv.symm y ≠ (q₁, q₂) := fun h =>
      hy (finProdFinEquiv.symm.injective (by rw [h, Equiv.symm_apply_apply]))
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Swapping factors preserves `petzPrimalNormSq`. -/
private theorem petzPrimalNormSq_swap (M : PetzMean) {a b : ℕ}
    {ρ₁ : Matrix (Fin a) (Fin a) ℂ} {ρ₂ : Matrix (Fin b) (Fin b) ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (X : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) :
    petzPrimalNormSq M (kronMat ρ₂ ρ₁) (kronMat_posDef hρ₂ hρ₁)
      ((swapMat a b)ᴴ * X * swapMat a b) =
    petzPrimalNormSq M (kronMat ρ₁ ρ₂) (kronMat_posDef hρ₁ hρ₂) X := by
  let e : Fin (b * a) ≃ Fin (a * b) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin b) (Fin a)).trans finProdFinEquiv)
  have hS_apply : ∀ (A : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (p q : Fin (b * a)),
      ((swapMat a b)ᴴ * A * swapMat a b) p q = A (e p) (e q) := by
    intro A p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (e q)]
    · have hq : finProdFinEquiv.symm (e q) = (finProdFinEquiv.symm q).swap := by simp [e]
      simp only [hq, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e p)]
      · have hp : finProdFinEquiv.symm (e p) = (finProdFinEquiv.symm p).swap := by simp [e]
        simp only [hp, ↓reduceIte, star_one, one_mul]
      · intro x _ hx
        have hne : finProdFinEquiv.symm x ≠ (finProdFinEquiv.symm p).swap := by
          intro h; apply hx
          exact finProdFinEquiv.symm.injective (by rw [h]; simp [e])
        simp only [hne, ↓reduceIte, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      have hne : finProdFinEquiv.symm y ≠ (finProdFinEquiv.symm q).swap := by
        intro h; apply hy
        exact finProdFinEquiv.symm.injective (by rw [h]; simp [e])
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Sw := swapMat a b
  have hSw_l : Swᴴ * Sw = 1 := swapMat_conjTranspose_mul a b
  have hSw_r : Sw * Swᴴ = 1 := swapMat_mul_conjTranspose a b
  have hconj_mul : ∀ (A B : Matrix (Fin (a * b)) (Fin (a * b)) ℂ),
      (Swᴴ * A * Sw) * (Swᴴ * B * Sw) = Swᴴ * (A * B) * Sw := by
    intro A B
    rw [Matrix.mul_assoc (Swᴴ * A) Sw, Matrix.mul_assoc Swᴴ B Sw, ← Matrix.mul_assoc Sw Swᴴ,
      hSw_r, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Swᴴ A B]
  let U := hermEigUnitary (kronMat_posDef hρ₁ hρ₂).isHermitian
  let V : Matrix (Fin (b * a)) (Fin (b * a)) ℂ := Swᴴ * U * Sw
  have hV_conj : Vᴴ = Swᴴ * Uᴴ * Sw := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hV_l : Vᴴ * V = 1 := by
    rw [hV_conj, hconj_mul, hermEigUnitary_mul_self, Matrix.mul_one, hSw_l]
  have hV_r : V * Vᴴ = 1 := by
    rw [hV_conj, hconj_mul, hermEigUnitary_self_mul, Matrix.mul_one, hSw_l]
  let μ : Fin (b * a) → ℝ := fun p => (kronMat_posDef hρ₁ hρ₂).isHermitian.eigenvalues (e p)
  have hdiag : Vᴴ * kronMat ρ₂ ρ₁ * V = Matrix.diagonal (fun p => (μ p : ℂ)) := by
    have h1 : Vᴴ * kronMat ρ₂ ρ₁ * V = Swᴴ * (Uᴴ * kronMat ρ₁ ρ₂ * U) * Sw := by
      rw [hV_conj, ← swapMat_kronMat ρ₁ ρ₂, hconj_mul, hconj_mul]
    rw [h1, hermEigUnitary_diag]
    ext p q
    rw [hS_apply]
    simp only [Matrix.diagonal_apply, μ]
    by_cases h : p = q
    · subst h; simp
    · have he : e p ≠ e q := fun hc => h (e.injective hc)
      simp [h, he]
  rw [petzPrimalNormSq_of_unitary_diag M (kronMat_posDef hρ₂ hρ₁) hV_l hV_r μ hdiag (Swᴴ * X * Sw)]
  have harg : Vᴴ * (Swᴴ * X * Sw) * V = Swᴴ * (Uᴴ * X * U) * Sw := by
    rw [hV_conj, hconj_mul, hconj_mul]
  rw [harg]
  unfold petzPrimalNormSq weightedMatrixForm
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hS_apply]

/-- Swapping the two tensor factors preserves `etaChiSq`. -/
theorem swap_etaChiSq (M : PetzMean) {d₁ d₁' d₂ d₂' : ℕ}
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hN₁ : (N₁.applyMat σ₁).PosDef) (hN₂ : (N₂.applyMat σ₂).PosDef) :
    etaChiSq M (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
      (kronMat_posDef hσ₁ hσ₂)
      (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) =
    etaChiSq M (channelTensor N₂ N₁) (kronMat σ₂ σ₁)
      (kronMat_posDef hσ₂ hσ₁)
      (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₂ hN₁) := by
  let S := swapMat d₁ d₂
  let S' := swapMat d₁' d₂'
  have hS_l : Sᴴ * S = 1 := swapMat_conjTranspose_mul d₁ d₂
  have hS_r : S * Sᴴ = 1 := swapMat_mul_conjTranspose d₁ d₂
  have hS'_l : S'ᴴ * S' = 1 := swapMat_conjTranspose_mul d₁' d₂'
  have hS'_r : S' * S'ᴴ = 1 := swapMat_mul_conjTranspose d₁' d₂'
  have hswap_apply : ∀ X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ,
      S'ᴴ * (channelTensor N₁ N₂).applyMat X * S' =
        (channelTensor N₂ N₁).applyMat (Sᴴ * X * S) := by
    intro X
    rw [channelTensor_applyMat_eq, channelTensor_applyMat_eq]
    unfold tensorChannelApply
    rw [Matrix.mul_sum, Matrix.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hK := swapMat_kronMat (N₁.kraus a) (N₂.kraus b)
    have hKH : Sᴴ * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * S' =
        (kronMat (N₂.kraus b) (N₁.kraus a))ᴴ := by
      rw [← hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc S'ᴴ * (kronMat (N₁.kraus a) (N₂.kraus b) * X * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ) * S'
        = (S'ᴴ * kronMat (N₁.kraus a) (N₂.kraus b) * S) * (Sᴴ * X * S) *
            (Sᴴ * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * S') := by
            simp only [Matrix.mul_assoc]
            have h1 : S * (Sᴴ * (X * (S * (Sᴴ * ((kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * S'))))) =
                X * ((kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * S') := by
              rw [← Matrix.mul_assoc S Sᴴ, hS_r, Matrix.one_mul,
                  ← Matrix.mul_assoc S Sᴴ, hS_r, Matrix.one_mul]
            rw [h1]
      _ = kronMat (N₂.kraus b) (N₁.kraus a) * (Sᴴ * X * S) *
            (kronMat (N₂.kraus b) (N₁.kraus a))ᴴ := by rw [hK, hKH]
  have hnorm_in : ∀ X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ,
      petzPrimalNormSq M (kronMat σ₂ σ₁) (kronMat_posDef hσ₂ hσ₁) (Sᴴ * X * S) =
        petzPrimalNormSq M (kronMat σ₁ σ₂) (kronMat_posDef hσ₁ hσ₂) X :=
    fun X => petzPrimalNormSq_swap M hσ₁ hσ₂ X
  have hnorm_out : ∀ Y : Matrix (Fin (d₁' * d₂')) (Fin (d₁' * d₂')) ℂ,
      petzPrimalNormSq M ((channelTensor N₂ N₁).applyMat (kronMat σ₂ σ₁))
        (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₂ hN₁) (S'ᴴ * Y * S') =
      petzPrimalNormSq M ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂))
        (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) Y := by
    intro Y
    have h1 : petzPrimalNormSq M ((channelTensor N₂ N₁).applyMat (kronMat σ₂ σ₁))
        (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₂ hN₁) (S'ᴴ * Y * S') =
        petzPrimalNormSq M (kronMat (N₂.applyMat σ₂) (N₁.applyMat σ₁))
          (kronMat_posDef hN₂ hN₁) (S'ᴴ * Y * S') := by
      congr 1; exact channelTensor_applyMat_kron N₂ N₁ σ₂ σ₁
    have h2 : petzPrimalNormSq M ((channelTensor N₁ N₂).applyMat (kronMat σ₁ σ₂))
        (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂) Y =
        petzPrimalNormSq M (kronMat (N₁.applyMat σ₁) (N₂.applyMat σ₂))
          (kronMat_posDef hN₁ hN₂) Y := by
      congr 1; exact channelTensor_applyMat_kron N₁ N₂ σ₁ σ₂
    rw [h1, h2]
    exact petzPrimalNormSq_swap M hN₁ hN₂ Y
  unfold etaChiSq
  congr 1
  ext r
  constructor
  · rintro ⟨X, hX, htr, hne, rfl⟩
    refine ⟨Sᴴ * X * S, ?_, ?_, ?_, ?_⟩
    · change (Sᴴ * X * S)ᴴ = Sᴴ * X * S
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hX.eq, Matrix.mul_assoc]
    · calc (Sᴴ * X * S).trace = (S * (Sᴴ * X)).trace := Matrix.trace_mul_comm _ S
        _ = ((S * Sᴴ) * X).trace := by rw [Matrix.mul_assoc]
        _ = X.trace := by rw [hS_r, Matrix.one_mul]
        _ = 0 := htr
    · intro h0
      apply hne
      calc X = (S * Sᴴ) * X * (S * Sᴴ) := by rw [hS_r, Matrix.one_mul, Matrix.mul_one]
        _ = S * (Sᴴ * X * S) * Sᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    · rw [← hswap_apply, hnorm_out, hnorm_in]
  · rintro ⟨Y, hY, htr, hne, rfl⟩
    let X := S * Y * Sᴴ
    have hYX : Sᴴ * X * S = Y := by
      dsimp [X]
      calc Sᴴ * (S * Y * Sᴴ) * S = (Sᴴ * S) * Y * (Sᴴ * S) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [hS_l, Matrix.one_mul, Matrix.mul_one]
    refine ⟨X, ?_, ?_, ?_, ?_⟩
    · change (S * Y * Sᴴ)ᴴ = S * Y * Sᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hY.eq, Matrix.mul_assoc]
    · calc (S * Y * Sᴴ).trace = (Sᴴ * (S * Y)).trace := Matrix.trace_mul_comm _ Sᴴ
        _ = ((Sᴴ * S) * Y).trace := by rw [Matrix.mul_assoc]
        _ = Y.trace := by rw [hS_l, Matrix.one_mul]
        _ = 0 := htr
    · intro h0
      apply hne
      rw [← hYX, h0, Matrix.mul_zero, Matrix.zero_mul]
    · rw [← hnorm_out ((channelTensor N₁ N₂).applyMat X), hswap_apply, hYX, ← hnorm_in X, hYX]

/-- **Corollary 1 (Non-flatness is necessary for strict tensorization violation)**:
If `η_{χ²_κ}(N₁ ⊗ N₂, σ₁ ⊗ σ₂) > max(η_{χ²_κ}(N₁, σ₁), η_{χ²_κ}(N₂, σ₂))`, then
none of the four states `σ₁, σ₂, N₁(σ₁), N₂(σ₂)` is maximally mixed. -/
theorem nonflat_necessary_for_violation (M : PetzMonotoneMean) {d₁ d₁' d₂ d₂' : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : 0 < d₁') (hd₂ : 1 ≤ d₂) (hd₂' : 0 < d₂')
    (N₁ : QuantumChannel d₁ d₁') (N₂ : QuantumChannel d₂ d₂')
    (σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_tr : σ₁.trace = 1) (hσ₂_tr : σ₂.trace = 1)
    (hN₁ : (N₁.applyMat σ₁).PosDef) (hN₂ : (N₂.applyMat σ₂).PosDef)
    (hviol : max (etaChiSq M.toPetzMean N₁ σ₁ hσ₁ hN₁) (etaChiSq M.toPetzMean N₂ σ₂ hσ₂ hN₂) <
      etaChiSq M.toPetzMean (channelTensor N₁ N₂) (kronMat σ₁ σ₂)
        (kronMat_posDef hσ₁ hσ₂)
        (by rw [channelTensor_applyMat_kron]; exact kronMat_posDef hN₁ hN₂)) :
    σ₁ ≠ maxMixedMat d₁ ∧ σ₂ ≠ maxMixedMat d₂ ∧
    N₁.applyMat σ₁ ≠ maxMixedMat d₁' ∧ N₂.applyMat σ₂ ≠ maxMixedMat d₂' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1
    subst h1
    have heq := halfTracial_tensorization M hd₁ hd₂ N₁ N₂ σ₂ hσ₂ hσ₂_tr hN₁ hN₂
    linarith
  · intro h2
    subst h2
    have hsw := swap_etaChiSq M.toPetzMean N₁ N₂ σ₁ (maxMixedMat d₂) hσ₁ hσ₂ hN₁ hN₂
    have heq := halfTracial_tensorization M hd₂ hd₁ N₂ N₁ σ₁ hσ₁ hσ₁_tr hN₂ hN₁
    rw [max_comm] at heq
    linarith
  · intro h3
    have heq := outputTracial_tensorization M hd₁ hd₁' hd₂ N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁_tr hσ₂_tr h3 hN₂
    linarith
  · intro h4
    have hsw := swap_etaChiSq M.toPetzMean N₁ N₂ σ₁ σ₂ hσ₁ hσ₂ hN₁ hN₂
    have heq := outputTracial_tensorization M hd₂ hd₂' hd₁ N₂ N₁ σ₂ σ₁ hσ₂ hσ₁ hσ₂_tr hσ₁_tr h4 hN₁
    rw [max_comm] at heq
    linarith

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
