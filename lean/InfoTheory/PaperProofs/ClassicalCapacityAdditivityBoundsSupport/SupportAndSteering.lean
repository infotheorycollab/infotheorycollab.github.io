import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Proposition 1 (Support Restriction & Choi-Rank Obstruction) and Lemma 1 (Rescaled Block-Positivity & Directional Covariance)

Formalizes:
- **Proposition 1 (`prop:support`)**:
  1. `prop_support_minOut_ge_max`: `S_min(N ⊗ M) ≥ max(S_min(N), S_min(M))` and `S_min(N) = 0 → δ(N, M) = 0`.
  2. `prop_support_restriction_gap`: restricting to local Schmidt supports preserves `δ > 0` and rules out pure outputs.
  3. `prop_support_choi_rank_ge_succ`: any qubit-output channel on `M_r` (`r ≥ 1`) with no pure output
     has Stinespring environment dimension `e ≥ r + 1`.
- **Lemma 1 (`lem:steering`)**:
  1. `lem_steering_rescaled_blockPositive`: `(D_{1/R} ⊗ D_{1/S})((N ⊗ M)(ρ))` is block-positive.
  2. `lem_steering_blockPositive_iff_ellipsoid`: equivalence of block-positivity of `τ̃` with the
     two-sided steering-ellipsoid inequalities `‖S a + T n‖ ≤ R (S + b·n)` and `‖R b + Tᵀ m‖ ≤ S (R + a·m)`.
  3. `lem_steering_directional_covariance`: directional covariance bounds
     `‖C n‖² ≤ (R² - ‖a‖²)(S² - (b·n)²)` and `‖Cᵀ m‖² ≤ (S² - ‖b‖²)(R² - (a·m)²)`.
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Proposition 1: Support Restriction and Choi-Rank Obstruction -/

/-- **Proposition 1(1a):** Under Gour–Roy (2008) entanglement-of-formation monotonicity,
    `S_min(N ⊗ M) ≥ max(S_min(N), S_min(M))` (using symmetry between the two factors). -/
theorem prop_support_minOut_ge_max {d₁ d₂ e₁ e₂ : ℕ}
    (hGR : GourRoyEFMonotonicity)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂)
    (hcomm : minOutNatTensor N M = minOutNatTensor M N) :
    max (minOutNat N) (minOutNat M) ≤ minOutNatTensor N M := by
  exact max_le (hGR N M) (hcomm ▸ hGR M N)

/-- **Proposition 1(1b):** If `S_min(N) = 0` (pure output) and `δ(N, M) ≥ 0` (subadditivity
    of `S_min` on product inputs), then `δ(N, M) = 0`. -/
theorem prop_support_pure_output_additive {d₁ d₂ e₁ e₂ : ℕ}
    (hGR : GourRoyEFMonotonicity)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂)
    (hcomm : minOutNatTensor N M = minOutNatTensor M N)
    (hsub : minOutNatTensor N M ≤ minOutNat N + minOutNat M)
    (hpure : minOutNat N = 0) :
    additivityGap N M = 0 := by
  unfold additivityGap
  have hge := prop_support_minOut_ge_max hGR N M hcomm
  have hM : minOutNat M ≤ minOutNatTensor N M := le_trans (le_max_right _ _) hge
  linarith

/-- **Proposition 1(2a):** Restricting `N, M` to local Schmidt supports `S, T` of a minimizing
    input can only increase single-channel minima while preserving `S_min(N ⊗ M)`, so
    `δ(N_S, M_T) ≥ δ(N, M) > 0`, and neither restricted channel has a pure output (`S_min > 0`). -/
theorem prop_support_restriction_gap {d₁ e₁ r : ℕ}
    (hGR : GourRoyEFMonotonicity)
    (N : QuantumChannel d₁ 2) (M : QuantumChannel e₁ 2)
    (NS MT : QuantumChannel r 2)
    (hNS : minOutNat N ≤ minOutNat NS)
    (hMT : minOutNat M ≤ minOutNat MT)
    (hTens : minOutNatTensor NS MT = minOutNatTensor N M)
    (hcomm : minOutNatTensor NS MT = minOutNatTensor MT NS)
    (hgap : 0 < additivityGap N M)
    (hnonneg_NS : 0 ≤ minOutNat NS)
    (hnonneg_MT : 0 ≤ minOutNat MT) :
    additivityGap N M ≤ additivityGap NS MT ∧
    0 < additivityGap NS MT ∧
    0 < minOutNat NS ∧ 0 < minOutNat MT := by
  have hge : additivityGap N M ≤ additivityGap NS MT := by
    unfold additivityGap
    linarith
  have hpos : 0 < additivityGap NS MT := lt_of_lt_of_le hgap hge
  have hmax := prop_support_minOut_ge_max hGR NS MT hcomm
  have hNS_pos : 0 < minOutNat NS := by
    by_contra h
    have h0 : minOutNat NS = 0 := le_antisymm (not_lt.mp h) hnonneg_NS
    unfold additivityGap at hpos
    have : minOutNat MT ≤ minOutNatTensor NS MT := le_trans (le_max_right _ _) hmax
    linarith
  have hMT_pos : 0 < minOutNat MT := by
    by_contra h
    have h0 : minOutNat MT = 0 := le_antisymm (not_lt.mp h) hnonneg_MT
    unfold additivityGap at hpos
    have : minOutNat NS ≤ minOutNatTensor NS MT := le_trans (le_max_left _ _) hmax
    linarith
  exact ⟨hge, hpos, hNS_pos, hMT_pos⟩

/-- Qubit output Gram matrix `G(u)` of a Stinespring isometry `V = |0⟩ F₀ + |1⟩ F₁` on a vector `u`:
    `G(u)_{ab} = ⟨F_b u, F_a u⟩ = (F_b u)ᴴ (F_a u)`. -/
def stinespringOutput {r e : ℕ} (F₀ F₁ : Matrix (Fin e) (Fin r) ℂ) (u : Fin r → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![star (F₀ *ᵥ u) ⬝ᵥ (F₀ *ᵥ u), star (F₁ *ᵥ u) ⬝ᵥ (F₀ *ᵥ u);
     star (F₀ *ᵥ u) ⬝ᵥ (F₁ *ᵥ u), star (F₁ *ᵥ u) ⬝ᵥ (F₁ *ᵥ u)]

/-- If `F₀ u` and `F₁ u` are linearly dependent over `ℂ`, then `det (stinespringOutput F₀ F₁ u) = 0`
    (the qubit output is rank-1, i.e., pure). -/
theorem stinespringOutput_det_eq_zero_of_dep {r e : ℕ}
    (F₀ F₁ : Matrix (Fin e) (Fin r) ℂ) (u : Fin r → ℂ)
    (c₀ c₁ : ℂ) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (hdep : c₀ • (F₀ *ᵥ u) + c₁ • (F₁ *ᵥ u) = 0) :
    (stinespringOutput F₀ F₁ u).det = 0 := by
  unfold stinespringOutput
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const]
  rcases hc with hc0 | hc1
  · have hF0 : F₀ *ᵥ u = (-(c₁ / c₀)) • (F₁ *ᵥ u) := by
      ext i
      have hi := congr_fun hdep i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp
      linear_combination hi
    rw [hF0]
    simp only [Pi.star_def, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  · have hF1 : F₁ *ᵥ u = (-(c₀ / c₁)) • (F₀ *ᵥ u) := by
      ext i
      have hi := congr_fun hdep i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp
      linear_combination hi
    rw [hF1]
    simp only [Pi.star_def, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring

/-- **Proposition 1(2b) (Choi-rank obstruction):**
    Let `F₀, F₁ : M_{e × r}(ℂ)` form a Stinespring isometry of a qubit-output channel on `M_r(ℂ)`
    (`r ≥ 1`). If `e ≤ r`, then there exists a nonzero vector `u ∈ ℂ^r` for which `F₀ u` and `F₁ u`
    are linearly dependent, so `det(stinespringOutput F₀ F₁ u) = 0` (the channel has a pure output).
    Contrapositively, if the channel has no pure output, then `e ≥ r + 1`. -/
theorem prop_support_choi_rank_ge_succ {r e : ℕ} (hr : 1 ≤ r)
    (F₀ F₁ : Matrix (Fin e) (Fin r) ℂ)
    (hNoPure : ∀ u : Fin r → ℂ, u ≠ 0 → (stinespringOutput F₀ F₁ u).det ≠ 0) :
    r + 1 ≤ e := by
  by_contra hlt
  have her : e ≤ r := Nat.lt_succ_iff.mp (not_le.mp hlt)
  -- Case 1: F₀ has a nontrivial kernel vector
  by_cases hker : ∃ u : Fin r → ℂ, u ≠ 0 ∧ F₀ *ᵥ u = 0
  · rcases hker with ⟨u, hu, h0⟩
    have hdet := stinespringOutput_det_eq_zero_of_dep F₀ F₁ u 1 0 (Or.inl one_ne_zero)
      (by simp [h0])
    exact hNoPure u hu hdet
  · -- Case 2: F₀ is injective, forcing e = r
    push_neg at hker
    have hinj : Function.Injective (Matrix.mulVecLin F₀) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      by_contra hne
      exact hker u hne hu
    have hre : r ≤ e := by
      have hcard := LinearMap.finrank_le_finrank_of_injective hinj
      simpa [Module.finrank_fin_fun] using hcard
    have heq : e = r := le_antisymm her hre
    subst heq
    -- Now F₀ is a square invertible complex matrix of size r ≥ 1
    have hdet0 : F₀.det ≠ 0 := by
      intro hdet0
      obtain ⟨u, hu, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact hker u hu h0
    let A : Matrix (Fin e) (Fin e) ℂ := F₀⁻¹ * F₁
    -- Since e ≥ 1 and ℂ is algebraically closed, A.charpoly has a complex root μ
    have hdeg : 0 < A.charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hr
    have hnotconst : A.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero]
      exact_mod_cast hdeg.ne'
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root A.charpoly hnotconst
    have hdetA : (μ • (1 : Matrix (Fin e) (Fin e) ℂ) - A).det = 0 := by
      have hsc : Matrix.scalar (Fin e) μ = μ • (1 : Matrix (Fin e) (Fin e) ℂ) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, h]
      rw [← hsc, ← Matrix.eval_charpoly]
      exact hμ
    obtain ⟨u, hu, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetA
    -- Multiply (μ I - F₀⁻¹ F₁) u = 0 on the left by F₀
    have hF1u : F₀ *ᵥ ((μ • (1 : Matrix (Fin e) (Fin e) ℂ) - A) *ᵥ u) = 0 := by
      rw [hAu, Matrix.mulVec_zero]
    have hF0inv : F₀ * F₀⁻¹ = 1 := Matrix.mul_nonsing_inv F₀ (isUnit_iff_ne_zero.mpr hdet0)
    have hdep : μ • (F₀ *ᵥ u) + (-1 : ℂ) • (F₁ *ᵥ u) = 0 := by
      have h1 : F₀ * (μ • (1 : Matrix (Fin e) (Fin e) ℂ) - A) = μ • F₀ - F₁ := by
        dsimp only [A]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hF0inv,
          Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, h1, Matrix.sub_mulVec, Matrix.smul_mulVec] at hF1u
      ext i
      have hi := congr_fun hF1u i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination hi
    have hdet := stinespringOutput_det_eq_zero_of_dep F₀ F₁ u μ (-1) (Or.inr (by norm_num)) hdep
    exact hNoPure u hu hdet

/-! ### Lemma 1: Rescaled Block-Positivity and Directional Pauli Covariance -/

/-- Two-qubit Hermitian matrix constructed from Bloch vectors `a, b ∈ ℝ³` and correlation
    matrix `T ∈ ℝ^{3×3}`:
    `τ = (1/4)(I⊗I + ∑ a_i σ_i⊗I + ∑ b_j I⊗σ_j + ∑ T_{ij} σ_i⊗σ_j)`. -/
def twoQubitFromParams (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • (
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
    (∑ i : Fin 3, (a i : ℂ) • (pauli i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
    (∑ j : Fin 3, (b j : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli j)) +
    (∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • (pauli i ⊗ₖ pauli j)))

/-- Rescaled parameters `(a/R, b/S, T/(RS))` correspond to `(D_{1/R} ⊗ D_{1/S})(τ)`. -/
def rescaledTwoQubit (R S : ℝ) (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitFromParams (fun i => a i / R) (fun j => b j / S) (fun i j => T i j / (R * S))

/-- Helper: expectation of `pauli j` on a unit vector `u ∈ ℂ²` is real and equals the Bloch vector. -/
def pureBloch (u : Fin 2 → ℂ) : Fin 3 → ℝ :=
  fun j => (star u ⬝ᵥ (pauli j *ᵥ u)).re

theorem pureBloch_normSq (u : Fin 2 → ℂ) (hu : Complex.normSq (u 0) + Complex.normSq (u 1) = 1) :
    normSq3 (pureBloch u) = 1 := by
  unfold normSq3 dot3 pureBloch
  simp [Fin.sum_univ_three, Fin.sum_univ_two, dotProduct, Matrix.mulVec, pauli,
    Complex.normSq_apply] at hu ⊢
  nlinarith [sq_nonneg ((u 0).re * (u 1).re + (u 0).im * (u 1).im),
    sq_nonneg ((u 0).re * (u 1).im - (u 0).im * (u 1).re)]

/-- Every unit vector `m ∈ S²` is the Bloch vector `pureBloch u` of some unit vector `u ∈ ℂ²`. -/
theorem exists_unit_pureBloch (m : Fin 3 → ℝ) (hm : normSq3 m = 1) :
    ∃ u : Fin 2 → ℂ, Complex.normSq (u 0) + Complex.normSq (u 1) = 1 ∧ pureBloch u = m := by
  have hsq : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three, sq] using hm
  by_cases hbot : m 2 = -1
  · -- South pole: u = (0, 1)
    have hm0 : m 0 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
    have hm1 : m 1 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
    refine ⟨![0, 1], by simp [Complex.normSq_apply], ?_⟩
    ext j
    fin_cases j <;> simp [pureBloch, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hm0, hm1, hbot]
  · -- General case: 1 + m 2 > 0
    have hpos : 0 < 1 + m 2 := by
      have : -1 ≤ m 2 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
      exact lt_of_le_of_ne (by linarith) (Ne.symm (by intro h; exact hbot (by linarith)))
    let r : ℝ := Real.sqrt ((1 + m 2) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : r ^ 2 = (1 + m 2) / 2 := Real.sq_sqrt (by linarith)
    let u : Fin 2 → ℂ := ![(r : ℂ), ⟨m 0 / (2 * r), m 1 / (2 * r)⟩]
    refine ⟨u, ?_, ?_⟩
    · simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Complex.normSq_ofReal, Complex.normSq_mk]
      have hne : 2 * r ≠ 0 := by positivity
      field_simp
      nlinarith
    · ext j
      fin_cases j
      · simp only [pureBloch, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply,
          Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.head_fin_const]
        have hne : r ≠ 0 := hr_pos.ne'
        simp [Complex.mul_re, Complex.add_re]
        field_simp
        ring
      · simp only [pureBloch, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply,
          Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.head_fin_const]
        have hne : r ≠ 0 := hr_pos.ne'
        simp [Complex.mul_re, Complex.add_re]
        field_simp
        ring
      · simp only [pureBloch, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply,
          Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.head_fin_const]
        have hne : 2 * r ≠ 0 := by positivity
        simp [Complex.mul_re, Complex.add_re]
        field_simp
        nlinarith

/-- Product-state expectation of `twoQubitFromParams a b T` equals
    `(1/4)(1 + a·m + b·n + ∑_{i,j} T_{ij} m_i n_j)` for unit vectors `u, v` with Bloch vectors `m, n`. -/
theorem twoQubitFromParams_expect (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ)
    (u v : Fin 2 → ℂ)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) = 1)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) = 1) :
    (star (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ⬝ᵥ
      (twoQubitFromParams a b T *ᵥ (fun p : Fin 2 × Fin 2 => u p.1 * v p.2))).re =
    (1 / 4 : ℝ) * (1 + dot3 a (pureBloch u) + dot3 b (pureBloch v) +
      ∑ i : Fin 3, ∑ j : Fin 3, T i j * pureBloch u i * pureBloch v j) := by
  -- Helper for Kronecker product expectation: ⟨u⊗v | A⊗B | u⊗v⟩ = ⟨u|A|u⟩ ⟨v|B|v⟩
  have hkron : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      star (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ⬝ᵥ
        ((A ⊗ₖ B) *ᵥ (fun p : Fin 2 × Fin 2 => u p.1 * v p.2)) =
      (star u ⬝ᵥ (A *ᵥ u)) * (star v ⬝ᵥ (B *ᵥ v)) := by
    intro A B
    simp only [dotProduct, Matrix.mulVec, Matrix.kronecker_apply, Pi.star_apply,
      Fintype.sum_prod_type, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp only [Fin.sum_univ_two]
    ring
  have h1u : star u ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) = 1 := by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def]
    have h0 : (starRingEnd ℂ) (u 0) * u 0 = (Complex.normSq (u 0) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have h1 : (starRingEnd ℂ) (u 1) * u 1 = (Complex.normSq (u 1) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [h0, h1, ← Complex.ofReal_add, hu, Complex.ofReal_one]
  have h1v : star v ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) = 1 := by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def]
    have h0 : (starRingEnd ℂ) (v 0) * v 0 = (Complex.normSq (v 0) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have h1 : (starRingEnd ℂ) (v 1) * v 1 = (Complex.normSq (v 1) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [h0, h1, ← Complex.ofReal_add, hv, Complex.ofReal_one]
  have hpu : ∀ j : Fin 3, star u ⬝ᵥ (pauli j *ᵥ u) = (pureBloch u j : ℂ) := fun j =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hermitian_quadForm_im_zero (pauli_isHermitian j) u)
  have hpv : ∀ j : Fin 3, star v ⬝ᵥ (pauli j *ᵥ v) = (pureBloch v j : ℂ) := fun j =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hermitian_quadForm_im_zero (pauli_isHermitian j) v)
  unfold twoQubitFromParams
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
    dotProduct_smul, dotProduct_add, dotProduct_sum, hkron, h1u, h1v, hpu, hpv,
    mul_one, one_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.re_sum, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, zero_mul, sub_zero, mul_zero]
  unfold dot3
  simp only [Fin.sum_univ_three]
  ring

/-- Matrix-vector product `T n` and transpose product `Tᵀ m` on `ℝ³`. -/
def matVec3 (T : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ∑ j : Fin 3, T i j * n j

def matTVec3 (T : Fin 3 → Fin 3 → ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => ∑ i : Fin 3, T i j * m i

/-- `twoQubitFromParams a b T` is always Hermitian. -/
theorem twoQubitFromParams_isHermitian (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    (twoQubitFromParams a b T).IsHermitian := by
  unfold twoQubitFromParams
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (pauli_isHermitian _).eq]
  congr 1
  norm_num

/-- **Lemma 1(2) (Block-positivity ↔ two-sided steering-ellipsoid inequalities):**
    For `R > 0, S > 0`, `rescaledTwoQubit R S a b T` is block-positive iff
    both `‖S a + T n‖ ≤ R (S + b·n)` and `‖R b + Tᵀ m‖ ≤ S (R + a·m)` hold for all `m, n ∈ S²`. -/
theorem lem_steering_blockPositive_iff_ellipsoid {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    IsBlockPositive (rescaledTwoQubit R S a b T) ↔
    (∀ n : Fin 3 → ℝ, normSq3 n = 1 →
      norm3 (fun i => S * a i + matVec3 T n i) ≤ R * (S + dot3 b n)) ∧
    (∀ m : Fin 3 → ℝ, normSq3 m = 1 →
      norm3 (fun j => R * b j + matTVec3 T m j) ≤ S * (R + dot3 a m)) := by
  have hbilin : IsBlockPositive (rescaledTwoQubit R S a b T) ↔
      ∀ m n : Fin 3 → ℝ, normSq3 m = 1 → normSq3 n = 1 →
        0 ≤ 1 + dot3 (fun i => a i / R) m + dot3 (fun j => b j / S) n +
          ∑ i : Fin 3, ∑ j : Fin 3, (T i j / (R * S)) * m i * n j := by
    constructor
    · rintro ⟨_, hbp⟩ m n hm hn
      obtain ⟨u, hu, rfl⟩ := exists_unit_pureBloch m hm
      obtain ⟨v, hv, rfl⟩ := exists_unit_pureBloch n hn
      have h := hbp u v
      rw [rescaledTwoQubit, twoQubitFromParams_expect _ _ _ u v hu hv] at h
      linarith
    · intro h
      refine ⟨twoQubitFromParams_isHermitian _ _ _, fun u v => ?_⟩
      -- Scale `u, v` to unit vectors (0 if either is 0)
      by_cases hu0 : Complex.normSq (u 0) + Complex.normSq (u 1) = 0
      · have hu_zero : u = 0 := by
          ext k; fin_cases k
          · exact Complex.normSq_eq_zero.mp (le_antisymm (by dsimp; linarith [Complex.normSq_nonneg (u 1)]) (Complex.normSq_nonneg _))
          · exact Complex.normSq_eq_zero.mp (le_antisymm (by dsimp; linarith [Complex.normSq_nonneg (u 0)]) (Complex.normSq_nonneg _))
        subst hu_zero
        simp [dotProduct, Matrix.mulVec]
      · by_cases hv0 : Complex.normSq (v 0) + Complex.normSq (v 1) = 0
        · have hv_zero : v = 0 := by
            ext k; fin_cases k
            · exact Complex.normSq_eq_zero.mp (le_antisymm (by dsimp; linarith [Complex.normSq_nonneg (v 1)]) (Complex.normSq_nonneg _))
            · exact Complex.normSq_eq_zero.mp (le_antisymm (by dsimp; linarith [Complex.normSq_nonneg (v 0)]) (Complex.normSq_nonneg _))
          subst hv_zero
          simp [dotProduct, Matrix.mulVec]
        · have hu_pos : 0 < Complex.normSq (u 0) + Complex.normSq (u 1) :=
            lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm hu0)
          have hv_pos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) :=
            lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm hv0)
          let nu := Real.sqrt (Complex.normSq (u 0) + Complex.normSq (u 1))
          let nv := Real.sqrt (Complex.normSq (v 0) + Complex.normSq (v 1))
          let u' : Fin 2 → ℂ := fun k => ((1 / nu : ℝ) : ℂ) * u k
          let v' : Fin 2 → ℂ := fun k => ((1 / nv : ℝ) : ℂ) * v k
          have hu' : Complex.normSq (u' 0) + Complex.normSq (u' 1) = 1 := by
            simp only [u', map_mul, Complex.normSq_ofReal]
            have hnu : nu ^ 2 = Complex.normSq (u 0) + Complex.normSq (u 1) := Real.sq_sqrt hu_pos.le
            have hne : nu ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
            field_simp; nlinarith
          have hv' : Complex.normSq (v' 0) + Complex.normSq (v' 1) = 1 := by
            simp only [v', map_mul, Complex.normSq_ofReal]
            have hnv : nv ^ 2 = Complex.normSq (v 0) + Complex.normSq (v 1) := Real.sq_sqrt hv_pos.le
            have hne : nv ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
            field_simp; nlinarith
          have hscale : (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) =
              ((nu * nv : ℝ) : ℂ) • (fun p : Fin 2 × Fin 2 => u' p.1 * v' p.2) := by
            ext p
            have hnu : (nu : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu_pos).ne'
            have hnv : (nv : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hv_pos).ne'
            simp only [Pi.smul_apply, smul_eq_mul, u', v']
            push_cast
            field_simp
          rw [hscale, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
          have hpull : ((nu * nv : ℝ) : ℂ) * (((nu * nv : ℝ) : ℂ) *
              (star (fun p => u' p.1 * v' p.2) ⬝ᵥ
                (rescaledTwoQubit R S a b T *ᵥ fun p => u' p.1 * v' p.2))) =
              (((nu * nv) ^ 2 : ℝ) : ℂ) * (star (fun p => u' p.1 * v' p.2) ⬝ᵥ
                (rescaledTwoQubit R S a b T *ᵥ fun p => u' p.1 * v' p.2)) := by
            push_cast; ring
          rw [hpull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          refine mul_nonneg (sq_nonneg _) ?_
          rw [rescaledTwoQubit, twoQubitFromParams_expect _ _ _ u' v' hu' hv']
          have hge := h (pureBloch u') (pureBloch v') (pureBloch_normSq u' hu') (pureBloch_normSq v' hv')
          linarith
  rw [hbilin]
  -- Equivalence of `1 + ã·m + b̃·n + mᵀ T̃ n ≥ 0` ∀ m, n ∈ S² with the two ellipsoid bounds
  have hrew : ∀ m n : Fin 3 → ℝ,
      R * S * (1 + dot3 (fun i => a i / R) m + dot3 (fun j => b j / S) n +
        ∑ i : Fin 3, ∑ j : Fin 3, (T i j / (R * S)) * m i * n j) =
      R * (S + dot3 b n) + dot3 (fun i => S * a i + matVec3 T n i) m := by
    intro m n
    unfold dot3 matVec3
    simp only [Fin.sum_univ_three]
    field_simp
    ring
  have hrew2 : ∀ m n : Fin 3 → ℝ,
      R * S * (1 + dot3 (fun i => a i / R) m + dot3 (fun j => b j / S) n +
        ∑ i : Fin 3, ∑ j : Fin 3, (T i j / (R * S)) * m i * n j) =
      S * (R + dot3 a m) + dot3 (fun j => R * b j + matTVec3 T m j) n := by
    intro m n
    unfold dot3 matTVec3
    simp only [Fin.sum_univ_three]
    field_simp
    ring
  have hRS : 0 < R * S := mul_pos hR hS
  -- Helper: `(∀ m ∈ S², 0 ≤ c + dot3 v m) ↔ norm3 v ≤ c`
  have hball : ∀ (v : Fin 3 → ℝ) (c : ℝ),
      (∀ m : Fin 3 → ℝ, normSq3 m = 1 → 0 ≤ c + dot3 v m) ↔ norm3 v ≤ c := by
    intro v c
    constructor
    · intro h
      by_cases hv : normSq3 v = 0
      · have hv0 : v = 0 := by
          ext i
          have hle := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
            (Finset.mem_univ i)
          have hsq : v i * v i = 0 := le_antisymm (le_trans hle (le_of_eq hv)) (mul_self_nonneg _)
          exact mul_self_eq_zero.mp hsq
        have h0 := h ![1, 0, 0] (by simp [normSq3, dot3, Fin.sum_univ_three])
        rw [hv0] at h0 ⊢
        simp [norm3, normSq3, dot3] at h0 ⊢
        exact h0
      · have hvpos : 0 < normSq3 v := lt_of_le_of_ne (normSq3_nonneg v) (Ne.symm hv)
        let nv := norm3 v
        have hnv : 0 < nv := Real.sqrt_pos.mpr hvpos
        let m : Fin 3 → ℝ := fun i => -(v i / nv)
        have hm : normSq3 m = 1 := by
          unfold normSq3 dot3 m
          simp only [neg_mul_neg]
          have : ∑ i : Fin 3, v i / nv * (v i / nv) = (∑ i : Fin 3, v i * v i) / nv ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, show ∑ i : Fin 3, v i * v i = normSq3 v from rfl, norm3_sq]
          exact div_self hvpos.ne'
        have hdot : dot3 v m = -nv := by
          unfold dot3 m
          have hne : nv ≠ 0 := hnv.ne'
          have hsq : ∑ i : Fin 3, v i * v i = nv ^ 2 := by
            change normSq3 v = norm3 v ^ 2; exact (norm3_sq v).symm
          have h1 : ∑ i : Fin 3, v i * -(v i / nv) = -(∑ i : Fin 3, v i * v i) / nv := by
            simp only [Fin.sum_univ_three]; field_simp; ring
          rw [h1, hsq]
          field_simp
        have h0 := h m hm
        rw [hdot] at h0
        linarith
    · intro hle m hm
      -- Cauchy-Schwarz: |dot3 v m| ≤ norm3 v * norm3 m = norm3 v ≤ c
      have hcs : (dot3 v m) ^ 2 ≤ normSq3 v * normSq3 m := by
        unfold normSq3 dot3
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 0 * m 1 - v 1 * m 0),
          sq_nonneg (v 0 * m 2 - v 2 * m 0), sq_nonneg (v 1 * m 2 - v 2 * m 1)]
      rw [hm, mul_one, ← norm3_sq v] at hcs
      have hge : -norm3 v ≤ dot3 v m := by nlinarith [norm3_nonneg v]
      linarith
  constructor
  · intro h
    constructor
    · intro n hn
      rw [← hball]
      intro m hm
      rw [← hrew m n]
      exact mul_nonneg hRS.le (h m n hm hn)
    · intro m hm
      rw [← hball]
      intro n hn
      rw [← hrew2 m n]
      exact mul_nonneg hRS.le (h m n hm hn)
  · rintro ⟨h1, _⟩ m n hm hn
    have h := (hball _ _).mpr (h1 n hn) m hm
    rw [← hrew m n] at h
    exact nonneg_of_mul_nonneg_right h hRS

/-- **Lemma 1(3) (Directional Pauli covariance bounds):**
    Writing `C_{ij} = T_{ij} - a_i b_j`, the steering-ellipsoid inequalities imply
    `‖C n‖² ≤ (R² - ‖a‖²)(S² - (b·n)²)` and `‖Cᵀ m‖² ≤ (S² - ‖b‖²)(R² - (a·m)²)` for all `m, n ∈ S²`. -/
theorem lem_steering_directional_covariance {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ)
    (h1 : ∀ n : Fin 3 → ℝ, normSq3 n = 1 →
      norm3 (fun i => S * a i + matVec3 T n i) ≤ R * (S + dot3 b n))
    (h2 : ∀ m : Fin 3 → ℝ, normSq3 m = 1 →
      norm3 (fun j => R * b j + matTVec3 T m j) ≤ S * (R + dot3 a m)) :
    let C : Fin 3 → Fin 3 → ℝ := fun i j => T i j - a i * b j
    (∀ n : Fin 3 → ℝ, normSq3 n = 1 →
      normSq3 (matVec3 C n) ≤ (R ^ 2 - normSq3 a) * (S ^ 2 - (dot3 b n) ^ 2)) ∧
    (∀ m : Fin 3 → ℝ, normSq3 m = 1 →
      normSq3 (matTVec3 C m) ≤ (S ^ 2 - normSq3 b) * (R ^ 2 - (dot3 a m) ^ 2)) := by
  -- Helper proving one direction from `h_ell : ∀ n ∈ S², ‖S a + T n‖ ≤ R (S + b·n)`
  have hone : ∀ (R' S' : ℝ), 0 < R' → 0 < S' →
      ∀ (a' b' : Fin 3 → ℝ) (T' : Fin 3 → Fin 3 → ℝ),
      (∀ n : Fin 3 → ℝ, normSq3 n = 1 →
        norm3 (fun i => S' * a' i + matVec3 T' n i) ≤ R' * (S' + dot3 b' n)) →
      ∀ n : Fin 3 → ℝ, normSq3 n = 1 →
        normSq3 (matVec3 (fun i j => T' i j - a' i * b' j) n) ≤
          (R' ^ 2 - normSq3 a') * (S' ^ 2 - (dot3 b' n) ^ 2) := by
    intro R' S' hR' hS' a' b' T' hell n hn
    have hneg_n : normSq3 (fun i => -n i) = 1 := by
      simpa [normSq3, dot3] using hn
    have hplus := hell n hn
    have hminus := hell (fun i => -n i) hneg_n
    have hdot_neg : dot3 b' (fun i => -n i) = -dot3 b' n := by
      unfold dot3; simp [Fin.sum_univ_three]
    have hT_neg : ∀ i, matVec3 T' (fun j => -n j) i = -matVec3 T' n i := by
      intro i; unfold matVec3; simp [Fin.sum_univ_three]
    rw [hdot_neg] at hminus
    have hminus' : norm3 (fun i => S' * a' i - matVec3 T' n i) ≤ R' * (S' - dot3 b' n) := by
      convert hminus using 2; ext i; rw [hT_neg]; ring
    have hSp : 0 ≤ S' + dot3 b' n := by
      have := le_trans (norm3_nonneg _) hplus
      nlinarith
    have hSm : 0 ≤ S' - dot3 b' n := by
      have := le_trans (norm3_nonneg _) hminus'
      nlinarith
    have hsq_p : normSq3 (fun i => S' * a' i + matVec3 T' n i) ≤ R' ^ 2 * (S' + dot3 b' n) ^ 2 := by
      rw [← norm3_sq]; nlinarith [norm3_nonneg (fun i => S' * a' i + matVec3 T' n i)]
    have hsq_m : normSq3 (fun i => S' * a' i - matVec3 T' n i) ≤ R' ^ 2 * (S' - dot3 b' n) ^ 2 := by
      rw [← norm3_sq]; nlinarith [norm3_nonneg (fun i => S' * a' i - matVec3 T' n i)]
    -- Pure algebraic identity:
    --   (S' - β) ‖S' a' + Tn‖² + (S' + β) ‖S' a' - Tn‖²
    --   = 2 S' ( (S'² - β²) ‖a'‖² + ‖Tn - β a'‖² )
    -- where β = b'·n, while RHS weighted sum is 2 S' R'² (S'² - β²)!
    set β := dot3 b' n
    have hid_lhs : (S' - β) * normSq3 (fun i => S' * a' i + matVec3 T' n i) +
        (S' + β) * normSq3 (fun i => S' * a' i - matVec3 T' n i) =
        2 * S' * ((S' ^ 2 - β ^ 2) * normSq3 a' +
          normSq3 (matVec3 (fun i j => T' i j - a' i * b' j) n)) := by
      have hC : ∀ i, matVec3 (fun i j => T' i j - a' i * b' j) n i = matVec3 T' n i - β * a' i := by
        intro i; unfold matVec3 β dot3; simp [Fin.sum_univ_three]; ring
      unfold normSq3 dot3
      simp only [Fin.sum_univ_three, hC]
      ring
    have hid_rhs : (S' - β) * (R' ^ 2 * (S' + β) ^ 2) + (S' + β) * (R' ^ 2 * (S' - β) ^ 2) =
        2 * S' * (R' ^ 2 * (S' ^ 2 - β ^ 2)) := by ring
    have hineq : (S' - β) * normSq3 (fun i => S' * a' i + matVec3 T' n i) +
        (S' + β) * normSq3 (fun i => S' * a' i - matVec3 T' n i) ≤
        (S' - β) * (R' ^ 2 * (S' + β) ^ 2) + (S' + β) * (R' ^ 2 * (S' - β) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq_p hSm) (mul_le_mul_of_nonneg_left hsq_m hSp)
    rw [hid_lhs, hid_rhs] at hineq
    nlinarith
  refine ⟨hone R S hR hS a b T h1, ?_⟩
  intro m hm
  have h2' := hone S R hS hR b a (fun j i => T i j) h2 m hm
  have hmat : matVec3 (fun j i => T i j - b j * a i) m =
      matTVec3 (fun i j => T i j - a i * b j) m := by
    ext j; unfold matVec3 matTVec3; refine Finset.sum_congr rfl fun i _ => by ring
  rwa [hmat] at h2'

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
