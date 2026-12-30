import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Basic
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Duality
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Schmidt
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.TwoSpike
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.PovmReduction
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.QutritBound

/-!
# General Rank-Two POVM Bound, `4 × n` Spectra, and Dominance Regimes

This file formalizes:
1. **Theorem 3(a) (`thm:rank2`)**: General weighted rank-two POVM sum bound
   `∑_{i<j} λ_max(M_i M_j) ≤ (m(w_1^2 + w_2^2) - 2 w_1 w_2) / (2(m + 1))`
   and spectral bound `λ_max(B) ≤ √(wᵀ Q_m w)`.
2. **Theorem 3(b) (`thm:rank2`)**: Dual ellipse for `m = 4, n ≥ 4`,
   `μ_1^- + μ_2^- ≤ (3/√10) Tr(W) ≤ 0.948684 Tr(W)`, `λ(w_1, w_2) ∈ AS_{4,n}` for
   `wᵀ Q_4 w ≤ 1`, and the `4 × 4` certified benchmarks.
3. **Proposition 2 (`prop:dominance`)**: Dominance regimes for `m = 2`, `m ≥ 5`, and `m = 3`
   (including projective-convexity containment in the convex hull of the Vidal–Tarrach simplex
   and `λ_FB^{(3,n)}`).
-/

namespace InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds

open scoped Matrix ComplexOrder BigOperators
open Matrix

section QuadraticForms

/-- Quadratic form `wᵀ Q_m w = ((m - 1) / (m (m + 1))) * (m (w_1^2 + w_2^2) - 2 w_1 w_2)`. -/
noncomputable def quadQm (m : ℕ) (w₁ w₂ : ℝ) : ℝ :=
  ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂)

/-- Dual quadratic form `xᵀ Q_m^{-1} x = (m / (m - 1)^2) * (m (x_1^2 + x_2^2) + 2 x_1 x_2)`. -/
noncomputable def quadQmInv (m : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  (m : ℝ) / ((m : ℝ) - 1) ^ 2 * ((m : ℝ) * (x₁ ^ 2 + x₂ ^ 2) + 2 * x₁ * x₂)

lemma quadQm_nonneg {m : ℕ} (hm : 2 ≤ m) (w₁ w₂ : ℝ) : 0 ≤ quadQm m w₁ w₂ := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : 0 ≤ ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) :=
    div_nonneg (by linarith) (by positivity)
  have hq : 0 ≤ (m : ℝ) * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂ := by
    have : (m : ℝ) * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂ =
        (w₁ - w₂) ^ 2 + ((m : ℝ) - 1) * (w₁ ^ 2 + w₂ ^ 2) := by ring
    rw [this]
    have h1 : 0 ≤ ((m : ℝ) - 1) * (w₁ ^ 2 + w₂ ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_nonneg (w₁ - w₂)]
  exact mul_nonneg hcoef hq

lemma quadQmInv_nonneg {m : ℕ} (hm : 2 ≤ m) (x₁ x₂ : ℝ) : 0 ≤ quadQmInv m x₁ x₂ := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) ^ 2 := by positivity
  have hq : 0 ≤ (m : ℝ) * (x₁ ^ 2 + x₂ ^ 2) + 2 * x₁ * x₂ := by
    have : (m : ℝ) * (x₁ ^ 2 + x₂ ^ 2) + 2 * x₁ * x₂ =
        (x₁ + x₂) ^ 2 + ((m : ℝ) - 1) * (x₁ ^ 2 + x₂ ^ 2) := by ring
    rw [this]
    have h1 : 0 ≤ ((m : ℝ) - 1) * (x₁ ^ 2 + x₂ ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_nonneg (x₁ + x₂)]
  exact mul_nonneg hcoef hq

end QuadraticForms

section Theorem3PartA

/-- For two `2×2` PSD matrices `A, B` with smallest eigenvalues `yA, yB`,
    `lambdaMax (√A √B)ᴴ(√A √B) ≤ Re Tr(A * B) - yA * yB`. -/
private lemma two_by_two_lambdaMax_le_trace_sub_min_prod
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt hA * posSqrt hB)).isHermitian ≤
      (A * B).trace.re - lambdaMin hA.isHermitian * lambdaMin hB.isHermitian := by
  obtain ⟨H, hH_def⟩ : ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H = (posSqrt hA * posSqrt hB)ᴴ * (posSqrt hA * posSqrt hB) := ⟨_, rfl⟩
  have hH_psd : H.PosSemidef := hH_def ▸ Matrix.posSemidef_conjTranspose_mul_self (posSqrt hA * posSqrt hB)
  have hH : H.IsHermitian := hH_psd.isHermitian
  have htd := two_by_two_prod_trace_det hA hB
  have htr : H.trace.re = lambdaMax hH + lambdaMin hH := by
    rw [trace_re_eq_sum_eigenvalues hH, Fin.sum_univ_two]
    unfold lambdaMax lambdaMin
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv]
  have hmin_ge : lambdaMin hA.isHermitian * lambdaMin hB.isHermitian ≤ lambdaMin hH := by
    unfold lambdaMin
    rw [Finset.le_inf'_iff]
    intro k _
    obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
        U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        U = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, rfl⟩
    let v : Fin 2 → ℂ := fun p => U p k
    have hv_norm : ∑ p : Fin 2, ‖v p‖ ^ 2 = 1 := by
      have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hU_mem) k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hre := congrArg Complex.re h1
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have heig : hH.eigenvalues k = (star v ⬝ᵥ H.mulVec v).re := by
      have hspec : H = U * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * Uᴴ := by
        rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
      have hmul : H * U = U * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) := by
        calc H * U = U * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * (Uᴴ * U) := by
                conv_lhs => rw [hspec]
                rw [Matrix.mul_assoc]
          _ = _ := by rw [unitary_conjTranspose_mul hU_mem, Matrix.mul_one]
      have hmv : H.mulVec v = (hH.eigenvalues k : ℂ) • v := by
        ext p
        have hp := congr_fun (congr_fun hmul p) k
        simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hp
      rw [hmv]
      have hdot : star v ⬝ᵥ ((hH.eigenvalues k : ℂ) • v) =
          (hH.eigenvalues k : ℂ) * (∑ p : Fin 2, ‖v p‖ ^ 2 : ℝ) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]; ring
      rw [hdot, hv_norm]; simp
    -- `⟨v | H | v⟩ = ⟨w | A | w⟩ ≥ yA * ‖w‖^2 = yA * ⟨v | B | v⟩ ≥ yA * yB` where `w = √B v`
    let w : Fin 2 → ℂ := (posSqrt hB).mulVec v
    have hH_quad : (star v ⬝ᵥ H.mulVec v).re = (star w ⬝ᵥ A.mulVec w).re := by
      have hHA := (posSqrt_posSemidef hA).isHermitian.eq
      have hHB := (posSqrt_posSemidef hB).isHermitian.eq
      have hsqA := posSqrt_mul_self hA
      have hH_eq : H = posSqrt hB * A * posSqrt hB := by
        rw [hH_def, Matrix.conjTranspose_mul, hHA, hHB, Matrix.mul_assoc, ← Matrix.mul_assoc (posSqrt hA),
          hsqA, Matrix.mul_assoc]
      have hadj : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (u z : Fin 2 → ℂ),
          star u ⬝ᵥ X.mulVec z = star (Xᴴ.mulVec u) ⬝ᵥ z := by
        intro X u z
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      apply congrArg Complex.re
      rw [hH_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hadj, hHB]
    have hw_norm : ∑ p : Fin 2, ‖w p‖ ^ 2 = (star v ⬝ᵥ B.mulVec v).re := by
      have hHB := (posSqrt_posSemidef hB).isHermitian.eq
      have hsqB := posSqrt_mul_self hB
      rw [sum_norm_sq_eq_dotProduct, dotProduct_conjTranspose_mul_self, hHB, hsqB]
    have hA_min_nn : 0 ≤ lambdaMin hA.isHermitian := by
      unfold lambdaMin
      rw [Finset.le_inf'_iff]
      intro r _; exact hA.eigenvalues_nonneg r
    have hrayA := lambdaMin_le_rayleigh hA.isHermitian w
    have hrayB := lambdaMin_le_rayleigh hB.isHermitian v
    rw [hv_norm, mul_one] at hrayB
    rw [heig, hH_quad]
    calc lambdaMin hA.isHermitian * lambdaMin hB.isHermitian
        ≤ lambdaMin hA.isHermitian * (star v ⬝ᵥ B.mulVec v).re :=
            mul_le_mul_of_nonneg_left hrayB hA_min_nn
      _ = lambdaMin hA.isHermitian * ∑ p : Fin 2, ‖w p‖ ^ 2 := by rw [hw_norm]
      _ ≤ (star w ⬝ᵥ A.mulVec w).re := hrayA
  have hlam_eq : lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt hA * posSqrt hB)).isHermitian =
      lambdaMax hH := lambdaMax_congr _ _ hH_def.symm
  have htr_eq : H.trace.re = (A * B).trace.re := by rw [hH_def, htd.1]
  linarith

/-- **Theorem 3(a) (`thm:rank2`, Weighted Rank-Two POVM Sum Bound):**
    For `m ≥ 2`, `w₁, w₂ ≥ 0`, and `M_1, ..., M_m ∈ M_2(ℂ)` with `M_i ⪰ 0` and
    `∑_i M_i = diag(w₁, w₂)`,
    `∑_{i < j} λ_max(M_i M_j) ≤ (m(w₁^2 + w₂^2) - 2 w₁ w₂) / (2(m + 1))`. -/
theorem rank2_povm_sum_le {m : ℕ} (hm : 2 ≤ m) {w₁ w₂ : ℝ} (_hw₁ : 0 ≤ w₁) (_hw₂ : 0 ≤ w₂)
    (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (hpsd : ∀ i, (M i).PosSemidef)
    (hsum : ∑ i : Fin m, M i = Matrix.diagonal ![(w₁ : ℂ), (w₂ : ℂ)]) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd i) * posSqrt (hpsd j))).isHermitian) ≤
    ((m : ℝ) * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂) / (2 * ((m : ℝ) + 1)) := by
  let x : Fin m → ℝ := fun i => lambdaMax (hpsd i).isHermitian
  let y : Fin m → ℝ := fun i => lambdaMin (hpsd i).isHermitian
  let X : ℝ := ∑ i : Fin m, x i
  let Y : ℝ := ∑ i : Fin m, y i
  have hxy_sum : ∀ i : Fin m, x i + y i = (M i).trace.re := by
    intro i
    rw [trace_re_eq_sum_eigenvalues (hpsd i).isHermitian, Fin.sum_univ_two]
    dsimp [x, y]; unfold lambdaMax lambdaMin
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv]
  have hXY : X + Y = w₁ + w₂ := by
    dsimp [X, Y]
    rw [← Finset.sum_add_distrib]
    simp_rw [hxy_sum]
    rw [← Complex.re_sum, ← Matrix.trace_sum, hsum]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htr_sq : ∀ i : Fin m, (M i * M i).trace.re = x i ^ 2 + y i ^ 2 := by
    intro i
    have hH := (hpsd i).isHermitian
    have hspec : M i = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
    have hUU : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hM2 : (M i * M i).trace = ((hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 : ℝ) : ℂ) := by
      have h1 : M i * M i = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal (fun r => ((hH.eigenvalues r ^ 2 : ℝ) : ℂ)) *
          (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
        calc M i * M i
            = ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) *
                (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) *
              ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) *
                (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by rw [← hspec]
          _ = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) *
                ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
                  (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) *
                Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) *
                (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
          _ = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                (Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) *
                  Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ))) *
                (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
                  rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext r; push_cast; ring
      rw [h1, Matrix.trace_mul_comm ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * _),
        ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [hM2, Complex.ofReal_re]
    dsimp [x, y]; unfold lambdaMax lambdaMin
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv]
    rcases le_total (hH.eigenvalues 0) (hH.eigenvalues 1) with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  -- Expand `∑_{i,j} Re Tr(M_i M_j) = w₁^2 + w₂^2`
  have hsum_tr_all : ∑ i : Fin m, ∑ j : Fin m, (M i * M j).trace.re = w₁ ^ 2 + w₂ ^ 2 := by
    have h1 : (∑ i : Fin m, ∑ j : Fin m, (M i * M j).trace) =
        ((∑ i : Fin m, M i) * (∑ j : Fin m, M j)).trace := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum]
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum] at hre
    simp_rw [Complex.re_sum] at hre
    rw [hre, hsum, Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, sq]
  -- Split `∑_{i,j} f(i,j)` into diagonal + `2 ∑_{i<j} f(i,j)` for symmetric `f`
  have hsplit_sym : ∀ f : Fin m → Fin m → ℝ, (∀ i j, f i j = f j i) →
      ∑ i : Fin m, ∑ j : Fin m, f i j =
        (∑ i : Fin m, f i i) + 2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
    intro f hsym
    have h1 : ∀ i : Fin m, ∑ j : Fin m, f i j =
        f i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
      intro i
      have hpart : (Finset.univ : Finset (Fin m)) =
          {i} ∪ (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy j i with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      have hd1 : Disjoint ({i} : Finset (Fin m))
          (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
        rw [Finset.disjoint_singleton_left]
        simp
      have hd2 : Disjoint (Finset.univ.filter (fun j : Fin m => i < j))
          (Finset.univ.filter (fun j : Fin m => j < i)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
    simp_rw [h1, Finset.sum_add_distrib]
    have hlt_eq : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
      calc ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j
          = ∑ i : Fin m, ∑ j : Fin m, if j < i then f i j else 0 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_filter (p := fun j => j < i) (f := fun j => f i j)
        _ = ∑ j : Fin m, ∑ i : Fin m, if j < i then f i j else 0 := Finset.sum_comm
        _ = ∑ j : Fin m, ∑ i : Fin m, if j < i then f j i else 0 := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                split_ifs <;> simp [hsym]
        _ = ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i => j < i), f j i := by
              refine Finset.sum_congr rfl fun j _ => (Finset.sum_filter (p := fun i => j < i) (f := fun i => f j i)).symm
    rw [hlt_eq]; ring
  have htr_split := hsplit_sym (fun i j => (M i * M j).trace.re)
    (fun i j => by rw [Matrix.trace_mul_comm])
  have hy_split := hsplit_sym (fun i j => y i * y j) (fun i j => mul_comm _ _)
  have hy_all : ∑ i : Fin m, ∑ j : Fin m, y i * y j = Y ^ 2 := by
    dsimp [Y]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  -- Apply `two_by_two_lambdaMax_le_trace_sub_min_prod` termwise
  have hsum_le : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd i) * posSqrt (hpsd j))).isHermitian ≤
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((M i * M j).trace.re - y i * y j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      two_by_two_lambdaMax_le_trace_sub_min_prod (hpsd i) (hpsd j)
  have hrhs_eq : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      ((M i * M j).trace.re - y i * y j) =
      (w₁ ^ 2 + w₂ ^ 2) / 2 - (∑ i : Fin m, x i ^ 2) / 2 - Y ^ 2 / 2 := by
    simp_rw [Finset.sum_sub_distrib]
    have hdiag_M : ∑ i : Fin m, (M i * M i).trace.re = (∑ i : Fin m, x i ^ 2) + ∑ i : Fin m, y i ^ 2 := by
      simp_rw [htr_sq, Finset.sum_add_distrib]
    have hdiag_y : ∑ i : Fin m, y i * y i = ∑ i : Fin m, y i ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq _).symm
    linarith [hsum_tr_all, htr_split, hy_split, hy_all, hdiag_M, hdiag_y]
  -- Cauchy–Schwarz: `∑ x_i^2 ≥ X^2 / m`
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcs_X : X ^ 2 / (m : ℝ) ≤ ∑ i : Fin m, x i ^ 2 := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m)) (fun _ => (1 : ℝ)) x
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hX_nn : 0 ≤ X := Finset.sum_nonneg fun i _ => by
      dsimp [x]; unfold lambdaMax
      exact le_trans ((hpsd i).eigenvalues_nonneg 0) (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
    have hsq : X ^ 2 ≤ (Real.sqrt m * Real.sqrt (∑ i : Fin m, x i ^ 2)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg (∑ i : Fin m, x i ^ 2)]
    rw [mul_pow, Real.sq_sqrt hm_pos.le,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq
    exact (div_le_iff₀ hm_pos).mpr (by linarith)
  -- Complete the square: `X^2 / (2m) + Y^2 / 2 ≥ (w₁ + w₂)^2 / (2(m + 1))`
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcomp : (w₁ + w₂) ^ 2 / (2 * ((m : ℝ) + 1)) ≤ X ^ 2 / (2 * (m : ℝ)) + Y ^ 2 / 2 := by
    have hY_eq : Y = (w₁ + w₂) - X := by linarith
    rw [hY_eq]
    have hid : X ^ 2 / (2 * (m : ℝ)) + ((w₁ + w₂) - X) ^ 2 / 2 -
        (w₁ + w₂) ^ 2 / (2 * ((m : ℝ) + 1)) =
        (((m : ℝ) + 1) * X - (m : ℝ) * (w₁ + w₂)) ^ 2 / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have hnn : 0 ≤ (((m : ℝ) + 1) * X - (m : ℝ) * (w₁ + w₂)) ^ 2 / (2 * (m : ℝ) * ((m : ℝ) + 1)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hfinal_eq : (w₁ ^ 2 + w₂ ^ 2) / 2 - (w₁ + w₂) ^ 2 / (2 * ((m : ℝ) + 1)) =
      ((m : ℝ) * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂) / (2 * ((m : ℝ) + 1)) := by
    field_simp [hm1_pos.ne']; ring
  have hcs_X2 : X ^ 2 / (2 * (m : ℝ)) ≤ (∑ i : Fin m, x i ^ 2) / 2 := by
    have : X ^ 2 / (2 * (m : ℝ)) = (X ^ 2 / (m : ℝ)) / 2 := by ring
    linarith
  linarith

/-- **Theorem 3(a) (`thm:rank2`, Spectral Bound):**
    Under the hypotheses of `rank2_povm_sum_le`,
    `λ_max(B(M_1, ..., M_m)) ≤ √(wᵀ Q_m w)`. -/
theorem rank2_povm_lambdaMax_le {m : ℕ} (hm : 2 ≤ m) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (hpsd : ∀ i, (M i).PosSemidef)
    (hsum : ∑ i : Fin m, M i = Matrix.diagonal ![(w₁ : ℂ), (w₂ : ℂ)]) :
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩;
    realLambdaMax (povmBMatrix_isHermitian hpsd) ≤ Real.sqrt (quadQm m w₁ w₂) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hB_herm := povmBMatrix_isHermitian hpsd
  have hlem2 := hollow_symmetric_lambdaMax_le hm hB_herm (povmBMatrix_trace hpsd)
  have hfrob : realFrobNormSq (povmBMatrix hpsd) =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd i) * posSqrt (hpsd j))).isHermitian := by
    have hsym : ∀ i j : Fin m, (povmBMatrix hpsd i j) ^ 2 = (povmBMatrix hpsd j i) ^ 2 := by
      intro i j
      have := congr_fun (congr_fun hB_herm.eq i) j
      simp only [Matrix.conjTranspose_apply, star_trivial] at this
      rw [this]
    have hdiag0 : ∀ i : Fin m, (povmBMatrix hpsd i i) ^ 2 = 0 := by
      intro i; simp [povmBMatrix]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, (povmBMatrix hpsd i j) ^ 2 =
        (∑ i : Fin m, (povmBMatrix hpsd i i) ^ 2) +
        2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j), (povmBMatrix hpsd i j) ^ 2 := by
      have h1 : ∀ i : Fin m, ∑ j : Fin m, (povmBMatrix hpsd i j) ^ 2 =
          (povmBMatrix hpsd i i) ^ 2 +
          (∑ j ∈ Finset.univ.filter (fun j => i < j), (povmBMatrix hpsd i j) ^ 2) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i), (povmBMatrix hpsd i j) ^ 2) := by
        intro i
        have hpart : (Finset.univ : Finset (Fin m)) =
            {i} ∪ (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_filter, true_and, true_iff]
          rcases lt_trichotomy j i with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        have hd1 : Disjoint ({i} : Finset (Fin m))
            (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
          rw [Finset.disjoint_singleton_left]; simp
        have hd2 : Disjoint (Finset.univ.filter (fun j : Fin m => i < j))
            (Finset.univ.filter (fun j : Fin m => j < i)) := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
      simp_rw [h1, Finset.sum_add_distrib]
      have hlt_eq : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j < i), (povmBMatrix hpsd i j) ^ 2) =
          ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => i < j), (povmBMatrix hpsd i j) ^ 2 := by
        calc ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j < i), (povmBMatrix hpsd i j) ^ 2
            = ∑ i : Fin m, ∑ j : Fin m, if j < i then (povmBMatrix hpsd i j) ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun i _ =>
                  Finset.sum_filter (p := fun j => j < i) (f := fun j => (povmBMatrix hpsd i j) ^ 2)
          _ = ∑ j : Fin m, ∑ i : Fin m, if j < i then (povmBMatrix hpsd i j) ^ 2 else 0 := Finset.sum_comm
          _ = ∑ j : Fin m, ∑ i : Fin m, if j < i then (povmBMatrix hpsd j i) ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                  split_ifs <;> simp [hsym]
          _ = ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i => j < i), (povmBMatrix hpsd j i) ^ 2 := by
                refine Finset.sum_congr rfl fun j _ =>
                  (Finset.sum_filter (p := fun i => j < i) (f := fun i => (povmBMatrix hpsd j i) ^ 2)).symm
      rw [hlt_eq]; ring
    unfold realFrobNormSq
    rw [hsplit]
    simp_rw [hdiag0, Finset.sum_const_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    simp only [povmBMatrix, Matrix.of_apply, hij, ↓reduceIte]
    refine Real.sq_sqrt ?_
    unfold lambdaMax
    exact le_trans ((Matrix.posSemidef_conjTranspose_mul_self _).eigenvalues_nonneg 0)
      (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
  have hsum_bd := rank2_povm_sum_le hm hw₁ hw₂ M hpsd hsum
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hprod_eq : (((m : ℝ) - 1) / (m : ℝ)) *
      (2 * (((m : ℝ) * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂) / (2 * ((m : ℝ) + 1)))) =
      quadQm m w₁ w₂ := by
    unfold quadQm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp [hm_pos.ne', hm1_pos.ne']
  refine le_trans hlem2 ?_
  rw [hfrob, ← Real.sqrt_mul (div_nonneg hm1_nn hm_pos.le)]
  refine Real.sqrt_le_sqrt ?_
  rw [← hprod_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hm1_nn hm_pos.le)

end Theorem3PartA

section Theorem3PartB

/-- General dual ellipse for all `2 ≤ m ≤ n` and `W ∈ W_{m,n}`:
    `(μ^-)^T Q_m^{-1} μ^- ≤ (Tr W)^2`. -/
theorem rank2_general_dual_ellipse {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : IsBlockPositive W) :
    have hD : 2 ≤ Fintype.card (Fin m × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
    quadQmInv m (eigNegPart hW.1 ⟨0, by omega⟩) (eigNegPart hW.1 ⟨1, by omega⟩) ≤
      W.trace.re ^ 2 := by
  have hD : 2 ≤ Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  let r0 : Fin (Fintype.card (Fin m × Fin n)) := ⟨0, by omega⟩
  let r1 : Fin (Fintype.card (Fin m × Fin n)) := ⟨1, by omega⟩
  set μ₁ : ℝ := eigNegPart hW.1 r0
  set μ₂ : ℝ := eigNegPart hW.1 r1
  change quadQmInv m μ₁ μ₂ ≤ W.trace.re ^ 2
  have hWtr0 : 0 ≤ W.trace.re := by
    have h1 : W.trace.re = ∑ i : Fin m, (block W i i).trace.re := by
      simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  by_cases hμ2 : 0 ≤ eigAsc hW.1 r1
  · -- `μ₂ = 0`, so `quadQmInv m μ₁ 0 = (m / (m - 1))^2 μ₁^2 ≤ (Tr W)^2` via Vidal–Tarrach
    have h2_zero : μ₂ = 0 := max_eq_left (by linarith)
    have hvt : μ₁ ≤ (1 / 2 : ℝ) * W.trace.re := by
      have h1 := vidal_tarrach_mu1_neg (by omega) hmn hW
      linarith
    rw [h2_zero]
    unfold quadQmInv
    have hcalc : (m : ℝ) / ((m : ℝ) - 1) ^ 2 * ((m : ℝ) * (μ₁ ^ 2 + 0 ^ 2) + 2 * μ₁ * 0) =
        ((m : ℝ) / ((m : ℝ) - 1) * μ₁) ^ 2 := by field_simp [hm1_pos.ne']; ring
    rw [hcalc]
    have hle1 : (m : ℝ) / ((m : ℝ) - 1) * μ₁ ≤ W.trace.re := by
      have hfrac : (m : ℝ) / ((m : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hm1_pos]; linarith
      have hμ1_nn : 0 ≤ μ₁ := le_max_left _ _
      calc (m : ℝ) / ((m : ℝ) - 1) * μ₁ ≤ 2 * μ₁ := mul_le_mul_of_nonneg_right hfrac hμ1_nn
        _ ≤ W.trace.re := by linarith
    have hnn : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) * μ₁ :=
      mul_nonneg (div_nonneg (by positivity) hm1_pos.le) (le_max_left _ _)
    nlinarith
  · -- `μ₁ ≥ μ₂ > 0`: set `w = Q_m^{-1} μ^-` and apply Theorem 1 + Theorem 3(a)
    push Not at hμ2
    have hμ1_lt : eigAsc hW.1 r0 < 0 := lt_of_le_of_lt (eigAsc_monotone hW.1 (by simp [r0, r1])) hμ2
    have hμ1_eq : μ₁ = -eigAsc hW.1 r0 := max_eq_right (by linarith)
    have hμ2_eq : μ₂ = -eigAsc hW.1 r1 := max_eq_right (by linarith)
    have hμ1_pos : 0 < μ₁ := by linarith
    have hμ2_pos : 0 < μ₂ := by linarith
    let w₁ : ℝ := (m : ℝ) / ((m : ℝ) - 1) ^ 2 * ((m : ℝ) * μ₁ + μ₂)
    let w₂ : ℝ := (m : ℝ) / ((m : ℝ) - 1) ^ 2 * (μ₁ + (m : ℝ) * μ₂)
    have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; positivity
    have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; positivity
    let w : Fin 2 → ℝ := ![w₁, w₂]
    have hw_nn : ∀ r : Fin 2, 0 ≤ w r := fun r => by fin_cases r <;> simpa [w]
    -- Bottom two orthonormal eigenvectors of `W`
    let e := Fintype.equivFin (Fin m × Fin n)
    let idx0 : Fin m × Fin n := e.symm (Tuple.sort (hW.1.eigenvalues ∘ e.symm) r0)
    let idx1 : Fin m × Fin n := e.symm (Tuple.sort (hW.1.eigenvalues ∘ e.symm) r1)
    have hidx_ne : idx0 ≠ idx1 := fun h => by
      have h1 := (Tuple.sort (hW.1.eigenvalues ∘ e.symm)).injective (e.symm.injective h)
      have := congrArg Fin.val h1; simp [r0, r1] at this
    let U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := hW.1.eigenvectorUnitary
    have hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := hW.1.eigenvectorUnitary.2
    let ψ : Fin 2 → Fin m × Fin n → ℂ := fun k p => if k = 0 then U p idx0 else U p idx1
    have hψ_on : ∀ a b : Fin 2, star (ψ a) ⬝ᵥ ψ b = if a = b then 1 else 0 := by
      intro a b
      have hcol : ∀ q₁ q₂, star (fun p => U p q₁) ⬝ᵥ (fun p => U p q₂) = if q₁ = q₂ then 1 else 0 := by
        intro q₁ q₂
        have h1 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hU) q₁) q₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct] using h1
      fin_cases a <;> fin_cases b <;> simp [ψ, hcol, hidx_ne, Ne.symm hidx_ne]
    -- Compute `-(W * X).trace.re = quadQmInv m μ₁ μ₂`
    have htr_X : -(W * ∑ r : Fin 2, (w r : ℂ) • ketbra (ψ r)).trace.re = quadQmInv m μ₁ μ₂ := by
      rw [Fin.sum_univ_two, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, zero_mul, sub_zero, sub_zero, trace_mul_ketbra, trace_mul_ketbra]
      have heig_col : ∀ q : Fin m × Fin n,
          (star (fun p => U p q) ⬝ᵥ W.mulVec (fun p => U p q)).re = hW.1.eigenvalues q := by
        intro q
        have hspec : W = U * Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) * Uᴴ := by
          simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hW.1.spectral_theorem
        have hWU : W * U = U * Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) := by
          calc W * U = U * Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) * (Uᴴ * U) := by
                  conv_lhs => rw [hspec]
                  rw [Matrix.mul_assoc]
            _ = _ := by rw [unitary_conjTranspose_mul hU, Matrix.mul_one]
        have hmv : W.mulVec (fun p => U p q) = (hW.1.eigenvalues q : ℂ) • (fun p => U p q) := by
          ext p
          have hp := congr_fun (congr_fun hWU p) q
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hp
        rw [hmv]
        have hdot : star (fun p => U p q) ⬝ᵥ ((hW.1.eigenvalues q : ℂ) • (fun p => U p q)) =
            (hW.1.eigenvalues q : ℂ) := by
          have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hU) q) q
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
          calc ∑ p, star (U p q) * ((hW.1.eigenvalues q : ℂ) * U p q)
              = (hW.1.eigenvalues q : ℂ) * ∑ p, star (U p q) * U p q := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
            _ = (hW.1.eigenvalues q : ℂ) := by rw [h1, mul_one]
        rw [hdot, Complex.ofReal_re]
      simp only [ψ, w, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      rw [heig_col idx0, heig_col idx1]
      have h0 : hW.1.eigenvalues idx0 = -μ₁ := by
        change eigAsc hW.1 r0 = -μ₁; linarith [hμ1_eq]
      have h1 : hW.1.eigenvalues idx1 = -μ₂ := by
        change eigAsc hW.1 r1 = -μ₂; linarith [hμ2_eq]
      rw [h0, h1]
      dsimp [w₁, w₂, quadQmInv]; ring
    -- Apply Theorem 1 (`UA = 1`) and Theorem 3(a)
    have hthm1 := povm_matrix_reduction hm hmn (by omega : 1 ≤ 2) hW w hw_nn ψ 1 (Submonoid.one_mem _)
    have hM_sum : ∑ i : Fin m, povmElem w ψ 1 i = Matrix.diagonal ![(w₁ : ℂ), (w₂ : ℂ)] := by
      have h := povmElem_sum_eq_diag w hw_nn ψ hψ_on 1 (Submonoid.one_mem _)
      convert h using 2
      ext r; fin_cases r <;> simp [w]
    have h3a := rank2_povm_lambdaMax_le hm hw₁ hw₂ (povmElem w ψ 1) (povmElem_posSemidef w ψ 1) hM_sum
    have hquad_eq : quadQm m w₁ w₂ = quadQmInv m μ₁ μ₂ := by
      dsimp [quadQm, quadQmInv, w₁, w₂]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos' : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp [hm_pos.ne', hm1_pos.ne', hm1_pos'.ne']; ring
    rw [htr_X] at hthm1
    rw [hquad_eq] at h3a
    have hcomb : quadQmInv m μ₁ μ₂ ≤ Real.sqrt (quadQmInv m μ₁ μ₂) * W.trace.re :=
      le_trans hthm1 (mul_le_mul_of_nonneg_right h3a hWtr0)
    have hq_pos : 0 < quadQmInv m μ₁ μ₂ := by
      unfold quadQmInv
      have : 0 < (m : ℝ) * (μ₁ ^ 2 + μ₂ ^ 2) + 2 * μ₁ * μ₂ := by nlinarith
      positivity
    have hsq_pos : 0 < Real.sqrt (quadQmInv m μ₁ μ₂) := Real.sqrt_pos.mpr hq_pos
    have hrt_le : Real.sqrt (quadQmInv m μ₁ μ₂) ≤ W.trace.re := by
      have := Real.mul_self_sqrt hq_pos.le
      nlinarith
    have hsq := mul_self_le_mul_self hsq_pos.le hrt_le
    rwa [Real.mul_self_sqrt hq_pos.le, ← sq] at hsq

/-- **Theorem 3(b) (`thm:rank2`, `m = 4` Dual Ellipse and `μ₁⁻ + μ₂⁻` Bound):**
    For every `n ≥ 4` and `W ∈ W_{4,n}`:
    `(4/9)(4 (μ_1^-)^2 + 2 μ_1^- μ_2^- + 4 (μ_2^-)^2) ≤ (Tr W)^2` and
    `μ_1^- + μ_2^- ≤ (3 / √10) Tr(W) ≤ 0.948684 Tr(W)`. -/
theorem m4_dual_ellipse_and_sum_bound {n : ℕ} (hn : 4 ≤ n)
    {W : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℂ} (hW : IsBlockPositive W) :
    have hD : 2 ≤ Fintype.card (Fin 4 × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; omega
    let μ₁ := eigNegPart hW.1 ⟨0, by omega⟩
    let μ₂ := eigNegPart hW.1 ⟨1, by omega⟩
    ((4 / 9 : ℝ) * (4 * μ₁ ^ 2 + 2 * μ₁ * μ₂ + 4 * μ₂ ^ 2) ≤ W.trace.re ^ 2) ∧
    (μ₁ + μ₂ ≤ (3 / Real.sqrt 10) * W.trace.re) ∧
    ((3 / Real.sqrt 10) * W.trace.re ≤ 0.948684 * W.trace.re) := by
  have hD : 2 ≤ Fintype.card (Fin 4 × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  dsimp only
  set μ₁ : ℝ := eigNegPart hW.1 ⟨0, by omega⟩
  set μ₂ : ℝ := eigNegPart hW.1 ⟨1, by omega⟩
  have hWtr0 : 0 ≤ W.trace.re := by
    have h1 : W.trace.re = ∑ i : Fin 4, (block W i i).trace.re := by
      simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
  have hell := rank2_general_dual_ellipse (m := 4) (n := n) (by omega) hn hW
  have hell4 : (4 / 9 : ℝ) * (4 * μ₁ ^ 2 + 2 * μ₁ * μ₂ + 4 * μ₂ ^ 2) ≤ W.trace.re ^ 2 := by
    have : quadQmInv 4 μ₁ μ₂ = (4 / 9 : ℝ) * (4 * μ₁ ^ 2 + 2 * μ₁ * μ₂ + 4 * μ₂ ^ 2) := by
      unfold quadQmInv; norm_num; ring
    have hell' : quadQmInv 4 μ₁ μ₂ ≤ W.trace.re ^ 2 := hell
    linarith
  have hsum_sq : (μ₁ + μ₂) ^ 2 ≤ (9 / 10 : ℝ) * W.trace.re ^ 2 := by
    have h1 : 10 * (μ₁ + μ₂) ^ 2 ≤ 9 * ((4 / 9 : ℝ) * (4 * μ₁ ^ 2 + 2 * μ₁ * μ₂ + 4 * μ₂ ^ 2)) := by
      nlinarith [sq_nonneg (μ₁ - μ₂)]
    linarith
  have hsum_le : μ₁ + μ₂ ≤ (3 / Real.sqrt 10) * W.trace.re := by
    have hrhs_sq : ((3 / Real.sqrt 10) * W.trace.re) ^ 2 = (9 / 10 : ℝ) * W.trace.re ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; ring
    have hnn : 0 ≤ (3 / Real.sqrt 10) * W.trace.re := by positivity
    nlinarith [hsum_sq, hrhs_sq]
  have hnum : (3 / Real.sqrt 10 : ℝ) ≤ 0.948684 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (3 / 0.948684 : ℝ) ^ 2 ≤ 10 := by norm_num
    have hrt : 3 / 0.948684 ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le hsq
    linarith
  exact ⟨hell4, hsum_le, mul_le_mul_of_nonneg_right hnum hWtr0⟩

/-- **Theorem 3(b) (`thm:rank2`, New `4 × n` Absolutely Separable Two-Spike Family):**
    For every `n ≥ 4` and `w₁ ≥ w₂ ≥ 0` with `wᵀ Q_4 w ≤ 1`, the two-spike spectrum
    `λ(w₁, w₂)` lies in `AS_{4,n}`. -/
theorem m4_twoSpike_isAbsSeparable {n : ℕ} (hn : 4 ≤ n)
    {w₁ w₂ : ℝ} (h12 : w₂ ≤ w₁) (hw₂ : 0 ≤ w₂) (hell : quadQm 4 w₁ w₂ ≤ 1) :
    let denom : ℝ := (4 * n : ℝ) + w₁ + w₂
    IsAbsSeparable (twoSpikeMat 4 n ((1 + w₁) / denom) ((1 + w₂) / denom) (1 / denom)) := by
  intro denom
  have hw₁ : 0 ≤ w₁ := le_trans hw₂ h12
  have hD : 2 ≤ 4 * n := by omega
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  rw [isAbsSeparable_iff_spectral_duality (twoSpikeMat_isHermitian 4 n _ _ _)]
  intro W hW
  rw [twoSpike_spectral_pairing hD
    (div_le_div_of_nonneg_right (by linarith) hdenom_pos.le)
    (div_le_div_of_nonneg_right (by linarith) hdenom_pos.le) hW.1]
  have hx1 : (1 + w₁) / denom - 1 / denom = w₁ / denom := by ring
  have hx2 : (1 + w₂) / denom - 1 / denom = w₂ / denom := by ring
  rw [hx1, hx2]
  have hD_card : 2 ≤ Fintype.card (Fin 4 × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  let r0 : Fin (Fintype.card (Fin 4 × Fin n)) := ⟨0, by omega⟩
  let r1 : Fin (Fintype.card (Fin 4 × Fin n)) := ⟨1, by omega⟩
  set μ₁ : ℝ := eigNegPart hW.1 r0
  set μ₂ : ℝ := eigNegPart hW.1 r1
  have hWtr0 : 0 ≤ W.trace.re := by
    have h1 : W.trace.re = ∑ i : Fin 4, (block W i i).trace.re := by
      simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
  -- Cauchy–Schwarz in the `Q_4` metric: `(w₁ μ₁ + w₂ μ₂)^2 ≤ (wᵀ Q_4 w)(μᵀ Q_4^{-1} μ) ≤ (Tr W)^2`
  have hcs_Q4 : (w₁ * μ₁ + w₂ * μ₂) ^ 2 ≤ quadQm 4 w₁ w₂ * quadQmInv 4 μ₁ μ₂ := by
    unfold quadQm quadQmInv
    have hid : ((4 - 1 : ℝ) / (4 * (4 + 1)) * (4 * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂)) *
        ((4 : ℝ) / (4 - 1) ^ 2 * (4 * (μ₁ ^ 2 + μ₂ ^ 2) + 2 * μ₁ * μ₂)) -
        (w₁ * μ₁ + w₂ * μ₂) ^ 2 =
        (1 / 15 : ℝ) * (w₁ * (μ₁ + 4 * μ₂) - w₂ * (4 * μ₁ + μ₂)) ^ 2 := by ring
    nlinarith [sq_nonneg (w₁ * (μ₁ + 4 * μ₂) - w₂ * (4 * μ₁ + μ₂))]
  have hell_W := rank2_general_dual_ellipse (m := 4) (n := n) (by omega) hn hW
  have hq_le : (w₁ * μ₁ + w₂ * μ₂) ^ 2 ≤ W.trace.re ^ 2 := by
    have hq_nn : 0 ≤ quadQmInv 4 μ₁ μ₂ := quadQmInv_nonneg (by omega) μ₁ μ₂
    have h1 : quadQm 4 w₁ w₂ * quadQmInv 4 μ₁ μ₂ ≤ 1 * quadQmInv 4 μ₁ μ₂ :=
      mul_le_mul_of_nonneg_right hell hq_nn
    linarith
  have hlin : w₁ * μ₁ + w₂ * μ₂ ≤ W.trace.re := by
    have hμ1_nn : 0 ≤ μ₁ := le_max_left _ _
    have hμ2_nn : 0 ≤ μ₂ := le_max_left _ _
    nlinarith [mul_nonneg hw₁ hμ1_nn, mul_nonneg hw₂ hμ2_nn]
  have hle0 : -eigAsc hW.1 r0 ≤ μ₁ := le_max_right _ _
  have hle1 : -eigAsc hW.1 r1 ≤ μ₂ := le_max_right _ _
  have hmain : 0 ≤ W.trace.re + w₁ * eigAsc hW.1 r0 + w₂ * eigAsc hW.1 r1 := by
    nlinarith [mul_le_mul_of_nonneg_left hle0 hw₁, mul_le_mul_of_nonneg_left hle1 hw₂]
  have heq : 1 / denom * W.trace.re + w₁ / denom * eigAsc hW.1 r0 + w₂ / denom * eigAsc hW.1 r1 =
      (W.trace.re + w₁ * eigAsc hW.1 r0 + w₂ * eigAsc hW.1 r1) / denom := by ring
  rw [heq]
  exact div_nonneg hmain hdenom_pos.le

/-- **Theorem 3(b) (`4 × 4` Benchmarks):** At `w₁ = w₂ = √10 / 3 ≥ 1.054092`,
    `quadQm 4 (√10/3) (√10/3) = 1`, `λ(√10/3, √10/3) ∈ AS_{4,n}` for all `n ≥ 4`,
    and in `4 × 4` it achieves `λ₁ + λ₂ ≥ 0.226868 > 2/9` and `Tr(ρ^2) ≥ 0.068429 > 1/15`. -/
theorem m4_4x4_benchmarks :
    let t : ℝ := Real.sqrt 10 / 3
    let denom : ℝ := 16 + 2 * t
    let l : ℝ := (1 + t) / denom
    let b : ℝ := 1 / denom
    (quadQm 4 t t = 1) ∧
    (t ≥ 1.054092) ∧
    (l + l ≥ 0.226868) ∧
    ((0.226868 : ℝ) > 2 / 9) ∧
    (2 * l ^ 2 + 14 * b ^ 2 ≥ 0.068429) ∧
    ((0.068429 : ℝ) > 1 / 15) := by
  intro t denom l b
  have hs_lo : (3.162277 : ℝ) < Real.sqrt 10 := by
    have : (3.162277 : ℝ) ^ 2 < 10 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num), Real.sqrt_nonneg 10]
  have hs_hi : Real.sqrt 10 < 3.162278 := by
    have : (10 : ℝ) < 3.162278 ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num), Real.sqrt_nonneg 10]
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hdenom_pos : 0 < denom := by dsimp [denom, t]; linarith
  refine ⟨?_, ?_, ?_, by norm_num, ?_, by norm_num⟩
  · dsimp [quadQm, t]
    have : (4 - 1 : ℝ) / (4 * (4 + 1)) * (4 * ((Real.sqrt 10 / 3) ^ 2 + (Real.sqrt 10 / 3) ^ 2) -
        2 * (Real.sqrt 10 / 3) * (Real.sqrt 10 / 3)) = Real.sqrt 10 ^ 2 / 10 := by ring
    rw [this, h10]; norm_num
  · dsimp [t]; linarith
  · have hll : l + l = (2 + 2 * t) / denom := by dsimp [l]; ring
    rw [hll, ge_iff_le, le_div_iff₀ hdenom_pos]
    dsimp [denom, t]; linarith
  · have hpur : 2 * l ^ 2 + 14 * b ^ 2 = (16 + 4 * t + 2 * t ^ 2) / denom ^ 2 := by
      dsimp [l, b]; field_simp [hdenom_pos.ne']; ring
    rw [hpur, ge_iff_le, le_div_iff₀ (sq_pos_of_pos hdenom_pos)]
    dsimp [denom, t]
    have ht2 : (Real.sqrt 10 / 3) ^ 2 = 10 / 9 := by rw [div_pow, h10]; norm_num
    nlinarith

end Theorem3PartB

section Proposition2

/-- **Proposition 2 (`prop:dominance`), Part 1 (`m = 2`):**
    (a) For every `W ∈ W_{2,n}` (`n ≥ 2`), `(μ^-)^T Q_2^{-1} μ^- ≤ 4 (Tr W_-)^2 ≤ (Tr W)^2`
        (implied by Corollary 1).
    (b) For `w₁ ≥ w₂ ≥ 0`, `wᵀ Q_2 w ≤ 1 → w₁ ≤ 2` (inside the CAS region `λ₁ ≤ 3 λ_{2n}`). -/
theorem dominance_m2_dual {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hW : IsBlockPositive W) :
    have hD : 2 ≤ Fintype.card (Fin 2 × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; omega
    let μ₁ := eigNegPart hW.1 ⟨0, by omega⟩
    let μ₂ := eigNegPart hW.1 ⟨1, by omega⟩
    quadQmInv 2 μ₁ μ₂ ≤ 4 * (negPartTrace hW.1) ^ 2 ∧
    4 * (negPartTrace hW.1) ^ 2 ≤ W.trace.re ^ 2 := by
  have hD : 2 ≤ Fintype.card (Fin 2 × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  dsimp only
  set μ₁ : ℝ := eigNegPart hW.1 ⟨0, by omega⟩
  set μ₂ : ℝ := eigNegPart hW.1 ⟨1, by omega⟩
  have hμ1_nn : 0 ≤ μ₁ := le_max_left _ _
  have hμ2_nn : 0 ≤ μ₂ := le_max_left _ _
  have hsum_le_neg : μ₁ + μ₂ ≤ negPartTrace hW.1 := by
    let e := Fintype.equivFin (Fin 2 × Fin n)
    let r0 : Fin (Fintype.card (Fin 2 × Fin n)) := ⟨0, by omega⟩
    let r1 : Fin (Fintype.card (Fin 2 × Fin n)) := ⟨1, by omega⟩
    have hne : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
    have hneg_eq : negPartTrace hW.1 = ∑ r : Fin (Fintype.card (Fin 2 × Fin n)), eigNegPart hW.1 r := by
      unfold negPartTrace eigNegPart eigAsc
      let σ := (Tuple.sort (hW.1.eigenvalues ∘ e.symm)).trans e.symm
      exact (Equiv.sum_comp σ (fun p => max 0 (-hW.1.eigenvalues p))).symm
    rw [hneg_eq]
    have hpair : eigNegPart hW.1 r0 + eigNegPart hW.1 r1 =
        ∑ r ∈ ({r0, r1} : Finset _), eigNegPart hW.1 r := (Finset.sum_pair hne).symm
    rw [show μ₁ + μ₂ = eigNegPart hW.1 r0 + eigNegPart hW.1 r1 from rfl, hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun r _ _ => le_max_left _ _)
  have h1 : quadQmInv 2 μ₁ μ₂ ≤ 4 * (negPartTrace hW.1) ^ 2 := by
    have hq : quadQmInv 2 μ₁ μ₂ = 4 * (μ₁ ^ 2 + μ₁ * μ₂ + μ₂ ^ 2) := by
      unfold quadQmInv; norm_num; ring
    rw [hq]
    nlinarith [mul_nonneg hμ1_nn hμ2_nn]
  have h2 : 4 * (negPartTrace hW.1) ^ 2 ≤ W.trace.re ^ 2 := by
    have hcas := blockPositive_negPartTrace_le hW
    have hnn : 0 ≤ negPartTrace hW.1 := Finset.sum_nonneg fun p _ => le_max_left _ _
    have hWtr0 : 0 ≤ W.trace.re := by
      have h1' : W.trace.re = ∑ i : Fin 2, (block W i i).trace.re := by
        simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
      rw [h1']
      exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
    norm_num at hcas
    nlinarith
  exact ⟨h1, h2⟩

theorem dominance_m2_primal {w₁ w₂ : ℝ} (_h12 : w₂ ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hq : quadQm 2 w₁ w₂ ≤ 1) :
    w₁ ≤ 2 := by
  have hid : quadQm 2 w₁ w₂ = (1 / 4 : ℝ) * w₁ ^ 2 + (1 / 3 : ℝ) * (w₂ - (1 / 2 : ℝ) * w₁) ^ 2 := by
    unfold quadQm; norm_num; ring
  rw [hid] at hq
  nlinarith [sq_nonneg (w₂ - (1 / 2 : ℝ) * w₁)]

/-- **Proposition 2 (`prop:dominance`), Part 2 (`m ≥ 5`):**
    (a) For `5 ≤ m ≤ n` and every nonzero `W ∈ W_{m,n}`, `(μ^-)^T Q_m^{-1} μ^- < (Tr W)^2`
        (strictly implied by Vidal–Tarrach `μ_1^- ≤ (1/2) Tr(W)`).
    (b) For `m ≥ 5` and `w₁ ≥ w₂ ≥ 0`, `wᵀ Q_m w ≤ 1 → w₁ + w₂ < 2`
        (strictly inside the Vidal–Tarrach simplex `λ_D > (D + 2)^{-1}`). -/
theorem dominance_m_ge_5_dual {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n)
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : IsBlockPositive W)
    (hW_ne : W ≠ 0) :
    have hD : 2 ≤ Fintype.card (Fin m × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
    quadQmInv m (eigNegPart hW.1 ⟨0, by omega⟩) (eigNegPart hW.1 ⟨1, by omega⟩) <
      W.trace.re ^ 2 := by
  have hD : 2 ≤ Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  let r0 : Fin (Fintype.card (Fin m × Fin n)) := ⟨0, by omega⟩
  let r1 : Fin (Fintype.card (Fin m × Fin n)) := ⟨1, by omega⟩
  set μ₁ : ℝ := eigNegPart hW.1 r0
  set μ₂ : ℝ := eigNegPart hW.1 r1
  change quadQmInv m μ₁ μ₂ < W.trace.re ^ 2
  have hWtr_pos : 0 < W.trace.re := by
    have hWtr0 : 0 ≤ W.trace.re := by
      have h1 : W.trace.re = ∑ i : Fin m, (block W i i).trace.re := by
        simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
      rw [h1]
      exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
    refine lt_of_le_of_ne hWtr0 (fun h0 => hW_ne ?_)
    have htn : traceNorm W ≤ 0 := by
      have := blockPositive_traceNorm_le hW
      rw [← h0, mul_zero] at this; exact this
    rw [traceNorm_isHermitian hW.1] at htn
    have heig0 : ∀ p, hW.1.eigenvalues p = 0 := fun p => by
      have h1 : |hW.1.eigenvalues p| ≤ 0 :=
        le_trans (Finset.single_le_sum (f := fun q => |hW.1.eigenvalues q|)
          (fun q _ => abs_nonneg _) (Finset.mem_univ p)) htn
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have hspec : W = (hW.1.eigenvectorUnitary : Matrix _ _ ℂ) *
        Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) *
        (hW.1.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hW.1.spectral_theorem
    have hdiag0 : Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) = 0 := by
      ext p q; by_cases h : p = q <;> simp [h, heig0]
    rw [hspec, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hvt : μ₁ ≤ (1 / 2 : ℝ) * W.trace.re := by
    have h1 := vidal_tarrach_mu1_neg (by omega) hmn hW
    linarith
  have hμ2_le : μ₂ ≤ μ₁ := by
    dsimp [μ₁, μ₂]; unfold eigNegPart
    have hmono := eigAsc_monotone hW.1 (show r0 ≤ r1 by simp [r0, r1])
    exact max_le_max_left 0 (by linarith)
  have hμ1_nn : 0 ≤ μ₁ := le_max_left _ _
  have hμ2_nn : 0 ≤ μ₂ := le_max_left _ _
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hfrac : (m : ℝ) * ((m : ℝ) + 1) / (2 * ((m : ℝ) - 1) ^ 2) ≤ 15 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 15 * (2 * ((m : ℝ) - 1) ^ 2) - 16 * ((m : ℝ) * ((m : ℝ) + 1)) =
        2 * ((m : ℝ) - 5) * (7 * (m : ℝ) - 3) := by ring
    nlinarith
  have hq_le : quadQmInv m μ₁ μ₂ ≤
      (m : ℝ) * ((m : ℝ) + 1) / (2 * ((m : ℝ) - 1) ^ 2) * W.trace.re ^ 2 := by
    unfold quadQmInv
    have h1 : (m : ℝ) * (μ₁ ^ 2 + μ₂ ^ 2) + 2 * μ₁ * μ₂ ≤
        (2 * (m : ℝ) + 2) * ((1 / 2 : ℝ) * W.trace.re) ^ 2 := by
      have hsq1 : μ₁ ^ 2 ≤ ((1 / 2 : ℝ) * W.trace.re) ^ 2 := by nlinarith
      have hsq2 : μ₂ ^ 2 ≤ ((1 / 2 : ℝ) * W.trace.re) ^ 2 := by nlinarith
      have hprod : μ₁ * μ₂ ≤ ((1 / 2 : ℝ) * W.trace.re) ^ 2 := by nlinarith
      nlinarith
    have h2 : (m : ℝ) / ((m : ℝ) - 1) ^ 2 * ((m : ℝ) * (μ₁ ^ 2 + μ₂ ^ 2) + 2 * μ₁ * μ₂) ≤
        (m : ℝ) / ((m : ℝ) - 1) ^ 2 * ((2 * (m : ℝ) + 2) * ((1 / 2 : ℝ) * W.trace.re) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hrhs : (m : ℝ) / ((m : ℝ) - 1) ^ 2 * ((2 * (m : ℝ) + 2) * ((1 / 2 : ℝ) * W.trace.re) ^ 2) =
        (m : ℝ) * ((m : ℝ) + 1) / (2 * ((m : ℝ) - 1) ^ 2) * W.trace.re ^ 2 := by
      field_simp [hm1_pos.ne']
    linarith
  have hstrict : (m : ℝ) * ((m : ℝ) + 1) / (2 * ((m : ℝ) - 1) ^ 2) * W.trace.re ^ 2 < W.trace.re ^ 2 := by
    nlinarith only [hfrac, sq_pos_of_pos hWtr_pos]
  linarith only [hq_le, hstrict]

theorem dominance_m_ge_5_primal {m : ℕ} (hm : 5 ≤ m) {w₁ w₂ : ℝ}
    (hq : quadQm m w₁ w₂ ≤ 1) :
    w₁ + w₂ < 2 := by
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  -- `(w₁ + w₂)^2 ≤ (1ᵀ Q_m^{-1} 1) * (wᵀ Q_m w) = (2m(m+1)/(m-1)^2) * (wᵀ Q_m w) ≤ 15/4 < 4`
  have hcs : (w₁ + w₂) ^ 2 ≤ (2 * (m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1) ^ 2) * quadQm m w₁ w₂ := by
    unfold quadQm
    have hid : (2 * (m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1) ^ 2) *
        (((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂)) -
        (w₁ + w₂) ^ 2 =
        ((m : ℝ) + 1) / ((m : ℝ) - 1) * (w₁ - w₂) ^ 2 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos' : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp [hm_pos.ne', hm1_pos.ne', hm1_pos'.ne']; ring
    have hnn : 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) - 1) * (w₁ - w₂) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  have hfrac : 2 * (m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1) ^ 2 ≤ 15 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 15 * ((m : ℝ) - 1) ^ 2 - 4 * (2 * (m : ℝ) * ((m : ℝ) + 1)) =
        ((m : ℝ) - 5) * (7 * (m : ℝ) - 3) := by ring
    nlinarith
  have hsq : (w₁ + w₂) ^ 2 ≤ 15 / 4 := by
    have hq_nn : 0 ≤ quadQm m w₁ w₂ := quadQm_nonneg (by omega) w₁ w₂
    nlinarith
  nlinarith

/-- **Proposition 2 (`prop:dominance`), Part 3a (`m = 3` Dual):**
    For `n ≥ 3` and every nonzero `W ∈ W_{3,n}`, `(μ^-)^T Q_3^{-1} μ^- < (Tr W)^2`
    (strictly implied by Vidal–Tarrach + Theorem 2(b)). -/
theorem dominance_m3_dual {n : ℕ} (hn : 3 ≤ n)
    {W : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ} (hW : IsBlockPositive W)
    (hW_ne : W ≠ 0) :
    have hD : 2 ≤ Fintype.card (Fin 3 × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; omega
    quadQmInv 3 (eigNegPart hW.1 ⟨0, by omega⟩) (eigNegPart hW.1 ⟨1, by omega⟩) <
      W.trace.re ^ 2 := by
  have hD : 2 ≤ Fintype.card (Fin 3 × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  let r0 : Fin (Fintype.card (Fin 3 × Fin n)) := ⟨0, by omega⟩
  let r1 : Fin (Fintype.card (Fin 3 × Fin n)) := ⟨1, by omega⟩
  set μ₁ : ℝ := eigNegPart hW.1 r0
  set μ₂ : ℝ := eigNegPart hW.1 r1
  change quadQmInv 3 μ₁ μ₂ < W.trace.re ^ 2
  have hWtr_pos : 0 < W.trace.re := by
    have hWtr0 : 0 ≤ W.trace.re := by
      have h1 : W.trace.re = ∑ i : Fin 3, (block W i i).trace.re := by
        simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
      rw [h1]
      exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
    refine lt_of_le_of_ne hWtr0 (fun h0 => hW_ne ?_)
    have htn : traceNorm W ≤ 0 := by
      have := blockPositive_traceNorm_le hW
      rw [← h0, mul_zero] at this; exact this
    rw [traceNorm_isHermitian hW.1] at htn
    have heig0 : ∀ p, hW.1.eigenvalues p = 0 := fun p => by
      have h1 : |hW.1.eigenvalues p| ≤ 0 :=
        le_trans (Finset.single_le_sum (f := fun q => |hW.1.eigenvalues q|)
          (fun q _ => abs_nonneg _) (Finset.mem_univ p)) htn
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have hspec : W = (hW.1.eigenvectorUnitary : Matrix _ _ ℂ) *
        Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) *
        (hW.1.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hW.1.spectral_theorem
    have hdiag0 : Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) = 0 := by
      ext p q; by_cases h : p = q <;> simp [h, heig0]
    rw [hspec, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hvt : μ₁ ≤ (1 / 2 : ℝ) * W.trace.re := by
    have h1 := vidal_tarrach_mu1_neg (m := 3) (n := n) (by omega) hn hW
    linarith
  have hfb : μ₁ + μ₂ ≤ (Real.sqrt 51 / 9) * W.trace.re := (qutrit_mu1_add_mu2_neg_le hn hW).1
  have hμ2_le : μ₂ ≤ μ₁ := by
    dsimp [μ₁, μ₂]; unfold eigNegPart
    have hmono := eigAsc_monotone hW.1 (show r0 ≤ r1 by simp [r0, r1])
    exact max_le_max_left 0 (by linarith)
  have hμ1_nn : 0 ≤ μ₁ := le_max_left _ _
  have hμ2_nn : 0 ≤ μ₂ := le_max_left _ _
  -- Normalize `x = μ₁ / Tr(W)`, `y = μ₂ / Tr(W)`
  let x : ℝ := μ₁ / W.trace.re
  let y : ℝ := μ₂ / W.trace.re
  let s : ℝ := Real.sqrt 51 / 9
  have hx0 : 0 ≤ x := div_nonneg hμ1_nn hWtr_pos.le
  have hy0 : 0 ≤ y := div_nonneg hμ2_nn hWtr_pos.le
  have hyx : y ≤ x := div_le_div_of_nonneg_right hμ2_le hWtr_pos.le
  have hx_half : x ≤ 1 / 2 := (div_le_iff₀ hWtr_pos).mpr (by linarith)
  have hxy_s : x + y ≤ s := by
    dsimp [x, y]
    rw [← add_div]
    exact (div_le_iff₀ hWtr_pos).mpr (by dsimp [s]; linarith)
  have hs_gt : (7 / 9 : ℝ) < s := by
    dsimp [s]
    have : (7 : ℝ) < Real.sqrt 51 := by
      have : (7 : ℝ) ^ 2 < 51 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 51 by norm_num), Real.sqrt_nonneg 51]
    linarith
  have hs_sq : s ^ 2 = 51 / 81 := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  -- `Q_3^{-1}(x, y) = (3/4)(3x^2 + 2xy + 3y^2) ≤ (3/4)(3s^2 - 2s + 1) = (13 - √51)/6 < 1`
  have hq_norm : (3 / 4 : ℝ) * (3 * x ^ 2 + 2 * x * y + 3 * y ^ 2) < 1 := by
    -- Rewrite `3x^2 + 2xy + 3y^2 = 2(x + y)^2 + (x - y)^2`
    -- Since `0 ≤ x - y ≤ 2x - (x + y)`... even simpler:
    -- `3x^2 + 2xy + 3y^2 ≤ 3(1/2)^2 + 2(1/2)(s - 1/2) + 3(s - 1/2)^2` when `x + y ≤ s` and `x ≤ 1/2`?
    -- Check: `f(x, y) = 3x^2 + 2xy + 3y^2`. Fixing `u = x + y ≤ s`, `f = 2u^2 + (x - y)^2`.
    -- Since `0 ≤ x - y ≤ min(u, 1 - u)` (as `y ≥ 0 ⇒ x - y ≤ u` and `x ≤ 1/2 ⇒ x - y = 2x - u ≤ 1 - u`):
    -- If `u ≤ 1/2`: `f ≤ 2u^2 + u^2 = 3u^2 ≤ 3/4 < 4/3`.
    -- If `1/2 < u ≤ s`: `f ≤ 2u^2 + (1 - u)^2 = 3u^2 - 2u + 1`, which is increasing on `[1/3, ∞)`,
    -- so `≤ 3s^2 - 2s + 1`!
    by_cases hu : x + y ≤ 1 / 2
    · have h1 : 3 * x ^ 2 + 2 * x * y + 3 * y ^ 2 ≤ 3 * (x + y) ^ 2 := by nlinarith
      nlinarith
    · push Not at hu
      have hdiff : x - y ≤ 1 - (x + y) := by linarith
      have hdiff_nn : 0 ≤ x - y := by linarith
      have h1 : 3 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = 2 * (x + y) ^ 2 + (x - y) ^ 2 := by ring
      have h2 : (x - y) ^ 2 ≤ (1 - (x + y)) ^ 2 := by nlinarith
      have h3 : 2 * (x + y) ^ 2 + (1 - (x + y)) ^ 2 ≤ 3 * s ^ 2 - 2 * s + 1 := by
        have hid : (3 * s ^ 2 - 2 * s + 1) - (2 * (x + y) ^ 2 + (1 - (x + y)) ^ 2) =
            (s - (x + y)) * (3 * (s + (x + y)) - 2) := by ring
        nlinarith
      nlinarith [hs_sq, hs_gt]
  have hscale : quadQmInv 3 μ₁ μ₂ =
      ((3 / 4 : ℝ) * (3 * x ^ 2 + 2 * x * y + 3 * y ^ 2)) * W.trace.re ^ 2 := by
    unfold quadQmInv; dsimp [x, y]
    field_simp [hWtr_pos.ne']; ring
  rw [hscale]
  nlinarith only [hq_norm, sq_pos_of_pos hWtr_pos]

/-- **Proposition 2 (`prop:dominance`), Part 3b (`m = 3` Primal):**
    For `w₁ ≥ w₂ ≥ 0` with `wᵀ Q_3 w ≤ 1`:
    1. `(1/2) w₁ + (√51/9 - 1/2) w₂ < 1`, and
    2. For every `n ≥ 3`, the two-spike spectrum `λ(w₁, w₂)` is a convex combination of
       the maximally mixed state `λ(0, 0)`, the Vidal–Tarrach extreme point `λ(2, 0)`,
       and `λ_FB^{(3,n)} = λ(s⁻¹, s⁻¹)` (with strictly positive weight on `λ(0, 0)`). -/
theorem dominance_m3_primal {n : ℕ} (hn : 3 ≤ n) {w₁ w₂ : ℝ}
    (h12 : w₂ ≤ w₁) (hw₂ : 0 ≤ w₂) (hq : quadQm 3 w₁ w₂ ≤ 1) :
    let s : ℝ := Real.sqrt 51 / 9
    let t : ℝ := 3 * Real.sqrt 51 / 17
    ((1 / 2 : ℝ) * w₁ + (s - 1 / 2) * w₂ < 1) ∧
    ∃ (c₀ c₁ c₂ : ℝ), 0 < c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
      let denom := (3 * n : ℝ) + w₁ + w₂
      twoSpikeMat 3 n ((1 + w₁) / denom) ((1 + w₂) / denom) (1 / denom) =
        (c₀ : ℂ) • twoSpikeMat 3 n (1 / (3 * n : ℝ)) (1 / (3 * n : ℝ)) (1 / (3 * n : ℝ)) +
        (c₁ : ℂ) • twoSpikeMat 3 n (3 / ((3 * n : ℝ) + 2)) (1 / ((3 * n : ℝ) + 2)) (1 / ((3 * n : ℝ) + 2)) +
        (c₂ : ℂ) • twoSpikeMat 3 n ((1 + t) / ((3 * n : ℝ) + 2 * t)) ((1 + t) / ((3 * n : ℝ) + 2 * t))
          (1 / ((3 * n : ℝ) + 2 * t)) := by
  intro s t
  have hs_gt : (7 / 9 : ℝ) < s := by
    dsimp [s]
    have : (7 : ℝ) < Real.sqrt 51 := by
      have : (7 : ℝ) ^ 2 < 51 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 51 by norm_num), Real.sqrt_nonneg 51]
    linarith
  have hs_sq : s ^ 2 = 51 / 81 := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hts : t * s = 1 := by
    dsimp [t, s]
    have h51 : Real.sqrt 51 * Real.sqrt 51 = 51 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  -- Step 1: `(1/2) w₁ + (s - 1/2) w₂ < 1` via Cauchy–Schwarz in `Q_3`
  have hlin_lt : (1 / 2 : ℝ) * w₁ + (s - 1 / 2) * w₂ < 1 := by
    have hcs : ((1 / 2 : ℝ) * w₁ + (s - 1 / 2) * w₂) ^ 2 ≤
        quadQm 3 w₁ w₂ * quadQmInv 3 (1 / 2) (s - 1 / 2) := by
      unfold quadQm quadQmInv
      have hid : (((3 : ℝ) - 1) / ((3 : ℝ) * ((3 : ℝ) + 1)) * ((3 : ℝ) * (w₁ ^ 2 + w₂ ^ 2) - 2 * w₁ * w₂)) *
          ((3 : ℝ) / ((3 : ℝ) - 1) ^ 2 * ((3 : ℝ) * ((1 / 2 : ℝ) ^ 2 + (s - 1 / 2) ^ 2) +
            2 * (1 / 2) * (s - 1 / 2))) -
          ((1 / 2 : ℝ) * w₁ + (s - 1 / 2) * w₂) ^ 2 =
          (1 / 8 : ℝ) * (w₁ * (1 / 2 + 3 * (s - 1 / 2)) - w₂ * (3 * (1 / 2) + (s - 1 / 2))) ^ 2 := by ring
      nlinarith [sq_nonneg (w₁ * (1 / 2 + 3 * (s - 1 / 2)) - w₂ * (3 * (1 / 2) + (s - 1 / 2)))]
    have hqinv : quadQmInv 3 (1 / 2) (s - 1 / 2) < 1 := by
      unfold quadQmInv
      push_cast
      have hid : (3 : ℝ) / (3 - 1) ^ 2 * (3 * ((1 / 2 : ℝ) ^ 2 + (s - 1 / 2) ^ 2) +
          2 * (1 / 2) * (s - 1 / 2)) = (3 / 4 : ℝ) * (3 * s ^ 2 - 2 * s + 1) := by ring
      rw [hid]; nlinarith [hs_sq, hs_gt]
    have hqinv_nn : 0 ≤ quadQmInv 3 (1 / 2) (s - 1 / 2) := quadQmInv_nonneg (by omega) _ _
    have hsq : ((1 / 2 : ℝ) * w₁ + (s - 1 / 2) * w₂) ^ 2 < 1 := by nlinarith
    nlinarith
  refine ⟨hlin_lt, ?_⟩
  -- Step 2: Projective convex combination weights
  let α₁ : ℝ := (w₁ - w₂) / 2
  let α₂ : ℝ := s * w₂
  let α₀ : ℝ := 1 - α₁ - α₂
  have hα₁ : 0 ≤ α₁ := by dsimp [α₁]; linarith
  have hα₂ : 0 ≤ α₂ := by dsimp [α₂]; exact mul_nonneg (by linarith) hw₂
  have hα₀ : 0 < α₀ := by
    have : α₁ + α₂ = (1 / 2 : ℝ) * w₁ + (s - 1 / 2) * w₂ := by dsimp [α₁, α₂]; ring
    dsimp [α₀]; linarith
  let D : ℝ := (3 * n : ℝ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let denom : ℝ := D + w₁ + w₂
  have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
  let c₀ : ℝ := α₀ * D / denom
  let c₁ : ℝ := α₁ * (D + 2) / denom
  let c₂ : ℝ := α₂ * (D + 2 * t) / denom
  have hc₀ : 0 < c₀ := div_pos (mul_pos hα₀ hD_pos) hdenom_pos
  have hc₁ : 0 ≤ c₁ := div_nonneg (mul_nonneg hα₁ (by linarith)) hdenom_pos.le
  have hc₂ : 0 ≤ c₂ := div_nonneg (mul_nonneg hα₂ (by linarith)) hdenom_pos.le
  have hw_comb1 : 2 * α₁ + t * α₂ = w₁ := by
    dsimp [α₁, α₂]
    have : t * (s * w₂) = (t * s) * w₂ := by ring
    rw [this, hts, one_mul]; ring
  have hw_comb2 : t * α₂ = w₂ := by
    dsimp [α₂]
    have : t * (s * w₂) = (t * s) * w₂ := by ring
    rw [this, hts, one_mul]
  have hcsum : c₀ + c₁ + c₂ = 1 := by
    dsimp [c₀, c₁, c₂]
    have hnum : α₀ * D + α₁ * (D + 2) + α₂ * (D + 2 * t) = denom := by
      have : α₀ + α₁ + α₂ = 1 := by dsimp [α₀]; ring
      dsimp [denom]
      linear_combination D * this + hw_comb1 + hw_comb2
    rw [← add_div, ← add_div, hnum, div_self hdenom_pos.ne']
  refine ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, ?_⟩
  ext p q
  simp only [twoSpikeMat, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, twoSpikeVec]
    have hD2_ne : D + 2 ≠ 0 := by linarith
    have hD2t_ne : D + 2 * t ≠ 0 := by linarith
    split_ifs
    · -- r = 0: `(1 + w₁)/denom = c₀/D + 3 c₁/(D+2) + (1+t) c₂/(D+2t)`
      have hreal : (1 + w₁) / denom =
          c₀ * (1 / D) + c₁ * (3 / (D + 2)) + c₂ * ((1 + t) / (D + 2 * t)) := by
        dsimp [c₀, c₁, c₂]
        have h1 : α₀ * D / denom * (1 / D) = α₀ / denom := by field_simp [hD_pos.ne', hdenom_pos.ne']
        have h2 : α₁ * (D + 2) / denom * (3 / (D + 2)) = 3 * α₁ / denom := by
          field_simp [hD2_ne, hdenom_pos.ne']
        have h3 : α₂ * (D + 2 * t) / denom * ((1 + t) / (D + 2 * t)) = (1 + t) * α₂ / denom := by
          field_simp [hD2t_ne, hdenom_pos.ne']
        rw [h1, h2, h3, ← add_div, ← add_div]
        congr 1
        have : α₀ + α₁ + α₂ = 1 := by dsimp [α₀]; ring
        linear_combination -this - hw_comb1
      have hcast := congrArg Complex.ofReal hreal
      simp only [D, denom, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hcast ⊢
      exact hcast
    · -- r = 1: `(1 + w₂)/denom = c₀/D + c₁/(D+2) + (1+t) c₂/(D+2t)`
      have hreal : (1 + w₂) / denom =
          c₀ * (1 / D) + c₁ * (1 / (D + 2)) + c₂ * ((1 + t) / (D + 2 * t)) := by
        dsimp [c₀, c₁, c₂]
        have h1 : α₀ * D / denom * (1 / D) = α₀ / denom := by field_simp [hD_pos.ne', hdenom_pos.ne']
        have h2 : α₁ * (D + 2) / denom * (1 / (D + 2)) = α₁ / denom := by
          field_simp [hD2_ne, hdenom_pos.ne']
        have h3 : α₂ * (D + 2 * t) / denom * ((1 + t) / (D + 2 * t)) = (1 + t) * α₂ / denom := by
          field_simp [hD2t_ne, hdenom_pos.ne']
        rw [h1, h2, h3, ← add_div, ← add_div]
        congr 1
        have : α₀ + α₁ + α₂ = 1 := by dsimp [α₀]; ring
        linear_combination -this - hw_comb2
      have hcast := congrArg Complex.ofReal hreal
      simp only [D, denom, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hcast ⊢
      exact hcast
    · -- r ≥ 2: `1/denom = c₀/D + c₁/(D+2) + c₂/(D+2t)`
      have hreal : 1 / denom =
          c₀ * (1 / D) + c₁ * (1 / (D + 2)) + c₂ * (1 / (D + 2 * t)) := by
        dsimp [c₀, c₁, c₂]
        have h1 : α₀ * D / denom * (1 / D) = α₀ / denom := by field_simp [hD_pos.ne', hdenom_pos.ne']
        have h2 : α₁ * (D + 2) / denom * (1 / (D + 2)) = α₁ / denom := by
          field_simp [hD2_ne, hdenom_pos.ne']
        have h3 : α₂ * (D + 2 * t) / denom * (1 / (D + 2 * t)) = α₂ / denom := by
          field_simp [hD2t_ne, hdenom_pos.ne']
        rw [h1, h2, h3, ← add_div, ← add_div]
        congr 1
        dsimp [α₀]; ring
      have hcast := congrArg Complex.ofReal hreal
      simp only [D, denom, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hcast ⊢
      exact hcast
  · simp [hpq]

end Proposition2

end InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds
