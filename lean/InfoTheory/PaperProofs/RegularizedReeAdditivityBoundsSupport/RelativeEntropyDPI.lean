import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyConvexity
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.QuditBell

/-!
# Operator Monotonicity of `log` and Data Processing Inequalities for `qRelEnt`

Builds on `RelativeEntropyConvexity` (joint convexity of `qRelEnt`) and `QuditBell` (`weylOp`)
to prove:
1. **Operator monotonicity of `log` (`trace_mul_matLog_mono`, `qRelEnt_mono_right`)**:
   `0 ≤ σ₁ ≤ σ₂ → D(ρ ‖ σ₂) ≤ D(ρ ‖ σ₁)`.
2. **Partial-trace DPI (`qRelEnt_partialTraceRight_le`)** via the discrete Heisenberg–Weyl twirl.
3. **Isometry invariance (`qRelEnt_isometry_conj`)** and **General CPTP Kraus DPI (`qRelEnt_kraus_le`)**.
4. **Pinching DPI (`qRelEnt_pinching_le`)** and **Binary measurement DPI (`qRelEnt_binary_measurement_le`)**
   (Eq. (2) of `main.tex`).
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section RelativeEntropyDPI

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! ### Section 1: Operator Monotonicity of `log` (`qRelEnt_mono_right`) -/

/-- Spectral inverse `A⁻¹` via `matFunc (·⁻¹)` for strictly positive `A`. -/
lemma matFunc_inv_mul {A : Matrix I I ℂ} (hA : IsStrictlyPos A) :
    A * matFunc (·⁻¹) A = 1 ∧ matFunc (·⁻¹) A * A = 1 := by
  have hAH := hA.isHermitian
  let U : Matrix I I ℂ := hAH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hAH
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hAH
  have hspec := spectral_decomp_mat hAH
  have hinv := matFunc_eq_of_isHermitian (·⁻¹) hAH
  constructor
  · calc A * matFunc (·⁻¹) A
        = (U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (((hAH.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ) := by
          conv_lhs => arg 1; rw [hspec]
          rw [hinv]
      _ = U * (Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (((hAH.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (((hAH.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
          rw [hU'U, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
            rw [mul_inv_cancel₀ (hA.eigenvalues_pos i).ne', Complex.ofReal_one]
          · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  · calc matFunc (·⁻¹) A * A
        = (U * Matrix.diagonal (fun i => (((hAH.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ) := by
          rw [hinv]
          conv_lhs => arg 2; rw [hspec]
      _ = U * (Matrix.diagonal (fun i => (((hAH.eigenvalues i)⁻¹ : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (((hAH.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ))) * Uᴴ := by
          rw [hU'U, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
            rw [inv_mul_cancel₀ (hA.eigenvalues_pos i).ne', Complex.ofReal_one]
          · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hUU']

/-- Multiplicativity of spectral functional calculus: `f(A) * g(A) = (f * g)(A)`. -/
lemma matFunc_mul_matFunc (f g : ℝ → ℝ) {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    matFunc f A * matFunc g A = matFunc (fun x => f x * g x) A := by
  rw [matFunc_eq_of_isHermitian f hA, matFunc_eq_of_isHermitian g hA,
      matFunc_eq_of_isHermitian (fun x => f x * g x) hA]
  let U : Matrix I I ℂ := hA.eigenvectorUnitary
  calc U * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
          Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ))) * Uᴴ := by
        rw [eigenvectorUnitary_mul_left hA, Matrix.mul_one]
    _ = _ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; by_cases h : i = j
        · subst h; simp [Complex.ofReal_mul]
        · simp [h]

/-- Operator antitonicity of matrix inverse: `0 < A ≤ B → B⁻¹ ≤ A⁻¹`. -/
lemma inv_antitone_strictlyPos {A B : Matrix I I ℂ}
    (hA : IsStrictlyPos A) (hB : IsStrictlyPos B) (hle : (B - A).PosSemidef) :
    (matFunc (·⁻¹) A - matFunc (·⁻¹) B).PosSemidef := by
  have hAH := hA.isHermitian
  let S : Matrix I I ℂ := matFunc Real.sqrt A
  let Sinv : Matrix I I ℂ := matFunc (fun x => (Real.sqrt x)⁻¹) A
  have hSinvH : Sinv.IsHermitian := by
    dsimp only [Sinv]
    rw [Matrix.IsHermitian, matFunc_eq_of_isHermitian _ hAH]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.diagonal_conjTranspose]
    congr 2
  have hSS : S * S = A := by
    dsimp only [S]
    rw [matFunc_mul_matFunc _ _ hAH, matFunc_eq_of_isHermitian _ hAH]
    conv_rhs => rw [spectral_decomp_mat hAH]
    congr 2; congr 1; funext i
    rw [Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
  have hSinvS : Sinv * S = 1 := by
    dsimp only [Sinv, S]
    rw [matFunc_mul_matFunc _ _ hAH, matFunc_eq_of_isHermitian _ hAH]
    have hdiag : Matrix.diagonal (fun i => (((Real.sqrt (hAH.eigenvalues i))⁻¹ * Real.sqrt (hAH.eigenvalues i) : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne', Complex.ofReal_one]
      · simp [h]
    rw [hdiag, Matrix.mul_one, eigenvectorUnitary_mul_right hAH]
  have hSSinv : S * Sinv = 1 := mul_eq_one_comm.mp hSinvS
  have hSinv2 : Sinv * Sinv = matFunc (·⁻¹) A := by
    dsimp only [Sinv]
    rw [matFunc_mul_matFunc _ _ hAH, matFunc_eq_of_isHermitian _ hAH, matFunc_eq_of_isHermitian _ hAH]
    congr 2; congr 1; funext i
    rw [← mul_inv, Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
  let M : Matrix I I ℂ := Sinv * B * Sinv
  have hM_ge_one : (M - 1).PosSemidef := by
    have h1 : M - 1 = Sinv * (B - A) * Sinvᴴ := by
      rw [hSinvH.eq, Matrix.mul_sub, Matrix.sub_mul, ← hSS]
      have : Sinv * (S * S) * Sinv = 1 := by
        calc Sinv * (S * S) * Sinv = (Sinv * S) * (S * Sinv) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hSinvS, hSSinv, Matrix.one_mul]
      rw [this]
    rw [h1]
    exact hle.mul_mul_conjTranspose_same Sinv
  have hM_pos : IsStrictlyPos M := by
    have h2 : M = (M - 1) + ((1 : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by simp
    rw [h2]
    exact posSemidef_add_smul_one_strictlyPos hM_ge_one one_pos
  have hMH := hM_pos.isHermitian
  have hMinv_le_one : (1 - matFunc (·⁻¹) M).PosSemidef := by
    have h1 : 1 - matFunc (·⁻¹) M =
        (hMH.eigenvectorUnitary : Matrix I I ℂ) *
          Matrix.diagonal (fun i => ((1 - (hMH.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
          (hMH.eigenvectorUnitary : Matrix I I ℂ)ᴴ := by
      rw [matFunc_eq_of_isHermitian _ hMH]
      let V := (hMH.eigenvectorUnitary : Matrix I I ℂ)
      calc (1 : Matrix I I ℂ) - V * Matrix.diagonal (fun i => (((hMH.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Vᴴ
          = V * (1 - Matrix.diagonal (fun i => (((hMH.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Vᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, eigenvectorUnitary_mul_right hMH]
        _ = _ := by
            congr 2; ext a b; by_cases h : a = b
            · subst h; simp [Complex.ofReal_sub]
            · simp [h]
    rw [h1]
    have hdiag_pos : (Matrix.diagonal (fun i => ((1 - (hMH.eigenvalues i)⁻¹ : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      refine Complex.zero_le_real.mpr ?_
      have hev_ge_one : 1 ≤ hMH.eigenvalues i := by
        let u : I → ℂ := fun k => (hMH.eigenvectorUnitary : Matrix I I ℂ) k i
        have hu_norm : star u ⬝ᵥ u = 1 := eigenvec_norm_one hMH i
        have hMu : M.mulVec u = (hMH.eigenvalues i : ℂ) • u := eigenvec_mulVec hMH i
        have hnn : 0 ≤ (star u ⬝ᵥ (M - 1).mulVec u).re := hM_ge_one.re_dotProduct_nonneg u
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hMu, dotProduct_smul, hu_norm,
          smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hnn
        linarith
      linarith [inv_le_one_of_one_le₀ hev_ge_one]
    exact hdiag_pos.mul_mul_conjTranspose_same _
  have hMinv_eq : Sinv * matFunc (·⁻¹) M * Sinv = matFunc (·⁻¹) B := by
    have hBM : B * (Sinv * matFunc (·⁻¹) M * Sinv) = 1 := by
      calc B * (Sinv * matFunc (·⁻¹) M * Sinv)
          = (S * Sinv) * B * (Sinv * matFunc (·⁻¹) M * Sinv) := by rw [hSSinv, Matrix.one_mul]
        _ = S * (M * matFunc (·⁻¹) M) * Sinv := by simp only [M, Matrix.mul_assoc]
        _ = S * 1 * Sinv := by rw [(matFunc_inv_mul hM_pos).1]
        _ = 1 := by rw [Matrix.mul_one, hSSinv]
    calc Sinv * matFunc (·⁻¹) M * Sinv
        = (matFunc (·⁻¹) B * B) * (Sinv * matFunc (·⁻¹) M * Sinv) := by
          rw [(matFunc_inv_mul hB).2, Matrix.one_mul]
      _ = matFunc (·⁻¹) B * (B * (Sinv * matFunc (·⁻¹) M * Sinv)) := by simp only [Matrix.mul_assoc]
      _ = matFunc (·⁻¹) B := by rw [hBM, Matrix.mul_one]
  have hconj : Sinv * (1 - matFunc (·⁻¹) M) * Sinvᴴ = matFunc (·⁻¹) A - matFunc (·⁻¹) B := by
    rw [hSinvH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSinv2, hMinv_eq]
  rw [← hconj]
  exact hMinv_le_one.mul_mul_conjTranspose_same Sinv

/-- Helper: resolvent formula `Tr(ρ (σ + t I)⁻¹).re` in spectral coordinates. -/
private lemma trace_mul_resolvent_re {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : IsStrictlyPos σ) {t : ℝ} (ht : 0 ≤ t) :
    let hρH := hρ.isHermitian
    let hσH := hσ.isHermitian
    let W := (hρH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hσH.eigenvectorUnitary : Matrix I I ℂ)
    (ρ * matFunc (·⁻¹) (σ + (t : ℂ) • 1)).trace.re =
      ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * (hρH.eigenvalues i / (hσH.eigenvalues j + t)) := by
  intro hρH hσH W
  let U : Matrix I I ℂ := hρH.eigenvectorUnitary
  let V : Matrix I I ℂ := hσH.eigenvectorUnitary
  have hVV' : V * Vᴴ = 1 := eigenvectorUnitary_mul_right hσH
  have hσt : IsStrictlyPos (σ + (t : ℂ) • 1) := by
    by_cases ht0 : t = 0
    · simpa [ht0] using hσ
    · exact posSemidef_add_smul_one_strictlyPos hσ.posSemidef (lt_of_le_of_ne ht (Ne.symm ht0))
  have hinv_eq : matFunc (·⁻¹) (σ + (t : ℂ) • 1) =
      V * Matrix.diagonal (fun j => (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) * Vᴴ := by
    have hmul : (σ + (t : ℂ) • 1) *
        (V * Matrix.diagonal (fun j => (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) * Vᴴ) = 1 := by
      have hspec : σ + (t : ℂ) • 1 =
          V * Matrix.diagonal (fun j => ((hσH.eigenvalues j + t : ℝ) : ℂ)) * Vᴴ := by
        have h1 := spectral_decomp_mat hσH
        calc σ + (t : ℂ) • 1
            = V * Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) * Vᴴ + V * ((t : ℂ) • 1) * Vᴴ := by
              rw [← h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV']
          _ = V * (Matrix.diagonal (fun j => (hσH.eigenvalues j : ℂ)) + (t : ℂ) • 1) * Vᴴ := by
              rw [Matrix.mul_add, Matrix.add_mul]
          _ = _ := by
              congr 2; ext a b; by_cases h : a = b
              · subst h; simp [Complex.ofReal_add]
              · simp [h]
      rw [hspec]
      calc V * Matrix.diagonal (fun j => ((hσH.eigenvalues j + t : ℝ) : ℂ)) * Vᴴ *
            (V * Matrix.diagonal (fun j => (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) * Vᴴ)
          = V * (Matrix.diagonal (fun j => ((hσH.eigenvalues j + t : ℝ) : ℂ)) * (Vᴴ * V) *
              Matrix.diagonal (fun j => (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ))) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * 1 * Vᴴ := by
            rw [eigenvectorUnitary_mul_left hσH, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext a b; by_cases h : a = b
            · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
              have hpos : 0 < hσH.eigenvalues a + t := by linarith [hσ.eigenvalues_pos a]
              rw [mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
            · simp [h]
        _ = 1 := by rw [Matrix.mul_one, hVV']
    calc matFunc (·⁻¹) (σ + (t : ℂ) • 1)
        = matFunc (·⁻¹) (σ + (t : ℂ) • 1) *
            ((σ + (t : ℂ) • 1) * (V * Matrix.diagonal (fun j => (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) * Vᴴ)) := by
          rw [hmul, Matrix.mul_one]
      _ = (matFunc (·⁻¹) (σ + (t : ℂ) • 1) * (σ + (t : ℂ) • 1)) *
            (V * Matrix.diagonal (fun j => (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) * Vᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [(matFunc_inv_mul hσt).2, Matrix.one_mul]
  rw [hinv_eq]
  let Dρ := Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))
  let Dt := Matrix.diagonal (fun j => (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ))
  have hcyc : (ρ * (V * Dt * Vᴴ)).trace = (Dρ * W * Dt * Wᴴ).trace := by
    have hspecρ : ρ = U * Dρ * Uᴴ := spectral_decomp_mat hρH
    have hW' : Wᴴ = Vᴴ * U := by dsimp only [W, U, V]; simp [Matrix.conjTranspose_mul]
    calc (ρ * (V * Dt * Vᴴ)).trace
        = (U * (Dρ * Uᴴ * (V * Dt * Vᴴ))).trace := by rw [hspecρ]; simp only [Matrix.mul_assoc]
      _ = ((Dρ * Uᴴ * (V * Dt * Vᴴ)) * U).trace := Matrix.trace_mul_comm _ _
      _ = (Dρ * W * Dt * Wᴴ).trace := by rw [hW']; dsimp only [W, U, V]; simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Dρ, Dt, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hnorm : ((‖W i j‖ ^ 2 : ℝ) : ℂ) = W i j * star (W i j) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrew : (hρH.eigenvalues i : ℂ) * W i j * (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ) * star (W i j) =
      ((‖W i j‖ ^ 2 * (hρH.eigenvalues i / (hσH.eigenvalues j + t)) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, hnorm, div_eq_mul_inv, Complex.ofReal_inv]
    ring
  rw [hrew, Complex.ofReal_re]

/-- **Operator monotonicity of `log`**: `0 < σ₁ ≤ σ₂ → Tr(ρ log₂ σ₁).re ≤ Tr(ρ log₂ σ₂).re`. -/
theorem trace_mul_matLog_mono {ρ σ₁ σ₂ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ₁ : IsStrictlyPos σ₁) (hσ₂ : IsStrictlyPos σ₂)
    (hle : (σ₂ - σ₁).PosSemidef) :
    (ρ * matLog σ₁).trace.re ≤ (ρ * matLog σ₂).trace.re := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htend : ∀ (σ : Matrix I I ℂ) (hσ : IsStrictlyPos σ),
      Tendsto (fun n : ℕ =>
        ∫ t in (0 : ℝ)..((n : ℝ) + 1),
          (ρ.trace.re / (1 + t) - (ρ * matFunc (·⁻¹) (σ + (t : ℂ) • 1)).trace.re))
        atTop (𝓝 (Real.log 2 * (ρ * matLog σ).trace.re)) := by
    intro σ hσ
    have hρH := hρ.isHermitian
    have hσH := hσ.isHermitian
    let U : Matrix I I ℂ := hρH.eigenvectorUnitary
    let V : Matrix I I ℂ := hσH.eigenvectorUnitary
    let W : Matrix I I ℂ := Uᴴ * V
    have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hρH
    have hVV' : V * Vᴴ = 1 := eigenvectorUnitary_mul_right hσH
    have htr_ρ : ρ.trace.re = ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * hρH.eigenvalues i := by
      have h1 : ρ.trace.re = ∑ i : I, hρH.eigenvalues i := by
        rw [hρH.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, overlap_row_sum hU'U hVV' i, one_mul]
    have htr_log : Real.log 2 * (ρ * matLog σ).trace.re =
        ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * (hρH.eigenvalues i * Real.log (hσH.eigenvalues j)) := by
      rw [matLog_eq_of_isHermitian hσH]
      let Dρ := Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))
      let Dσ := Matrix.diagonal (fun j => ((if 0 < hσH.eigenvalues j then log2 (hσH.eigenvalues j) else 0 : ℝ) : ℂ))
      have hcyc : (ρ * (V * Dσ * Vᴴ)).trace = (Dρ * W * Dσ * Wᴴ).trace := by
        have hspecρ : ρ = U * Dρ * Uᴴ := spectral_decomp_mat hρH
        have hW' : Wᴴ = Vᴴ * U := by dsimp only [W, U, V]; simp [Matrix.conjTranspose_mul]
        calc (ρ * (V * Dσ * Vᴴ)).trace
            = (U * (Dρ * Uᴴ * (V * Dσ * Vᴴ))).trace := by rw [hspecρ]; simp only [Matrix.mul_assoc]
          _ = ((Dρ * Uᴴ * (V * Dσ * Vᴴ)) * U).trace := Matrix.trace_mul_comm _ _
          _ = (Dρ * W * Dσ * Wᴴ).trace := by rw [hW']; dsimp only [W, U, V]; simp only [Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Dρ, Dσ, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hnorm : ((‖W i j‖ ^ 2 : ℝ) : ℂ) = W i j * star (W i j) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [if_pos (hσ.eigenvalues_pos j)]
      have hrew : (hρH.eigenvalues i : ℂ) * W i j * ((log2 (hσH.eigenvalues j) : ℝ) : ℂ) * star (W i j) =
          ((‖W i j‖ ^ 2 * (hρH.eigenvalues i * log2 (hσH.eigenvalues j)) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul, hnorm]; ring
      rw [hrew, Complex.ofReal_re, log2]
      field_simp [hlog2_pos.ne']
    rw [htr_log]
    have hfn : (fun n : ℕ =>
        ∫ t in (0 : ℝ)..((n : ℝ) + 1),
          (ρ.trace.re / (1 + t) - (ρ * matFunc (·⁻¹) (σ + (t : ℂ) • 1)).trace.re)) =
        fun n : ℕ => ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
          (hρH.eigenvalues i * (Real.log ((1 + ((n : ℝ) + 1)) / (hσH.eigenvalues j + ((n : ℝ) + 1))) +
            Real.log (hσH.eigenvalues j))) := by
      funext n
      have hle0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) ((n : ℝ) + 1),
          ρ.trace.re / (1 + t) - (ρ * matFunc (·⁻¹) (σ + (t : ℂ) • 1)).trace.re =
          ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 *
            (hρH.eigenvalues i * (1 / (1 + t) - 1 / (hσH.eigenvalues j + t))) := by
        intro t ht
        rw [Set.uIcc_of_le hle0] at ht
        rw [trace_mul_resolvent_re hρ hσ ht.1, htr_ρ, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [intervalIntegral.integral_congr hcongr]
      have hint_term : ∀ i j : I, IntervalIntegrable
          (fun t => ‖W i j‖ ^ 2 * (hρH.eigenvalues i * (1 / (1 + t) - 1 / (hσH.eigenvalues j + t))))
          volume 0 ((n : ℝ) + 1) := fun i j =>
        ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_const.mul
          (ContinuousOn.sub
            (continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
              rw [Set.uIcc_of_le hle0] at ht; exact (add_pos_of_pos_of_nonneg one_pos ht.1).ne'))
            (continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
              rw [Set.uIcc_of_le hle0] at ht
              exact (add_pos_of_pos_of_nonneg (hσ.eigenvalues_pos j) ht.1).ne')))))
      rw [integral_sum_finset fun i _ => intervalIntegrable_sum_finset fun j _ => hint_term i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sum_finset fun j _ => hint_term i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      let F : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (hσH.eigenvalues j + t)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) ((n : ℝ) + 1),
          HasDerivAt F (1 / (1 + t) - 1 / (hσH.eigenvalues j + t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hle0] at ht
        have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
          simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log (add_pos_of_pos_of_nonneg one_pos ht.1).ne'
        have h2 : HasDerivAt (fun x => Real.log (hσH.eigenvalues j + x)) (1 / (hσH.eigenvalues j + t)) t := by
          simpa using ((hasDerivAt_id t).const_add (hσH.eigenvalues j)).log
            (add_pos_of_pos_of_nonneg (hσ.eigenvalues_pos j) ht.1).ne'
        exact h1.sub h2
      have hcont : ContinuousOn (fun t => 1 / (1 + t) - 1 / (hσH.eigenvalues j + t))
          (Set.uIcc (0 : ℝ) ((n : ℝ) + 1)) :=
        ContinuousOn.sub
          (continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
            rw [Set.uIcc_of_le hle0] at ht; exact (add_pos_of_pos_of_nonneg one_pos ht.1).ne'))
          (continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
            rw [Set.uIcc_of_le hle0] at ht
            exact (add_pos_of_pos_of_nonneg (hσ.eigenvalues_pos j) ht.1).ne'))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp only [F]
      rw [add_zero, add_zero, Real.log_one, zero_sub, sub_neg_eq_add,
        Real.log_div (by positivity) (by linarith [hσ.eigenvalues_pos j])]
    rw [hfn]
    refine tendsto_sum_finset fun i _ => tendsto_sum_finset fun j _ => ?_
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht1 : Tendsto (fun n : ℕ => Real.log ((1 + ((n : ℝ) + 1)) / (hσH.eigenvalues j + ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
      have hrew : (fun n : ℕ => (1 + ((n : ℝ) + 1)) / (hσH.eigenvalues j + ((n : ℝ) + 1))) =
          fun n : ℕ => (1 / ((n : ℝ) + 1) + 1) / (hσH.eigenvalues j * (1 / ((n : ℝ) + 1)) + 1) := by
        funext n; have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn]
      rw [show (0 : ℝ) = Real.log 1 from Real.log_one.symm]
      refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
      rw [hrew]
      have hnum : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + 1) atTop (𝓝 1) := by
        simpa using hinv.add tendsto_const_nhds
      have hden : Tendsto (fun n : ℕ => hσH.eigenvalues j * (1 / ((n : ℝ) + 1)) + 1) atTop (𝓝 1) := by
        simpa using (hinv.const_mul (hσH.eigenvalues j)).add tendsto_const_nhds
      have hdiv := hnum.div hden one_ne_zero
      rwa [div_one] at hdiv
    have hadd := ht1.add (tendsto_const_nhds (x := Real.log (hσH.eigenvalues j)))
    rw [zero_add] at hadd
    exact (hadd.const_mul (hρH.eigenvalues i)).const_mul (‖W i j‖ ^ 2)
  have hle_mul : Real.log 2 * (ρ * matLog σ₁).trace.re ≤ Real.log 2 * (ρ * matLog σ₂).trace.re := by
    refine le_of_tendsto_of_tendsto (htend σ₁ hσ₁) (htend σ₂ hσ₂) (Eventually.of_forall fun n => ?_)
    have hle0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hint : ∀ (σ : Matrix I I ℂ) (hσ : IsStrictlyPos σ),
        IntervalIntegrable (fun t => ρ.trace.re / (1 + t) - (ρ * matFunc (·⁻¹) (σ + (t : ℂ) • 1)).trace.re)
          volume 0 ((n : ℝ) + 1) := by
      intro σ hσ
      have hσH := hσ.isHermitian
      have hρH := hρ.isHermitian
      let W := (hρH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hσH.eigenvectorUnitary : Matrix I I ℂ)
      have hcont : IntervalIntegrable
          (fun t => ρ.trace.re / (1 + t) -
            ∑ i : I, ∑ j : I, ‖W i j‖ ^ 2 * (hρH.eigenvalues i / (hσH.eigenvalues j + t)))
          volume 0 ((n : ℝ) + 1) :=
        ContinuousOn.intervalIntegrable (ContinuousOn.sub
          (continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => by
            rw [Set.uIcc_of_le hle0] at ht; exact (add_pos_of_pos_of_nonneg one_pos ht.1).ne'))
          (continuousOn_sum_finset fun i _ => continuousOn_sum_finset fun j _ =>
            continuousOn_const.mul (continuousOn_const.div
              (continuousOn_const.add continuousOn_id) (fun t ht => by
                rw [Set.uIcc_of_le hle0] at ht
                exact (add_pos_of_pos_of_nonneg (hσ.eigenvalues_pos j) ht.1).ne'))))
      refine hcont.congr fun t ht => ?_
      rw [Set.uIoc_of_le hle0] at ht
      congr 1
      exact (trace_mul_resolvent_re hρ hσ ht.1.le).symm
    dsimp only
    refine intervalIntegral.integral_mono_on hle0 (hint σ₁ hσ₁) (hint σ₂ hσ₂) fun t ht => ?_
    have hσ₁t : IsStrictlyPos (σ₁ + (t : ℂ) • 1) := by
      by_cases ht0 : t = 0
      · simpa [ht0] using hσ₁
      · exact posSemidef_add_smul_one_strictlyPos hσ₁.posSemidef (lt_of_le_of_ne ht.1 (Ne.symm ht0))
    have hσ₂t : IsStrictlyPos (σ₂ + (t : ℂ) • 1) := by
      by_cases ht0 : t = 0
      · simpa [ht0] using hσ₂
      · exact posSemidef_add_smul_one_strictlyPos hσ₂.posSemidef (lt_of_le_of_ne ht.1 (Ne.symm ht0))
    have hdiff : (σ₂ + (t : ℂ) • 1) - (σ₁ + (t : ℂ) • 1) = σ₂ - σ₁ := by abel
    have hinv_le := inv_antitone_strictlyPos hσ₁t hσ₂t (hdiff ▸ hle)
    have htr_nn : 0 ≤ (ρ * (matFunc (·⁻¹) (σ₁ + (t : ℂ) • 1) - matFunc (·⁻¹) (σ₂ + (t : ℂ) • 1))).trace.re := by
      have hρH := hρ.isHermitian
      let U : Matrix I I ℂ := hρH.eigenvectorUnitary
      let M := matFunc (·⁻¹) (σ₁ + (t : ℂ) • 1) - matFunc (·⁻¹) (σ₂ + (t : ℂ) • 1)
      have hcyc : (ρ * M).trace = (Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * (Uᴴ * M * U)).trace := by
        have hspecρ : ρ = U * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Uᴴ := spectral_decomp_mat hρH
        calc (ρ * M).trace
            = (U * (Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Uᴴ * M)).trace := by
              conv_lhs => arg 1; arg 1; rw [hspecρ]
              simp only [Matrix.mul_assoc]
          _ = ((Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Uᴴ * M) * U).trace :=
              Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      have h1 : (ρ * M).trace = ∑ i : I, (hρH.eigenvalues i : ℂ) *
          (star (fun k => U k i) ⬝ᵥ M.mulVec (fun k => U k i)) := by
        rw [hcyc]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      change 0 ≤ (ρ * M).trace.re
      rw [h1]
      have hresum : (∑ i : I, (hρH.eigenvalues i : ℂ) *
          (star (fun k => U k i) ⬝ᵥ M.mulVec (fun k => U k i))).re =
          ∑ i : I, ((hρH.eigenvalues i : ℂ) *
            (star (fun k => U k i) ⬝ᵥ M.mulVec (fun k => U k i))).re := by
        exact Complex.re_sum Finset.univ _
      rw [hresum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Complex.re_ofReal_mul]
      have hnn : 0 ≤ (star (fun k => U k i) ⬝ᵥ M.mulVec (fun k => U k i)).re :=
        hinv_le.re_dotProduct_nonneg (fun k => U k i)
      exact mul_nonneg (hρ.eigenvalues_nonneg i) hnn
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr_nn
    linarith
  nlinarith

/-- **Operator monotonicity of `qRelEnt` in the second argument**:
if `0 ≤ σ₁ ≤ σ₂` and `supp ρ ⊆ supp σ₁`, then `D(ρ ‖ σ₂) ≤ D(ρ ‖ σ₁)`. -/
theorem qRelEnt_mono_right {ρ σ₁ σ₂ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (hsupp : suppIncluded ρ σ₁) (hle : (σ₂ - σ₁).PosSemidef) :
    qRelEnt ρ σ₂ ≤ qRelEnt ρ σ₁ := by
  have hsupp₂ : suppIncluded ρ σ₂ := by
    intro v hv
    have h1 : (star v ⬝ᵥ σ₂.mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
    have h2 : 0 ≤ (star v ⬝ᵥ (σ₂ - σ₁).mulVec v).re := hle.re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1] at h2
    have h3 : 0 ≤ (star v ⬝ᵥ σ₁.mulVec v).re := hσ₁.re_dotProduct_nonneg v
    exact hsupp v (posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ₁ (by linarith))
  refine le_of_tendsto_of_tendsto
    (qRelEnt_add_smul_one_tendsto hρ hσ₂ hsupp₂)
    (qRelEnt_add_smul_one_tendsto hρ hσ₁ hsupp)
    (Eventually.of_forall fun n => ?_)
  dsimp only
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h1 := posSemidef_add_smul_one_strictlyPos hσ₁ hδ
  have h2 := posSemidef_add_smul_one_strictlyPos hσ₂ hδ
  rw [qRelEnt_eq_trace_log hρ h2.posSemidef (suppIncluded_of_isStrictlyPos ρ h2),
      qRelEnt_eq_trace_log hρ h1.posSemidef (suppIncluded_of_isStrictlyPos ρ h1)]
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hle' : ((σ₂ + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • 1) -
      (σ₁ + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • 1)).PosSemidef := by
    have hdiff : (σ₂ + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • 1) -
        (σ₁ + (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) • 1) = σ₂ - σ₁ := by abel
    rw [hdiff]; exact hle
  linarith [trace_mul_matLog_mono hρ h1 h2 hle']

/-! ### Section 2: Data Processing Inequalities -/

/-- Heisenberg–Weyl twirl identity on `ZMod d`:
`(1 / d²) ∑_{a, b : ZMod d} W_{a,b} M W_{a,b}ᴴ = (Tr M / d) • I`. -/
lemma weyl_twirl_eq_trace_smul_one (d : ℕ) [NeZero d] (M : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ a : ZMod d, ∑ b : ZMod d,
      ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) • (weylOp d a b * M * (weylOp d a b)ᴴ) =
    (M.trace / (d : ℂ)) • (1 : Matrix (ZMod d) (ZMod d) ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag]
  have hterm : ∀ (a b : ZMod d),
      (weylOp d a b * M * (weylOp d a b)ᴴ) x y =
      weylOmega d ^ (b * (x - a)).val * star (weylOmega d ^ (b * (y - a)).val) * M (x - a) (y - a) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylOp, Matrix.of_apply]
    rw [Finset.sum_eq_single (y - a)]
    · rw [Finset.sum_eq_single (x - a)]
      · have hx : x = x - a + a := by abel
        have hy : y = y - a + a := by abel
        rw [if_pos hx, if_pos hy, ← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_mul]; ring
      · intro r _ hr
        have hne : x ≠ r + a := fun h => hr (by rw [h]; abel)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro s _ hs
      have hne : y ≠ s + a := fun h => hs (by rw [h]; abel)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hLHS : (∑ a : ZMod d, ∑ b : ZMod d,
      ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) * (weylOp d a b * M * (weylOp d a b)ᴴ) x y) =
      ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ a : ZMod d, M (x - a) (y - a) *
          ∑ b : ZMod d, weylOmega d ^ ((x - y) * b).val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hterm a b, weylOmega_star_zmod, ← weylOmega_pow_zmod_add]
    have hmul : b * (x - a) + -(b * (y - a)) = (x - y) * b := by ring
    rw [hmul]; ring
  rw [hLHS]
  simp_rw [sum_weylOmega_zmod]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, ↓reduceIte, mul_one]
    have hsum_shift : ∑ a : ZMod d, M (x - a) (x - a) = ∑ i : ZMod d, M i i := by
      let e : ZMod d ≃ ZMod d :=
        { toFun := fun a => x - a
          invFun := fun i => x - i
          left_inv := fun a => by ring
          right_inv := fun i => by ring }
      exact e.sum_comp (fun i => M i i)
    rw [← Finset.sum_mul, hsum_shift]
    push_cast; field_simp [hd_ne]
  · have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    simp [hxy, hsub]

/-- **Partial-trace Data Processing Inequality**: `D(Tr_B(ρ) ‖ Tr_B(σ)) ≤ D(ρ ‖ σ)`. -/
theorem qRelEnt_partialTraceRight_le [Nonempty J] {ρ σ : Matrix (I × J) (I × J) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt (partialTraceRight ρ) (partialTraceRight σ) ≤ qRelEnt ρ σ := by
  let d := Fintype.card J
  have hd : 0 < d := Fintype.card_pos
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let eJ : J ≃ ZMod d := Fintype.equivOfCardEq (ZMod.card d).symm
  let e : I × ZMod d ≃ I × J := Equiv.prodCongr (Equiv.refl I) eJ.symm
  let ρ' : Matrix (I × ZMod d) (I × ZMod d) ℂ := ρ.submatrix e e
  let σ' : Matrix (I × ZMod d) (I × ZMod d) ℂ := σ.submatrix e e
  have hρ' : ρ'.PosSemidef := hρ.submatrix e
  have hσ' : σ'.PosSemidef := hσ.submatrix e
  have hsupp' : suppIncluded ρ' σ' := by
    intro v hv
    have h1 : σ.mulVec (v ∘ e.symm) = 0 := by
      ext p
      have hp := congrFun hv (e.symm p)
      simp only [σ', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Function.comp_apply, Pi.zero_apply] at hp ⊢
      rw [← hp]
      exact (e.sum_comp (fun q => σ p q * v (e.symm q))).symm |> fun h => by
        simpa [Equiv.symm_apply_apply] using h
    have h2 := hsupp _ h1
    ext q
    have hq := congrFun h2 (e q)
    simp only [ρ', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Pi.zero_apply] at hq ⊢
    rw [← hq]
    exact e.sum_comp (fun p => ρ (e q) p * v (e.symm p)) |> fun h => by
      simpa [Equiv.symm_apply_apply] using h
  have hpt_eq : ∀ M : Matrix (I × J) (I × J) ℂ,
      partialTraceRight (M.submatrix e e) = partialTraceRight M := by
    intro M; ext i₁ i₂
    simp only [partialTraceRight, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply]
    exact eJ.symm.sum_comp (fun j => M (i₁, j) (i₂, j))
  have htwirl : ∀ M : Matrix (I × ZMod d) (I × ZMod d) ℂ,
      ∑ p : ZMod d × ZMod d,
        ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
          (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) * M *
            (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ) =
      kron (partialTraceRight M) (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by
    intro M
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    let B : Matrix (ZMod d) (ZMod d) ℂ := Matrix.of fun a b => M (i₁, a) (i₂, b)
    have hblk := congrFun (congrFun (weyl_twirl_eq_trace_smul_one d B) j₁) j₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kron, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type,
      partialTraceRight, Matrix.of_apply, Matrix.trace, Matrix.diag, B] at hblk ⊢
    convert hblk using 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have h1 : ∀ y : ZMod d,
          (∑ x : I, ∑ z : ZMod d,
            (if i₁ = x then (1 : ℂ) else 0) * weylOp d a b j₁ z * M (x, z) (i₂, y)) =
          ∑ z : ZMod d, weylOp d a b j₁ z * M (i₁, z) (i₂, y) := by
        intro y
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro x _ hx; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [Finset.sum_eq_single i₂]
      · refine Finset.sum_congr rfl fun y _ => by rw [h1 y]; simp
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · by_cases hj : j₁ = j₂
      · subst hj; simp [div_eq_mul_inv]
      · simp [hj]
  have hU_unit : ∀ p : ZMod d × ZMod d,
      (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ *
        kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) = 1 := fun p =>
    kron_unitary (by simp) (weylOp_unitary d p.1 p.2)
  have hsupp_pt : suppIncluded (partialTraceRight ρ') (partialTraceRight σ') := by
    intro v hv
    have htw_ρ := htwirl ρ'
    have htw_σ := htwirl σ'
    let j₀ : ZMod d := 0
    have hker : (kron (partialTraceRight σ') (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ))).mulVec
        (prodVec v (Pi.single j₀ 1)) = 0 := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, prodVec,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply, Fintype.sum_prod_type,
        Pi.zero_apply]
      have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      have hfact : (∑ x : I, ∑ y : ZMod d,
          partialTraceRight σ' i x * (((1 / (d : ℝ) : ℝ) : ℂ) * if j = y then 1 else 0) *
            (v x * if y = j₀ then 1 else 0)) =
          (∑ x : I, partialTraceRight σ' i x * v x) *
            (((1 / (d : ℝ) : ℝ) : ℂ) * if j = j₀ then 1 else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single j₀]
        · simp; ring
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hfact, hi, zero_mul]
    rw [← htw_σ] at hker
    have hq : (star (prodVec v (Pi.single j₀ 1)) ⬝ᵥ
        (∑ p : ZMod d × ZMod d, ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
          (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) * σ' *
            (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ)).mulVec (prodVec v (Pi.single j₀ 1))).re = 0 := by
      rw [hker, dotProduct_zero, Complex.zero_re]
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hq
    have hterm_zero : ∀ p : ZMod d × ZMod d,
        (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) * ρ' *
          (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ).mulVec (prodVec v (Pi.single j₀ 1)) = 0 := by
      intro p
      have hnn : ∀ q ∈ (Finset.univ : Finset (ZMod d × ZMod d)),
          0 ≤ (star (prodVec v (Pi.single j₀ 1)) ⬝ᵥ
            (((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
              (kron (1 : Matrix I I ℂ) (weylOp d q.1 q.2) * σ' *
                (kron (1 : Matrix I I ℂ) (weylOp d q.1 q.2))ᴴ)).mulVec (prodVec v (Pi.single j₀ 1))).re :=
        fun q _ => ((hσ'.mul_mul_conjTranspose_same _).smul
          (Complex.zero_le_real.mpr (by positivity))).re_dotProduct_nonneg _
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hq p (Finset.mem_univ p)
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hp0
      have hc : (1 / ((d * d : ℕ) : ℝ)) ≠ 0 := by positivity
      have hp1 : (star (prodVec v (Pi.single j₀ 1)) ⬝ᵥ
          (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) * σ' *
            (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ).mulVec (prodVec v (Pi.single j₀ 1))).re = 0 :=
        (mul_eq_zero.mp hp0).resolve_left hc
      let U := kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2)
      let w := Uᴴ.mulVec (prodVec v (Pi.single j₀ 1))
      have hqσ : (star w ⬝ᵥ σ'.mulVec w).re = 0 := by
        have h1 : star (prodVec v (Pi.single j₀ 1)) ⬝ᵥ (U * σ' * Uᴴ).mulVec (prodVec v (Pi.single j₀ 1)) =
            star w ⬝ᵥ σ'.mulVec w := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_conjTranspose]
        rw [← h1]; exact hp1
      have hσw : σ'.mulVec w = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ' hqσ
      change (U * ρ' * Uᴴ).mulVec (prodVec v (Pi.single j₀ 1)) = 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change U.mulVec (ρ'.mulVec w) = 0
      rw [hsupp' w hσw, Matrix.mulVec_zero]
    have hρ_tw0 : (kron (partialTraceRight ρ') (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ))).mulVec
        (prodVec v (Pi.single j₀ 1)) = 0 := by
      rw [← htw_ρ, Matrix.sum_mulVec]
      exact Finset.sum_eq_zero fun p _ => by rw [Matrix.smul_mulVec, hterm_zero p, smul_zero]
    ext i
    have hi := congrFun hρ_tw0 (i, j₀)
    simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, prodVec,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply, Fintype.sum_prod_type,
      Pi.zero_apply] at hi ⊢
    have hfact : (∑ x : I, ∑ y : ZMod d,
        partialTraceRight ρ' i x * (((1 / (d : ℝ) : ℝ) : ℂ) * if j₀ = y then 1 else 0) *
          (v x * if y = j₀ then 1 else 0)) =
        (((1 / (d : ℝ) : ℝ) : ℂ)) * (∑ x : I, partialTraceRight ρ' i x * v x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single j₀]
      · simp; ring
      · intro y _ hy; simp [hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hfact] at hi
    have hc : (((1 / (d : ℝ) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (1 / (d : ℝ)) ≠ 0)
    exact (mul_eq_zero.mp hi).resolve_left hc
  have hId_pos : (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))
  have hId_tr : ((((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ))).trace.re = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_one, ZMod.card, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hd_pos.ne']
  have hId_rel : qRelEnt (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ))
      (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ)) = 0 := by
    rw [qRelEnt_eq_trace_log hId_pos hId_pos (fun _ h => h), sub_self, Matrix.mul_zero,
      Matrix.trace_zero, Complex.zero_re]
  have hpt_pos : ∀ {M : Matrix (I × ZMod d) (I × ZMod d) ℂ}, M.PosSemidef → (partialTraceRight M).PosSemidef := by
    intro M hM
    let B (j : ZMod d) : Matrix I (I × ZMod d) ℂ := Matrix.of fun i p => if p = (i, j) then 1 else 0
    have hsum : partialTraceRight M = ∑ j : ZMod d, B j * M * (B j)ᴴ := by
      ext i₁ i₂
      simp only [partialTraceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, B, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro y _ hy; simp [Prod.mk.injEq, hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy; simp [Prod.mk.injEq, hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]
    exact posSemidef_sum Finset.univ _ fun j _ => hM.mul_mul_conjTranspose_same (B j)
  calc qRelEnt (partialTraceRight ρ) (partialTraceRight σ)
      = qRelEnt (partialTraceRight ρ') (partialTraceRight σ') := by rw [← hpt_eq ρ, ← hpt_eq σ]
    _ = qRelEnt (kron (partialTraceRight ρ') (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ)))
          (kron (partialTraceRight σ') (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ))) := by
        rw [qRelEnt_kron (hpt_pos hρ') (hpt_pos hσ') hsupp_pt hId_pos hId_pos (fun _ h => h),
          hId_tr, hId_rel, one_mul, mul_zero, add_zero]
    _ = qRelEnt
          (∑ p : ZMod d × ZMod d, ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
            (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) * ρ' * (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ))
          (∑ p : ZMod d × ZMod d, ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
            (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) * σ' * (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ)) := by
        rw [htwirl ρ', htwirl σ']
    _ ≤ ∑ p : ZMod d × ZMod d, (1 / ((d * d : ℕ) : ℝ)) *
          qRelEnt (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) * ρ' * (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ)
                  (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2) * σ' * (kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2))ᴴ) := by
        refine qRelEnt_convex_sum Finset.univ _ _ _ (fun _ _ => by positivity)
          (fun p _ => hρ'.mul_mul_conjTranspose_same _)
          (fun p _ => hσ'.mul_mul_conjTranspose_same _)
          (fun p _ => ?_)
        intro v hv
        let U := kron (1 : Matrix I I ℂ) (weylOp d p.1 p.2)
        have hU := hU_unit p
        have h1 : σ'.mulVec (Uᴴ.mulVec v) = 0 := by
          have h2 : (Uᴴ * (U * σ' * Uᴴ)).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
          have h3 : Uᴴ * (U * σ' * Uᴴ) = σ' * Uᴴ := by
            calc Uᴴ * (U * σ' * Uᴴ) = (Uᴴ * U) * σ' * Uᴴ := by simp only [Matrix.mul_assoc]
              _ = σ' * Uᴴ := by rw [hU, Matrix.one_mul]
          rwa [h3, ← Matrix.mulVec_mulVec] at h2
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsupp' _ h1, Matrix.mulVec_zero]
    _ = ∑ _p : ZMod d × ZMod d, (1 / ((d * d : ℕ) : ℝ)) * qRelEnt ρ' σ' := by
        refine Finset.sum_congr rfl fun p _ => by rw [qRelEnt_unitary_conj (hU_unit p) hρ' hσ' hsupp']
    _ = qRelEnt ρ' σ' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        field_simp [hd_pos.ne']
    _ = qRelEnt ρ σ := qRelEnt_submatrix_equiv e hρ hσ hsupp

/-- Isometry invariance of `qRelEnt`: `Vᴴ * V = 1 → D(V ρ Vᴴ ‖ V σ Vᴴ) = D(ρ ‖ σ)`. -/
theorem qRelEnt_isometry_conj {V : Matrix J I ℂ} (hV : Vᴴ * V = 1)
    {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt (V * ρ * Vᴴ) (V * σ * Vᴴ) = qRelEnt ρ σ := by
  have hρ' : (V * ρ * Vᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same V
  have hσ' : (V * σ * Vᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same V
  have hsupp' : suppIncluded (V * ρ * Vᴴ) (V * σ * Vᴴ) := by
    intro v hv
    have h1 : σ.mulVec (Vᴴ.mulVec v) = 0 := by
      have h2 : (Vᴴ * (V * σ * Vᴴ)).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have h3 : Vᴴ * (V * σ * Vᴴ) = σ * Vᴴ := by
        calc Vᴴ * (V * σ * Vᴴ) = (Vᴴ * V) * σ * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = σ * Vᴴ := by rw [hV, Matrix.one_mul]
      rwa [h3, ← Matrix.mulVec_mulVec] at h2
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsupp _ h1, Matrix.mulVec_zero]
  have hlog_iso : ∀ {M : Matrix I I ℂ} (hM : M.PosSemidef),
      matLog (V * M * Vᴴ) = V * matLog M * Vᴴ := by
    intro M hM
    have hMH := hM.isHermitian
    have hM'H := (hM.mul_mul_conjTranspose_same V).isHermitian
    let U₁ : Matrix J J ℂ := hM'H.eigenvectorUnitary
    let U₂ : Matrix J I ℂ := V * (hMH.eigenvectorUnitary : Matrix I I ℂ)
    let Q : Matrix J I ℂ := U₁ᴴ * U₂
    have hU₁'U₁ : U₁ᴴ * U₁ = 1 := eigenvectorUnitary_mul_left hM'H
    have hU₁U₁' : U₁ * U₁ᴴ = 1 := eigenvectorUnitary_mul_right hM'H
    have hU₂'U₂ : U₂ᴴ * U₂ = 1 := by
      calc U₂ᴴ * U₂ = (hMH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (Vᴴ * V) *
            (hMH.eigenvectorUnitary : Matrix I I ℂ) := by
              dsimp only [U₂]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hV, Matrix.mul_one, eigenvectorUnitary_mul_left hMH]
    have hspec2 : V * M * Vᴴ = U₂ * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * U₂ᴴ := by
      conv_lhs => arg 1; arg 2; rw [spectral_decomp_mat hMH]
      dsimp only [U₂]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hdiag_eq : Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * Q =
        Q * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
      have hspec1 : V * M * Vᴴ = U₁ * Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * U₁ᴴ :=
        spectral_decomp_mat hM'H
      calc Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * Q
          = (U₁ᴴ * U₁) * Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * U₁ᴴ * U₂ := by
            rw [hU₁'U₁, Matrix.one_mul]; dsimp only [Q]; simp only [Matrix.mul_assoc]
        _ = U₁ᴴ * (U₁ * Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * U₁ᴴ) * U₂ := by
            simp only [Matrix.mul_assoc]
        _ = U₁ᴴ * (V * M * Vᴴ) * U₂ := by rw [← hspec1]
        _ = U₁ᴴ * (U₂ * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * U₂ᴴ) * U₂ := by rw [hspec2]
        _ = Q * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (U₂ᴴ * U₂) := by
            dsimp only [Q]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU₂'U₂, Matrix.mul_one]
    have hQQ : Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * (Q * Qᴴ) =
        Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) := by
      have hspec1 : V * M * Vᴴ = U₁ * Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * U₁ᴴ :=
        spectral_decomp_mat hM'H
      calc Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * (Q * Qᴴ)
          = (Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * Q) * Qᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = Q * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Qᴴ := by rw [hdiag_eq]
        _ = U₁ᴴ * (U₂ * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * U₂ᴴ) * U₁ := by
            dsimp only [Q]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = U₁ᴴ * (V * M * Vᴴ) * U₁ := by rw [← hspec2]
        _ = U₁ᴴ * (U₁ * Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * U₁ᴴ) * U₁ := by
            conv_lhs => arg 1; arg 2; rw [hspec1]
        _ = (U₁ᴴ * U₁) * Matrix.diagonal (fun j => (hM'H.eigenvalues j : ℂ)) * (U₁ᴴ * U₁) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU₁'U₁, Matrix.one_mul, Matrix.mul_one]
    have hf_eq : Matrix.diagonal (fun j => ((if 0 < hM'H.eigenvalues j then log2 (hM'H.eigenvalues j) else 0 : ℝ) : ℂ)) * Q =
        Q * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) := by
      ext j i
      have hij := congrFun (congrFun hdiag_eq j) i
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
      by_cases heq : hM'H.eigenvalues j = hMH.eigenvalues i
      · rw [heq, mul_comm]
      · have hne : (hM'H.eigenvalues j : ℂ) ≠ (hMH.eigenvalues i : ℂ) := by exact_mod_cast heq
        have hQ0 : Q j i = 0 := by
          have hsub : ((hM'H.eigenvalues j : ℂ) - (hMH.eigenvalues i : ℂ)) * Q j i = 0 := by
            rw [sub_mul, hij, mul_comm, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
        simp [hQ0]
    have hf_QQ : Matrix.diagonal (fun j => ((if 0 < hM'H.eigenvalues j then log2 (hM'H.eigenvalues j) else 0 : ℝ) : ℂ)) * (Q * Qᴴ) =
        Matrix.diagonal (fun j => ((if 0 < hM'H.eigenvalues j then log2 (hM'H.eigenvalues j) else 0 : ℝ) : ℂ)) := by
      ext j₁ j₂
      have h1 := congrFun (congrFun hQQ j₁) j₂
      simp only [Matrix.diagonal_mul] at h1 ⊢
      by_cases hpos : 0 < hM'H.eigenvalues j₁
      · have hne : (hM'H.eigenvalues j₁ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        by_cases heq : j₁ = j₂
        · subst heq
          simp only [Matrix.diagonal_apply_eq] at h1 ⊢
          have h2 : (Q * Qᴴ) j₁ j₁ = 1 := mul_left_cancel₀ hne (h1.trans (mul_one _).symm)
          rw [h2, mul_one]
        · simp only [Matrix.diagonal_apply_ne _ heq] at h1 ⊢
          have h2 : (Q * Qᴴ) j₁ j₂ = 0 := (mul_eq_zero.mp h1).resolve_left hne
          rw [h2, mul_zero]
      · simp [hpos, Matrix.diagonal_apply]
    rw [matLog_eq_of_isHermitian hM'H, matLog_eq_of_isHermitian hMH]
    let D₁ := Matrix.diagonal (fun j => ((if 0 < hM'H.eigenvalues j then log2 (hM'H.eigenvalues j) else 0 : ℝ) : ℂ))
    let D₂ := Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ))
    calc U₁ * D₁ * U₁ᴴ
        = U₁ * (D₁ * (Q * Qᴴ)) * U₁ᴴ := by rw [hf_QQ]
      _ = U₁ * ((D₁ * Q) * Qᴴ) * U₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = U₁ * ((Q * D₂) * Qᴴ) * U₁ᴴ := by rw [hf_eq]
      _ = (U₁ * U₁ᴴ) * U₂ * D₂ * U₂ᴴ * (U₁ * U₁ᴴ) := by
          dsimp only [Q]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U₂ * D₂ * U₂ᴴ := by rw [hU₁U₁', Matrix.one_mul, Matrix.mul_one]
      _ = V * ((hMH.eigenvectorUnitary : Matrix I I ℂ) * D₂ * (hMH.eigenvectorUnitary : Matrix I I ℂ)ᴴ) * Vᴴ := by
          dsimp only [U₂]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [qRelEnt_eq_trace_log hρ' hσ' hsupp', qRelEnt_eq_trace_log hρ hσ hsupp,
    hlog_iso hρ, hlog_iso hσ]
  have hsub : V * matLog ρ * Vᴴ - V * matLog σ * Vᴴ = V * (matLog ρ - matLog σ) * Vᴴ := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have htr : (V * ρ * Vᴴ * (V * (matLog ρ - matLog σ) * Vᴴ)).trace =
      (ρ * (matLog ρ - matLog σ)).trace := by
    calc (V * ρ * Vᴴ * (V * (matLog ρ - matLog σ) * Vᴴ)).trace
        = (V * (ρ * (Vᴴ * V) * (matLog ρ - matLog σ)) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (V * (ρ * (matLog ρ - matLog σ)) * Vᴴ).trace := by rw [hV, Matrix.mul_one]
      _ = (Vᴴ * (V * (ρ * (matLog ρ - matLog σ)))).trace := Matrix.trace_mul_comm _ _
      _ = ((Vᴴ * V) * (ρ * (matLog ρ - matLog σ))).trace := by rw [Matrix.mul_assoc]
      _ = (ρ * (matLog ρ - matLog σ)).trace := by rw [hV, Matrix.one_mul]
  rw [htr]

/-- **General CPTP Kraus Data Processing Inequality**. -/
theorem qRelEnt_kraus_le {m : ℕ} (hm : 0 < m)
    (K : Fin m → Matrix J I ℂ) (hK : ∑ k : Fin m, (K k)ᴴ * K k = 1)
    {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt (∑ k : Fin m, K k * ρ * (K k)ᴴ) (∑ k : Fin m, K k * σ * (K k)ᴴ) ≤ qRelEnt ρ σ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let V : Matrix (J × Fin m) I ℂ := Matrix.of fun p i => K p.2 p.1 i
  have hV : Vᴴ * V = 1 := by
    ext i₁ i₂
    have h := congrFun (congrFun hK i₁) i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, V, Matrix.of_apply,
      Fintype.sum_prod_type] at h ⊢
    rw [Finset.sum_comm]; exact h
  have hpt : ∀ M : Matrix I I ℂ,
      partialTraceRight (V * M * Vᴴ) = ∑ k : Fin m, K k * M * (K k)ᴴ := by
    intro M; ext j₁ j₂
    simp only [partialTraceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V]
  have hsuppV : suppIncluded (V * ρ * Vᴴ) (V * σ * Vᴴ) := by
    intro v hv
    have h1 : σ.mulVec (Vᴴ.mulVec v) = 0 := by
      have h2 : (Vᴴ * (V * σ * Vᴴ)).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have h3 : Vᴴ * (V * σ * Vᴴ) = σ * Vᴴ := by
        calc Vᴴ * (V * σ * Vᴴ) = (Vᴴ * V) * σ * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = σ * Vᴴ := by rw [hV, Matrix.one_mul]
      rwa [h3, ← Matrix.mulVec_mulVec] at h2
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsupp _ h1, Matrix.mulVec_zero]
  calc qRelEnt (∑ k : Fin m, K k * ρ * (K k)ᴴ) (∑ k : Fin m, K k * σ * (K k)ᴴ)
      = qRelEnt (partialTraceRight (V * ρ * Vᴴ)) (partialTraceRight (V * σ * Vᴴ)) := by
        rw [hpt ρ, hpt σ]
    _ ≤ qRelEnt (V * ρ * Vᴴ) (V * σ * Vᴴ) :=
        qRelEnt_partialTraceRight_le (hρ.mul_mul_conjTranspose_same V)
          (hσ.mul_mul_conjTranspose_same V) hsuppV
    _ = qRelEnt ρ σ := qRelEnt_isometry_conj hV hρ hσ hsupp

/-- **Pinching DPI**: for orthogonal projections `P_k` summing to `1`. -/
theorem qRelEnt_pinching_le {m : ℕ} (hm : 0 < m)
    (P : Fin m → Matrix I I ℂ)
    (hH : ∀ k, (P k).IsHermitian)
    (hidem : ∀ k, P k * P k = P k)
    (hsum : ∑ k : Fin m, P k = 1)
    {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : suppIncluded ρ σ) :
    qRelEnt (∑ k : Fin m, P k * ρ * P k) (∑ k : Fin m, P k * σ * P k) ≤ qRelEnt ρ σ := by
  have hK : ∑ k : Fin m, (P k)ᴴ * P k = 1 := by
    simpa [fun k => (hH k).eq, hidem] using hsum
  simpa [fun k => (hH k).eq] using qRelEnt_kraus_le hm P hK hρ hσ hsupp

/-- Binary classical relative entropy `d(p ‖ q) = p log₂(p/q) + (1-p) log₂((1-p)/(1-q))`. -/
noncomputable def binRelEnt (p q : ℝ) : ℝ :=
  (if 0 < p then p * log2 (p / q) else 0) +
  (if 0 < 1 - p then (1 - p) * log2 ((1 - p) / (1 - q)) else 0)

/-- **Binary measurement DPI (Eq. (2) of `main.tex`)**. -/
theorem qRelEnt_binary_measurement_le {ρ σ M : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hsupp : suppIncluded ρ σ)
    (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hq0 : 0 < (M * ρ).trace.re → 0 < (M * σ).trace.re)
    (hq1 : 0 < 1 - (M * ρ).trace.re → 0 < 1 - (M * σ).trace.re) :
    binRelEnt (M * ρ).trace.re (M * σ).trace.re ≤ qRelEnt ρ σ := by
  let S₀ : Matrix I I ℂ := matFunc Real.sqrt M
  let S₁ : Matrix I I ℂ := matFunc Real.sqrt (1 - M)
  have hS₀H : S₀.IsHermitian := by
    dsimp only [S₀]
    rw [Matrix.IsHermitian, matFunc_eq_of_isHermitian _ hM0.isHermitian]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.diagonal_conjTranspose]
    congr 2
  have hS₁H : S₁.IsHermitian := by
    dsimp only [S₁]
    rw [Matrix.IsHermitian, matFunc_eq_of_isHermitian _ hM1.isHermitian]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.diagonal_conjTranspose]
    congr 2
  have hS₀sq : S₀ * S₀ = M := by
    have hH := hM0.isHermitian
    dsimp only [S₀]
    rw [matFunc_eq_of_isHermitian _ hH]
    conv_rhs => rw [spectral_decomp_mat hH]
    let U := (hH.eigenvectorUnitary : Matrix I I ℂ)
    calc U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [eigenvectorUnitary_mul_left hH, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hM0.eigenvalues_nonneg i)]
          · simp [h]
  have hS₁sq : S₁ * S₁ = 1 - M := by
    have hH := hM1.isHermitian
    dsimp only [S₁]
    rw [matFunc_eq_of_isHermitian _ hH]
    conv_rhs => rw [spectral_decomp_mat hH]
    let U := (hH.eigenvectorUnitary : Matrix I I ℂ)
    calc U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [eigenvectorUnitary_mul_left hH, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hM1.eigenvalues_nonneg i)]
          · simp [h]
  let K : Fin 2 → Matrix (Fin 2 × I) I ℂ := fun k =>
    Matrix.of fun p i => if p.1 = k then (if k = 0 then S₀ p.2 i else S₁ p.2 i) else 0
  have hK : ∑ k : Fin 2, (K k)ᴴ * K k = 1 := by
    rw [Fin.sum_univ_two]
    have h0 : (K 0)ᴴ * K 0 = M := by
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        star_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hsq : S₀ᴴ * S₀ = M := by rw [hS₀H.eq, hS₀sq]
      have h := congrFun (congrFun hsq i₁) i₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have h1 : (K 1)ᴴ * K 1 = 1 - M := by
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, Fin.zero_eta, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
      have hsq : S₁ᴴ * S₁ = 1 - M := by rw [hS₁H.eq, hS₁sq]
      have h := congrFun (congrFun hsq i₁) i₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    rw [h0, h1]; abel
  have hpt_meas : ∀ (X : Matrix I I ℂ) (hX : IsDensityMatrix X),
      partialTraceRight (∑ k : Fin 2, K k * X * (K k)ᴴ) =
        ∑ b : Fin 2,
          (((if b = 0 then (M * X).trace.re else 1 - (M * X).trace.re : ℝ) : ℂ) •
            outerProd (Pi.single b (1 : ℂ))) := by
    intro X hX
    have htr0 : (S₀ * X * S₀ᴴ).trace = ((M * X).trace.re : ℂ) := by
      have h1 : (S₀ * X * S₀ᴴ).trace = (M * X).trace := by
        calc (S₀ * X * S₀ᴴ).trace = (S₀ᴴ * (S₀ * X)).trace := Matrix.trace_mul_comm _ _
          _ = ((S₀ * S₀) * X).trace := by rw [hS₀H.eq, ← Matrix.mul_assoc]
          _ = (M * X).trace := by rw [hS₀sq]
      rw [h1]
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im]
        have hpos : (S₀ * X * S₀ᴴ).PosSemidef := hX.1.mul_mul_conjTranspose_same S₀
        rw [← h1]; exact hermitian_trace_im hpos.isHermitian
    have htr1 : (S₁ * X * S₁ᴴ).trace = (((1 - (M * X).trace.re : ℝ) : ℂ)) := by
      have h1 : (S₁ * X * S₁ᴴ).trace = ((1 - M) * X).trace := by
        calc (S₁ * X * S₁ᴴ).trace = (S₁ᴴ * (S₁ * X)).trace := Matrix.trace_mul_comm _ _
          _ = ((S₁ * S₁) * X).trace := by rw [hS₁H.eq, ← Matrix.mul_assoc]
          _ = ((1 - M) * X).trace := by rw [hS₁sq]
      rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hX.2]
      have hMre : (M * X).trace = ((M * X).trace.re : ℂ) := by
        rw [← htr0]
        have h1' : (S₀ * X * S₀ᴴ).trace = (M * X).trace := by
          calc (S₀ * X * S₀ᴴ).trace = (S₀ᴴ * (S₀ * X)).trace := Matrix.trace_mul_comm _ _
            _ = ((S₀ * S₀) * X).trace := by rw [hS₀H.eq, ← Matrix.mul_assoc]
            _ = (M * X).trace := by rw [hS₀sq]
        exact h1'.symm
      rw [hMre, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_re]
    ext b₁ b₂
    simp only [partialTraceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, outerProd, Pi.single_apply, smul_eq_mul,
      Fin.sum_univ_two, K]
    fin_cases b₁ <;> fin_cases b₂
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, star_one, mul_one, star_zero]
      rw [← htr0]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · simp
    · simp
    · simp only [Fin.mk_one, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        zero_mul, mul_zero, Finset.sum_const_zero, zero_add, star_one, mul_one, star_zero]
      rw [← htr1]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at h0; exact one_ne_zero h0
  let Φ (X : Matrix I I ℂ) := ∑ k : Fin 2, K k * X * (K k)ᴴ
  have hΦρ : (Φ ρ).PosSemidef := posSemidef_sum Finset.univ _ fun k _ => hρ.1.mul_mul_conjTranspose_same (K k)
  have hΦσ : (Φ σ).PosSemidef := posSemidef_sum Finset.univ _ fun k _ => hσ.1.mul_mul_conjTranspose_same (K k)
  have hsuppΦ : suppIncluded (Φ ρ) (Φ σ) := by
    intro v hv
    have hq : (star v ⬝ᵥ (Φ σ).mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
    dsimp only [Φ] at hq ⊢
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hq
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin 2)),
        0 ≤ (star v ⬝ᵥ (K k * σ * (K k)ᴴ).mulVec v).re := fun k _ =>
      (hσ.1.mul_mul_conjTranspose_same (K k)).re_dotProduct_nonneg v
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hq k (Finset.mem_univ k)
    let w := (K k)ᴴ.mulVec v
    have hqw : (star w ⬝ᵥ σ.mulVec w).re = 0 := by
      have h1 : star v ⬝ᵥ (K k * σ * (K k)ᴴ).mulVec v = star w ⬝ᵥ σ.mulVec w := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_conjTranspose]
      rw [← h1]; exact hk0
    have hσw : σ.mulVec w = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ.1 hqw
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (K k).mulVec (ρ.mulVec w) = 0
    rw [hsupp w hσw, Matrix.mulVec_zero]
  let P (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := outerProd (Pi.single b (1 : ℂ))
  have hP_tr : ∀ b : Fin 2, (P b).trace.re = 1 := fun b => by
    simp only [P, outerProd_trace, vecNormSq, Fin.sum_univ_two, Complex.ofReal_re]
    fin_cases b <;> simp
  have hp_nn : ∀ b : Fin 2, 0 ≤ if b = 0 then (M * ρ).trace.re else 1 - (M * ρ).trace.re := by
    intro b; fin_cases b
    · simp only [↓reduceIte]
      have h1 : (S₀ * ρ * S₀ᴴ).trace = (M * ρ).trace := by
        calc (S₀ * ρ * S₀ᴴ).trace = (S₀ᴴ * (S₀ * ρ)).trace := Matrix.trace_mul_comm _ _
          _ = (M * ρ).trace := by rw [hS₀H.eq, ← Matrix.mul_assoc, hS₀sq]
      rw [← h1]
      have hpos := hρ.1.mul_mul_conjTranspose_same S₀
      rw [hpos.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hpos.eigenvalues_nonneg i
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have h1 : (S₁ * ρ * S₁ᴴ).trace = ((1 - M) * ρ).trace := by
        calc (S₁ * ρ * S₁ᴴ).trace = (S₁ᴴ * (S₁ * ρ)).trace := Matrix.trace_mul_comm _ _
          _ = ((1 - M) * ρ).trace := by rw [hS₁H.eq, ← Matrix.mul_assoc, hS₁sq]
      have hpos := hρ.1.mul_mul_conjTranspose_same S₁
      have hnn : 0 ≤ ((1 - M) * ρ).trace.re := by
        rw [← h1, hpos.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => by simpa using hpos.eigenvalues_nonneg i
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2, Complex.sub_re, Complex.one_re] at hnn
      exact hnn
  have hq_nn : ∀ b : Fin 2, 0 ≤ if b = 0 then (M * σ).trace.re else 1 - (M * σ).trace.re := by
    intro b; fin_cases b
    · simp only [↓reduceIte]
      have h1 : (S₀ * σ * S₀ᴴ).trace = (M * σ).trace := by
        calc (S₀ * σ * S₀ᴴ).trace = (S₀ᴴ * (S₀ * σ)).trace := Matrix.trace_mul_comm _ _
          _ = (M * σ).trace := by rw [hS₀H.eq, ← Matrix.mul_assoc, hS₀sq]
      rw [← h1]
      have hpos := hσ.1.mul_mul_conjTranspose_same S₀
      rw [hpos.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hpos.eigenvalues_nonneg i
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have h1 : (S₁ * σ * S₁ᴴ).trace = ((1 - M) * σ).trace := by
        calc (S₁ * σ * S₁ᴴ).trace = (S₁ᴴ * (S₁ * σ)).trace := Matrix.trace_mul_comm _ _
          _ = ((1 - M) * σ).trace := by rw [hS₁H.eq, ← Matrix.mul_assoc, hS₁sq]
      have hpos := hσ.1.mul_mul_conjTranspose_same S₁
      have hnn : 0 ≤ ((1 - M) * σ).trace.re := by
        rw [← h1, hpos.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => by simpa using hpos.eigenvalues_nonneg i
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.2, Complex.sub_re, Complex.one_re] at hnn
      exact hnn
  have hcl := qRelEnt_classical_orthogonal P
    (fun b => (outerProd_posSemidef _).isHermitian)
    (fun b => by ext i j; simp [P, outerProd, Matrix.mul_apply, Pi.single_apply])
    (fun b₁ b₂ hne => by ext i j; simp [P, outerProd, Matrix.mul_apply, Pi.single_apply]; fin_cases b₁ <;> fin_cases b₂ <;> simp_all)
    (fun b => by rw [hP_tr b]; norm_num)
    (fun b => if b = 0 then (M * ρ).trace.re else 1 - (M * ρ).trace.re)
    (fun b => if b = 0 then (M * σ).trace.re else 1 - (M * σ).trace.re)
    hp_nn hq_nn
    (fun b => by
      fin_cases b
      · simpa using hq0
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]; exact hq1)
  dsimp only at hcl
  simp_rw [hP_tr, div_one] at hcl
  calc binRelEnt (M * ρ).trace.re (M * σ).trace.re
      = ∑ b : Fin 2,
          if 0 < (if b = 0 then (M * ρ).trace.re else 1 - (M * ρ).trace.re) then
            (if b = 0 then (M * ρ).trace.re else 1 - (M * ρ).trace.re) *
              log2 ((if b = 0 then (M * ρ).trace.re else 1 - (M * ρ).trace.re) /
                    (if b = 0 then (M * σ).trace.re else 1 - (M * σ).trace.re))
          else 0 := by simp [binRelEnt, Fin.sum_univ_two]
    _ = qRelEnt (partialTraceRight (Φ ρ)) (partialTraceRight (Φ σ)) := by
        rw [hpt_meas ρ hρ, hpt_meas σ hσ, ← hcl]
    _ ≤ qRelEnt (Φ ρ) (Φ σ) := qRelEnt_partialTraceRight_le hΦρ hΦσ hsuppΦ
    _ ≤ qRelEnt ρ σ := qRelEnt_kraus_le (by norm_num) K hK hρ.1 hσ.1 hsupp

end RelativeEntropyDPI

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
