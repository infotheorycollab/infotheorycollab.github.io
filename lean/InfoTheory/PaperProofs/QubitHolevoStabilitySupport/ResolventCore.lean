import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Matrix.Normed

/-!
# Resolvent Core for Lemma 2: Finite-R Integral Taylor Identity & Operator Antitonicity

Provides the self-contained resolvent calculus on strictly positive definite matrices:
1. `matLog` (matrix natural logarithm via spectral decomposition) and `relEntropyPosDef`
   (`D(ω ‖ σ) = Tr(ω (ln ω - ln σ)) / ln 2`).
2. Finite-`R` resolvent quadratic form `resolventFormR Z R Y`.
3. Elementary properties of `resolventFormR`:
   - `resolventFormR_nonneg`, `resolventFormR_smul`, `resolventFormR_anti`.
4. `tendsto_integral_resolventFormR`: as `R → ∞`,
   `∫ t in 0..1, (1 - t) * resolventFormR (σ + t (ω - σ)) R (ω - σ) → (ln 2) * D(ω ‖ σ)`.
5. `relEntropyPosDef_nonneg` (Klein's inequality) and `relEntropyPosDef_eq_mutualInfo`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-! ### Elementary PosDef Helpers -/

lemma posDef_smul_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) : ((c : ℂ) • M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.isHermitian.eq,
      Complex.star_def, Complex.conj_ofReal]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx
    rw [Complex.pos_iff] at hpos ⊢
    refine ⟨?_, ?_⟩
    · rw [Complex.re_ofReal_mul]; exact mul_pos hc hpos.1
    · rw [Complex.im_ofReal_mul, ← hpos.2, mul_zero]

lemma posDef_conj_unitary {d : ℕ} {D : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.PosDef) (U : Matrix (Fin d) (Fin d) ℂ) (hUr : U * Uᴴ = 1) :
    (U * D * Uᴴ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD.isHermitian.eq, Matrix.mul_assoc]
  · let y : Fin d → ℂ := Uᴴ.mulVec x
    have hy : y ≠ 0 := by
      intro h0; apply hx
      have h1 : U.mulVec y = x := by simp [y, Matrix.mulVec_mulVec, hUr]
      rw [← h1, h0, Matrix.mulVec_zero]
    have heq : star x ⬝ᵥ (U * D * Uᴴ).mulVec x = star y ⬝ᵥ D.mulVec y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change star x ⬝ᵥ U.mulVec (D.mulVec y) = star y ⬝ᵥ D.mulVec y
      have hadj : ∀ w : Fin d → ℂ, star x ⬝ᵥ U.mulVec w = star y ⬝ᵥ w := by
        intro w
        simp only [y, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          Complex.star_def, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      exact hadj (D.mulVec y)
    rw [heq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hy

lemma posDef_add_smul_one {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (Z + (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
  hZ.add_posSemidef (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hu))

lemma posDef_segment {d : ℕ} {σ ω : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.PosDef) (hω : ω.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (σ + (t : ℂ) • (ω - σ)).PosDef := by
  have heq : σ + (t : ℂ) • (ω - σ) = ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ω := by
    simp only [smul_sub, sub_smul, one_smul, Complex.ofReal_sub, Complex.ofReal_one]
    abel
  rw [heq]
  by_cases h0 : t = 0
  · subst h0; simpa using hσ
  · by_cases h1 : t = 1
    · subst h1; simpa using hω
    · exact (posDef_smul_real hσ (by linarith [lt_of_le_of_ne ht1 h1])).add
        (posDef_smul_real hω (lt_of_le_of_ne ht0 (Ne.symm h0)))

private lemma unitary_diag_mul_diag {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hUl : Uᴴ * U = 1)
    (f g : Fin d → ℂ) :
    (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ) =
      U * Matrix.diagonal (fun i => f i * g i) * Uᴴ := by
  calc (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ)
      = U * (Matrix.diagonal f * (Uᴴ * U) * Matrix.diagonal g) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᴴ := by rw [hUl, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => f i * g i) * Uᴴ := by rw [Matrix.diagonal_mul_diagonal]

private lemma trace_mul_diagonal_re {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (f : Fin d → ℝ) :
    (A * Matrix.diagonal (fun i => (f i : ℂ))).trace.re = ∑ i : Fin d, (A i i).re * f i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Opaque-to-projection wrapper around `hZ.eigenvectorUnitary` so `isDefEq` never unfolds
`eigenvectorUnitary` via `Subtype.val` projection reduction. -/
def eigenUnitary {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hZ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

lemma eigenUnitary_conjTranspose_mul {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.IsHermitian) :
    (eigenUnitary hZ)ᴴ * eigenUnitary hZ = 1 :=
  Unitary.coe_star_mul_self hZ.eigenvectorUnitary

lemma eigenUnitary_mul_conjTranspose {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.IsHermitian) :
    eigenUnitary hZ * (eigenUnitary hZ)ᴴ = 1 :=
  Unitary.coe_mul_star_self hZ.eigenvectorUnitary

lemma eigenUnitary_spectral {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.IsHermitian) :
    Z = eigenUnitary hZ * Matrix.diagonal (fun i => (hZ.eigenvalues i : ℂ)) * (eigenUnitary hZ)ᴴ := by
  have h := hZ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [eigenUnitary, Matrix.star_eq_conjTranspose, Function.comp_def] using h

/-- Spectral natural logarithm `ln Z = U diag(ln λ_i) U†` for a positive definite matrix `Z`. -/
def matLog {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    Matrix (Fin d) (Fin d) ℂ :=
  eigenUnitary hZ.isHermitian *
    Matrix.diagonal (fun i => (Real.log (hZ.isHermitian.eigenvalues i) : ℂ)) *
    (eigenUnitary hZ.isHermitian)ᴴ

lemma matLog_def {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    matLog hZ = eigenUnitary hZ.isHermitian *
      Matrix.diagonal (fun i => (Real.log (hZ.isHermitian.eigenvalues i) : ℂ)) *
      (eigenUnitary hZ.isHermitian)ᴴ := rfl

/-- Quantum relative entropy `D(ω ‖ σ) = Tr(ω (ln ω - ln σ)) / ln 2` in bits for `ω, σ > 0`. -/
def relEntropyPosDef {d : ℕ} {ω σ : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosDef) (hσ : σ.PosDef) : ℝ :=
  (ω * (matLog hω - matLog hσ)).trace.re / Real.log 2

lemma trace_mul_matLog_eq_neg_entropy {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) :
    (Z * matLog hZ).trace.re = -Real.log 2 * matEntropy Z := by
  let U := eigenUnitary hZ.isHermitian
  have hU_l : Uᴴ * U = 1 := eigenUnitary_conjTranspose_mul hZ.isHermitian
  have hspec : Z = U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    eigenUnitary_spectral hZ.isHermitian
  have hprod : Z * matLog hZ =
      U * Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i *
        Real.log (hZ.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    rw [matLog_def]
    have hmul : Z * (U * Matrix.diagonal (fun i => (Real.log (hZ.isHermitian.eigenvalues i) : ℂ)) * Uᴴ) =
        (U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (Real.log (hZ.isHermitian.eigenvalues i) : ℂ)) * Uᴴ) :=
      congrArg (· * _) hspec
    rw [hmul, unitary_diag_mul_diag U hU_l]
    simp only [Complex.ofReal_mul]
  rw [hprod, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  unfold matEntropy
  rw [dif_pos hZ.isHermitian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : 0 < hZ.isHermitian.eigenvalues i := hZ.eigenvalues_pos i
  have hnot : ¬ (hZ.isHermitian.eigenvalues i ≤ 0) := not_le.mpr hpos
  unfold negPLogP log2
  rw [if_neg hnot]
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2_ne]

/-- Spectral formula for `(Z + u • 1)⁻¹` when `Z > 0` and `u ≥ 0`. -/
lemma resolvent_spectral {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    let U : Matrix (Fin d) (Fin d) ℂ := hZ.isHermitian.eigenvectorUnitary
    (Z + (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ =
      U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
  intro U
  have hU_l : Uᴴ * U = 1 := Unitary.coe_star_mul_self hZ.isHermitian.eigenvectorUnitary
  have hU_r : U * Uᴴ = 1 := Unitary.coe_mul_star_self hZ.isHermitian.eigenvectorUnitary
  have hspec : Z + (u : ℂ) • 1 =
      U * Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i + u : ℝ) : ℂ)) * Uᴴ := by
    have h := hZ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hZeq : Z = U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using h
    have h1eq : (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun _ => (u : ℂ)) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_r]
    calc Z + (u : ℂ) • 1
        = U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ +
          U * Matrix.diagonal (fun _ => (u : ℂ)) * Uᴴ := by exact congrArg₂ (· + ·) hZeq h1eq
      _ = U * (Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) +
            Matrix.diagonal (fun _ => (u : ℂ))) * Uᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = _ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  let R := U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ
  have hmul : (Z + (u : ℂ) • 1) * R = 1 := by
    calc (Z + (u : ℂ) • 1) * R
        = U * Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i + u : ℝ) : ℂ)) * Uᴴ * R := by
          rw [hspec]
      _ = U * (Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i + u : ℝ) : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
          simp only [R, Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          rw [hU_l, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            have hpos : 0 < hZ.isHermitian.eigenvalues i + u := add_pos_of_pos_of_nonneg (hZ.eigenvalues_pos i) hu
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
            rw [mul_inv_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_r]
  exact Matrix.inv_eq_right_inv hmul

lemma posDef_inv_posDef {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    Z⁻¹.PosDef := by
  have h0 := resolvent_spectral hZ le_rfl
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h0
  rw [h0]
  have hD : (Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.zero_lt_real.mpr (inv_pos.mpr (hZ.eigenvalues_pos i))
  exact posDef_conj_unitary hD _ (Unitary.coe_mul_star_self hZ.isHermitian.eigenvectorUnitary)

lemma posDef_mul_inv {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    Z * Z⁻¹ = 1 := by
  have h0 := resolvent_spectral hZ le_rfl
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h0
  let U : Matrix (Fin d) (Fin d) ℂ := hZ.isHermitian.eigenvectorUnitary
  have hU_l : Uᴴ * U = 1 := Unitary.coe_star_mul_self hZ.isHermitian.eigenvectorUnitary
  have hU_r : U * Uᴴ = 1 := Unitary.coe_mul_star_self hZ.isHermitian.eigenvectorUnitary
  have hspec : Z = U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hZ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  calc Z * Z⁻¹
      = (U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ) :=
        congrArg₂ (· * ·) hspec h0
    _ = U * (Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) *
          (Uᴴ * U) *
          Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * 1 * Uᴴ := by
        rw [hU_l, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
          rw [mul_inv_cancel₀ (ne_of_gt (hZ.eigenvalues_pos i)), Complex.ofReal_one]
        · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hU_r]

lemma posDef_inv_mul {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    Z⁻¹ * Z = 1 :=
  mul_eq_one_comm.mp (posDef_mul_inv hZ)

/-- Square root of a positive definite matrix via spectral decomposition. -/
def posDefSqrt {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    Matrix (Fin d) (Fin d) ℂ :=
  eigenUnitary hZ.isHermitian *
    Matrix.diagonal (fun i => (Real.sqrt (hZ.isHermitian.eigenvalues i) : ℂ)) *
    (eigenUnitary hZ.isHermitian)ᴴ

lemma posDefSqrt_def {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    posDefSqrt hZ = eigenUnitary hZ.isHermitian *
      Matrix.diagonal (fun i => (Real.sqrt (hZ.isHermitian.eigenvalues i) : ℂ)) *
      (eigenUnitary hZ.isHermitian)ᴴ := rfl

lemma posDefSqrt_isHermitian {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    (posDefSqrt hZ).IsHermitian := by
  rw [posDefSqrt_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, Matrix.conjTranspose_apply]

lemma posDefSqrt_mul_self {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    posDefSqrt hZ * posDefSqrt hZ = Z := by
  let U := eigenUnitary hZ.isHermitian
  have hU_l : Uᴴ * U = 1 := eigenUnitary_conjTranspose_mul hZ.isHermitian
  have hspec : Z = U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    eigenUnitary_spectral hZ.isHermitian
  rw [posDefSqrt_def, unitary_diag_mul_diag U hU_l]
  have hdiag : Matrix.diagonal (fun i => (Real.sqrt (hZ.isHermitian.eigenvalues i) : ℂ) *
      (Real.sqrt (hZ.isHermitian.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt (hZ.eigenvalues_pos i))]
    · simp [hij]
  rw [hdiag]
  exact hspec.symm

lemma posDefSqrt_posDef {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) :
    (posDefSqrt hZ).PosDef := by
  rw [posDefSqrt_def]
  have hD : (Matrix.diagonal (fun i => (Real.sqrt (hZ.isHermitian.eigenvalues i) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.zero_lt_real.mpr (Real.sqrt_pos.mpr (hZ.eigenvalues_pos i))
  exact posDef_conj_unitary hD _ (eigenUnitary_mul_conjTranspose hZ.isHermitian)

/-- Operator antitonicity of matrix inverse: `0 < A ≤ B → B⁻¹ ≤ A⁻¹`. -/
lemma posDef_inv_anti {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  let S := posDefSqrt hA
  have hS_pos : S.PosDef := posDefSqrt_posDef hA
  have hS_sq : S * S = A := posDefSqrt_mul_self hA
  let Sinv := S⁻¹
  have hSinv_pos : Sinv.PosDef := posDef_inv_posDef hS_pos
  have hSinv_H : Sinv.IsHermitian := hSinv_pos.isHermitian
  have hSinv_sq : Sinv * Sinv = A⁻¹ := by
    have h : A * (Sinv * Sinv) = 1 := by
      rw [← hS_sq]
      calc S * S * (Sinv * Sinv) = S * (S * Sinv) * Sinv := by simp only [Matrix.mul_assoc]
        _ = S * 1 * Sinv := by rw [posDef_mul_inv hS_pos]
        _ = 1 := by rw [Matrix.mul_one, posDef_mul_inv hS_pos]
    exact (Matrix.inv_eq_right_inv h).symm
  let M := Sinv * B * Sinv
  have hM_pos : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hSinv_H.eq, hB.isHermitian.eq, ← Matrix.mul_assoc]
    · let y := Sinv.mulVec x
      have hy : y ≠ 0 := by
        intro h0; apply hx
        have h1 : S.mulVec y = x := by
          simp only [y, Matrix.mulVec_mulVec]
          rw [posDef_mul_inv hS_pos, Matrix.one_mulVec]
        rw [← h1, h0, Matrix.mulVec_zero]
      have heq : star x ⬝ᵥ M.mulVec x = star y ⬝ᵥ B.mulVec y := by
        simp only [M, y]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hSinv_adj : ∀ w : Fin d → ℂ, star x ⬝ᵥ Sinv.mulVec w = star (Sinv.mulVec x) ⬝ᵥ w := by
          intro w
          have hH := hSinv_H.eq
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij := congrArg (fun K : Matrix (Fin d) (Fin d) ℂ => K j i) hH
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at hij
          rw [← hij]; ring
        exact hSinv_adj (B.mulVec (Sinv.mulVec x))
      rw [heq]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hy
  have hM_ge_one : (M - 1).PosSemidef := by
    have heq : M - 1 = Sinvᴴ * (B - A) * Sinv := by
      rw [hSinv_H.eq, Matrix.mul_sub, Matrix.sub_mul, ← hS_sq]
      have h1 : Sinv * (S * S) * Sinv = 1 := by
        calc Sinv * (S * S) * Sinv = (Sinv * S) * (S * Sinv) := by simp only [Matrix.mul_assoc]
          _ = 1 * 1 := by rw [posDef_inv_mul hS_pos, posDef_mul_inv hS_pos]
          _ = 1 := Matrix.one_mul 1
      rw [h1]
    rw [heq]
    exact hAB.conjTranspose_mul_mul_same Sinv
  have hM_eigs : ∀ i, 1 ≤ hM_pos.isHermitian.eigenvalues i :=
    (posSemidef_sub_smul_iff_le_eigenvalues hM_pos.isHermitian 1).mp (by simpa using hM_ge_one)
  have h1_sub_Minv : (1 - M⁻¹).PosSemidef := by
    have hMinv := resolvent_spectral hM_pos le_rfl
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hMinv
    let U : Matrix (Fin d) (Fin d) ℂ := hM_pos.isHermitian.eigenvectorUnitary
    have hU_r : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM_pos.isHermitian.eigenvectorUnitary
    have heq : 1 - M⁻¹ =
        U * Matrix.diagonal (fun i => ((1 - (hM_pos.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * 1 * Uᴴ := by rw [Matrix.mul_one, hU_r]
      calc 1 - M⁻¹
          = U * 1 * Uᴴ - U * Matrix.diagonal (fun i => (((hM_pos.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
            rw [← h1, ← hMinv]
        _ = U * (1 - Matrix.diagonal (fun i => (((hM_pos.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [heq]
    have hD : (Matrix.diagonal (fun i => ((1 - (hM_pos.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.zero_le_real.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hM_eigs i)))
    have := hD.conjTranspose_mul_mul_same Uᴴ
    simpa using this
  have hMinv_eq : M⁻¹ = S * B⁻¹ * S := by
    have hmul : M * (S * B⁻¹ * S) = 1 := by
      calc Sinv * B * Sinv * (S * B⁻¹ * S)
          = Sinv * (B * ((Sinv * S) * B⁻¹)) * S := by simp only [Matrix.mul_assoc]
        _ = Sinv * (B * B⁻¹) * S := by rw [posDef_inv_mul hS_pos, Matrix.one_mul]
        _ = Sinv * S := by rw [posDef_mul_inv hB, Matrix.mul_one]
        _ = 1 := posDef_inv_mul hS_pos
    exact Matrix.inv_eq_right_inv hmul
  have hfinal : A⁻¹ - B⁻¹ = Sinvᴴ * (1 - M⁻¹) * Sinv := by
    rw [hSinv_H.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSinv_sq, hMinv_eq]
    have h1 : Sinv * (S * B⁻¹ * S) * Sinv = B⁻¹ := by
      calc Sinv * (S * B⁻¹ * S) * Sinv
          = (Sinv * S) * B⁻¹ * (S * Sinv) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ := by rw [posDef_inv_mul hS_pos, posDef_mul_inv hS_pos, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
  rw [hfinal]
  exact h1_sub_Minv.conjTranspose_mul_mul_same Sinv

/-- Two-step trace-cycling monotonicity: for Hermitian `Y` and `0 < R_B ≤ R_A`,
`Re Tr(Y R_B Y R_B) ≤ Re Tr(Y R_A Y R_A)`. -/
lemma trace_quad_mono {d : ℕ} {Y R_A R_B : Matrix (Fin d) (Fin d) ℂ}
    (hY : Y.IsHermitian) (hA : R_A.PosDef) (hB : R_B.PosDef)
    (hBA : (R_A - R_B).PosSemidef) :
    (Y * R_B * Y * R_B).trace.re ≤ (Y * R_A * Y * R_A).trace.re := by
  have hstep : ∀ {P Q₁ Q₂ : Matrix (Fin d) (Fin d) ℂ},
      P.PosDef → (Q₂ - Q₁).PosSemidef →
      (Y * P * Y * Q₁).trace.re ≤ (Y * P * Y * Q₂).trace.re := by
    intro P Q₁ Q₂ hP hQ
    let S := posDefSqrt hP
    have hS_H : S.IsHermitian := posDefSqrt_isHermitian hP
    have hS_sq : S * S = P := posDefSqrt_mul_self hP
    have hdiff : (Y * P * Y * Q₂).trace - (Y * P * Y * Q₁).trace =
        ((Y * S)ᴴ * (Q₂ - Q₁) * (Y * S)).trace := by
      rw [← Matrix.trace_sub, ← Matrix.mul_sub, ← hS_sq, Matrix.conjTranspose_mul, hY.eq, hS_H.eq]
      calc (Y * (S * S) * Y * (Q₂ - Q₁)).trace
          = ((Y * S) * (S * Y * (Q₂ - Q₁))).trace := by simp only [Matrix.mul_assoc]
        _ = ((S * Y * (Q₂ - Q₁)) * (Y * S)).trace := Matrix.trace_mul_comm _ _
    have hpsd : ((Y * S)ᴴ * (Q₂ - Q₁) * (Y * S)).PosSemidef :=
      hQ.conjTranspose_mul_mul_same (Y * S)
    have htr_nn : 0 ≤ ((Y * S)ᴴ * (Q₂ - Q₁) * (Y * S)).trace.re := by
      have h := congrArg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
      rw [h]
      simp only [Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => hpsd.eigenvalues_nonneg i
    have hre := congrArg Complex.re hdiff
    rw [Complex.sub_re] at hre
    linarith
  have h1 := hstep hB hBA
  have hswap : (Y * R_B * Y * R_A).trace = (Y * R_A * Y * R_B).trace := by
    calc (Y * R_B * Y * R_A).trace
        = ((Y * R_B) * (Y * R_A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Y * R_A) * (Y * R_B)).trace := Matrix.trace_mul_comm _ _
      _ = (Y * R_A * Y * R_B).trace := by simp only [Matrix.mul_assoc]
  have h2 := hstep hA hBA
  rw [hswap] at h1
  exact h1.trans h2

lemma posSemidef_trace_re_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  have h := congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
  rw [h]
  simp only [Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hM.eigenvalues_nonneg i

private lemma trace_quad_nonneg_of_sqrt {d : ℕ} {Y R S : Matrix (Fin d) (Fin d) ℂ}
    (hY : Y.IsHermitian) (hS_H : S.IsHermitian) (hS_sq : S * S = R) :
    0 ≤ (Y * R * Y * R).trace.re := by
  have heq : (Y * R * Y * R).trace = ((S * Y * S)ᴴ * (S * Y * S)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_H.eq, hY.eq, ← hS_sq]
    have h1 : Y * (S * S) * Y * (S * S) = (Y * S * S * Y * S) * S := by simp only [Matrix.mul_assoc]
    have h2 : S * (Y * S * S * Y * S) = S * (Y * S) * (S * Y * S) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  rw [heq]
  let M := S * Y * S
  have htr : (Mᴴ * M).trace.re = ∑ i : Fin d, ∑ j : Fin d, ‖M j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [htr]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma trace_quad_nonneg {d : ℕ} {Y R : Matrix (Fin d) (Fin d) ℂ}
    (hY : Y.IsHermitian) (hR : R.PosDef) :
    0 ≤ (Y * R * Y * R).trace.re :=
  trace_quad_nonneg_of_sqrt hY (posDefSqrt_isHermitian hR) (posDefSqrt_mul_self hR)

private lemma tendsto_sum {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_inv_const_add (c : ℝ) (hc : 0 < c) (R : ℝ) :
    ContinuousOn (fun u : ℝ => (c + u)⁻¹) (Set.Icc 0 R) := by
  have h1 : ContinuousOn (fun u : ℝ => c + u) (Set.Icc 0 R) := continuousOn_const.add continuousOn_id
  exact h1.inv₀ fun u hu => ne_of_gt (by linarith [hu.1])

private lemma continuousOn_sum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {t : Set α} {f : ι → α → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_sum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {x : α} {f : ι → α → E}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod {ι α R : Type*} [TopologicalSpace α] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset ι) {f : ι → α → R}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-`R` resolvent quadratic form `Q_R(Z, R, Y) = ∫ u in 0..R, Re Tr(Y (Z + u I)⁻¹ Y (Z + u I)⁻¹)`. -/
def resolventFormR {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (R : ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∫ u in (0 : ℝ)..R, (Y * (Z + (u : ℂ) • 1)⁻¹ * Y * (Z + (u : ℂ) • 1)⁻¹).trace.re

lemma continuousOn_resolvent_u {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (fun u : ℝ => (Z + (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹) (Set.Icc 0 R) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hZ.isHermitian.eigenvectorUnitary
  have heq : Set.EqOn (fun u : ℝ => (Z + (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹)
      (fun u : ℝ => U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ)
      (Set.Icc 0 R) := fun u hu => resolvent_spectral hZ hu.1
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun s => ?_
  have hmat : ∀ u : ℝ,
      (U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ) r s =
      ∑ i : Fin d, U r i * (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ) * Uᴴ i s := by
    intro u
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hmat]
  refine continuousOn_sum _ fun i _ => ?_
  exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_inv_const_add (hZ.isHermitian.eigenvalues i) (hZ.eigenvalues_pos i) R))).mul continuousOn_const

lemma resolventFormR_nonneg {d : ℕ} {Z Y : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) (hY : Y.IsHermitian) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ resolventFormR Z R Y := by
  unfold resolventFormR
  refine intervalIntegral.integral_nonneg hR fun u hu => ?_
  exact trace_quad_nonneg hY (posDef_inv_posDef (posDef_add_smul_one hZ hu.1))

lemma resolventFormR_smul {d : ℕ} {Z Y : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    resolventFormR ((c : ℂ) • Z) (c * R) Y = c⁻¹ * resolventFormR Z R Y := by
  unfold resolventFormR
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ => (Y * ((c : ℂ) • Z + (u : ℂ) • 1)⁻¹ * Y * ((c : ℂ) • Z + (u : ℂ) • 1)⁻¹).trace.re)
    (a := (0 : ℝ)) (b := R) (c := c)
  rw [mul_zero] at hsub
  have hsmul : ∀ v ∈ Set.Icc (0 : ℝ) R,
      ((c : ℂ) • Z + ((c * v : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ =
      ((c⁻¹ : ℝ) : ℂ) • (Z + (v : ℂ) • 1)⁻¹ := by
    intro v hv
    have hZv := posDef_add_smul_one hZ hv.1
    apply Matrix.inv_eq_right_inv
    have h1 : (c : ℂ) • Z + ((c * v : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (c : ℂ) • (Z + (v : ℂ) • 1) := by
      rw [smul_add, Complex.ofReal_mul, mul_smul]
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, posDef_mul_inv hZv, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hc_ne, Complex.ofReal_one, one_smul]
  have hintegrand : ∀ v ∈ Set.uIcc (0 : ℝ) R,
      (Y * ((c : ℂ) • Z + ((c * v : ℝ) : ℂ) • 1)⁻¹ * Y * ((c : ℂ) • Z + ((c * v : ℝ) : ℂ) • 1)⁻¹).trace.re =
      c⁻¹ ^ 2 * (Y * (Z + (v : ℂ) • 1)⁻¹ * Y * (Z + (v : ℂ) • 1)⁻¹).trace.re := by
    intro v hv
    rw [Set.uIcc_of_le hR] at hv
    rw [hsmul v hv]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    ring
  rw [intervalIntegral.integral_congr hintegrand, intervalIntegral.integral_const_mul] at hsub
  have h2 : c * (c⁻¹ ^ 2 * ∫ u in (0 : ℝ)..R,
      (Y * (Z + (u : ℂ) • 1)⁻¹ * Y * (Z + (u : ℂ) • 1)⁻¹).trace.re) =
      c⁻¹ * ∫ u in (0 : ℝ)..R,
        (Y * (Z + (u : ℂ) • 1)⁻¹ * Y * (Z + (u : ℂ) • 1)⁻¹).trace.re := by
    field_simp [hc_ne]
  have hsub' := hsub hc_ne
  rw [smul_eq_mul] at hsub'
  have h3 : (∫ u in (0 : ℝ)..c * R,
      (Y * ((c : ℂ) • Z + (u : ℂ) • 1)⁻¹ * Y * ((c : ℂ) • Z + (u : ℂ) • 1)⁻¹).trace.re) =
      c * (c⁻¹ ^ 2 * ∫ u in (0 : ℝ)..R,
        (Y * (Z + (u : ℂ) • 1)⁻¹ * Y * (Z + (u : ℂ) • 1)⁻¹).trace.re) := by
    rw [hsub', ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  rw [h3, h2]

lemma resolventFormR_anti {d : ℕ} {A B Y : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hY : Y.IsHermitian)
    (hAB : (B - A).PosSemidef) {R : ℝ} (hR : 0 ≤ R) :
    resolventFormR B R Y ≤ resolventFormR A R Y := by
  unfold resolventFormR
  have hcont : ∀ {Z : Matrix (Fin d) (Fin d) ℂ}, Z.PosDef →
      IntervalIntegrable (fun u : ℝ => (Y * (Z + (u : ℂ) • 1)⁻¹ * Y * (Z + (u : ℂ) • 1)⁻¹).trace.re)
        volume 0 R := by
    intro Z hZ
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hR]
    have hRcont := continuousOn_resolvent_u hZ R hR
    have hmul : ContinuousOn (fun u : ℝ => Y * (Z + (u : ℂ) • 1)⁻¹ * Y * (Z + (u : ℂ) • 1)⁻¹) (Set.Icc 0 R) :=
      ((continuousOn_const.mul hRcont).mul continuousOn_const).mul hRcont
    have htr : ContinuousOn (fun u : ℝ => (Y * (Z + (u : ℂ) • 1)⁻¹ * Y * (Z + (u : ℂ) • 1)⁻¹).trace) (Set.Icc 0 R) := by
      simp only [Matrix.trace, Matrix.diag]
      exact continuousOn_sum _ fun i _ =>
        (continuous_apply i).comp_continuousOn ((continuous_apply i).comp_continuousOn hmul)
    exact Complex.continuous_re.comp_continuousOn htr
  refine intervalIntegral.integral_mono_on hR (hcont hB) (hcont hA) fun u hu => ?_
  have hAu := posDef_add_smul_one hA hu.1
  have hBu := posDef_add_smul_one hB hu.1
  have hsub : (B + (u : ℂ) • 1) - (A + (u : ℂ) • 1) = B - A := by abel
  have hinv := posDef_inv_anti hAu hBu (by rw [hsub]; exact hAB)
  exact trace_quad_mono hY (posDef_inv_posDef hAu) (posDef_inv_posDef hBu) hinv

/-! ### Helper Continuity & Derivative Lemmas -/

private lemma continuous_det_mat {d : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f) :
    Continuous (fun x => (f x).det) := by
  simp only [Matrix.det_apply]
  refine continuous_sum _ fun σ _ => ?_
  refine (continuous_prod (α := α) (R := ℂ) _ fun i _ => ?_).const_smul _
  exact (continuous_apply i).comp ((continuous_apply (σ i)).comp hf)

private lemma continuous_adjugate_mat {d : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f) :
    Continuous (fun x => (f x).adjugate) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : (fun x => (f x).adjugate i j) = fun x => ((f x).updateRow j (Pi.single i (1 : ℂ))).det := by
    funext x; exact Matrix.adjugate_apply (f x) i j
  rw [h]
  apply continuous_det_mat
  refine continuous_pi fun r => continuous_pi fun c => ?_
  by_cases hr : r = j
  · subst hr
    have heq : (fun x => ((f x).updateRow r (Pi.single i (1 : ℂ))) r c) =
        fun _ => (Pi.single i (1 : ℂ) : Fin d → ℂ) c := by
      funext x; simp [Matrix.updateRow_self]
    rw [heq]; exact continuous_const
  · have heq : (fun x => ((f x).updateRow j (Pi.single i (1 : ℂ))) r c) = fun x => f x r c := by
      funext x; simp [Matrix.updateRow_ne hr]
    rw [heq]; exact (continuous_apply c).comp ((continuous_apply r).comp hf)

private lemma continuousOn_trace_mat {d : ℕ} {α : Type*} [TopologicalSpace α]
    {s : Set α} {f : α → Matrix (Fin d) (Fin d) ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => (f x).trace.re) s := by
  have htr : ContinuousOn (fun x => (f x).trace) s := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuousOn_sum _ fun i _ =>
      (continuous_apply i).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)
  exact Complex.continuous_re.comp_continuousOn htr

/-- Continuity of `(t, u) ↦ (σ + t(ω - σ) + u I)⁻¹` on `[0, 1] × [0, R]`. -/
private lemma continuousOn_resolvent_pair {d : ℕ} {σ ω : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.PosDef) (hω : ω.PosDef) (R : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => (σ + (p.1 : ℂ) • (ω - σ) + (p.2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 R) := by
  have hcont_mat : Continuous (fun p : ℝ × ℝ => σ + (p.1 : ℂ) • (ω - σ) + (p.2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hinv_eq : ∀ p : ℝ × ℝ, (σ + (p.1 : ℂ) • (ω - σ) + (p.2 : ℂ) • 1)⁻¹ =
      ((σ + (p.1 : ℂ) • (ω - σ) + (p.2 : ℂ) • 1).det)⁻¹ •
        (σ + (p.1 : ℂ) • (ω - σ) + (p.2 : ℂ) • 1).adjugate := fun p => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp_rw [hinv_eq]
  have hdet_ne : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) R,
      (σ + (p.1 : ℂ) • (ω - σ) + (p.2 : ℂ) • 1).det ≠ 0 := by
    intro p hp
    have hpd := posDef_add_smul_one (posDef_segment hσ hω hp.1.1 hp.1.2) hp.2.1
    rw [hpd.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hpd.eigenvalues_pos i))
  exact ((continuous_det_mat hcont_mat).continuousOn.inv₀ hdet_ne).smul
    (continuous_adjugate_mat hcont_mat).continuousOn

/-- Scalar derivative of `u ↦ Re Tr(X * (Z + u I)⁻¹)` on `[0, ∞)`. -/
private lemma hasDerivAt_trace_resolvent_u {d : ℕ} {Z X : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v : ℝ => (X * (Z + (v : ℂ) • 1)⁻¹).trace.re)
      (-(X * (Z + (u : ℂ) • 1)⁻¹ * (Z + (u : ℂ) • 1)⁻¹).trace.re) u := by
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : (fun v : ℝ => (X * (Z + (v : ℂ) • 1)⁻¹).trace.re) = fun _ => 0 := by
      ext v; simp [Matrix.trace]
    rw [h0]
    simpa [Matrix.trace] using hasDerivAt_const u (0 : ℝ)
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  let U : Matrix (Fin d) (Fin d) ℂ := hZ.isHermitian.eigenvectorUnitary
  have hU_l : Uᴴ * U = 1 := Unitary.coe_star_mul_self hZ.isHermitian.eigenvectorUnitary
  have hU_r : U * Uᴴ = 1 := Unitary.coe_mul_star_self hZ.isHermitian.eigenvectorUnitary
  have hZeq : Z = U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hZ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hloc : (fun v : ℝ => (X * (Z + (v : ℂ) • 1)⁻¹).trace.re) =ᶠ[nhds u]
      (fun v : ℝ => ∑ i : Fin d, ((Uᴴ * X * U) i i).re * (hZ.isHermitian.eigenvalues i + v)⁻¹) := by
    let δ := Finset.univ.inf' Finset.univ_nonempty (fun i => hZ.isHermitian.eigenvalues i)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro i _; exact hZ.eigenvalues_pos i
    have hmem : Set.Ioi (-δ) ∈ nhds u := Ioi_mem_nhds (by linarith)
    filter_upwards [hmem] with v hv
    have hinv_v : (Z + (v : ℂ) • 1)⁻¹ =
        U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + v)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      have hspec : Z + (v : ℂ) • 1 =
          U * Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i + v : ℝ) : ℂ)) * Uᴴ := by
        have h1eq : (v : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
            U * Matrix.diagonal (fun _ => (v : ℂ)) * Uᴴ := by
          rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_r]
        calc Z + (v : ℂ) • 1
            = U * Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ +
              U * Matrix.diagonal (fun _ => (v : ℂ)) * Uᴴ := congrArg₂ (· + ·) hZeq h1eq
          _ = U * (Matrix.diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) +
                Matrix.diagonal (fun _ => (v : ℂ))) * Uᴴ := by rw [Matrix.mul_add, Matrix.add_mul]
          _ = _ := by congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      apply Matrix.inv_eq_right_inv
      calc (Z + (v : ℂ) • 1) * (U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + v)⁻¹ : ℝ) : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i + v : ℝ) : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + v)⁻¹ : ℝ) : ℂ)) * Uᴴ) := by
            rw [hspec]
        _ = U * (Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i + v : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + v)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᴴ := by
            rw [hU_l, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              have hle : δ ≤ hZ.isHermitian.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
              have hpos : 0 < hZ.isHermitian.eigenvalues i + v := by linarith [Set.mem_Ioi.mp hv]
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
              rw [mul_inv_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]
            · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hU_r]
    rw [hinv_v]
    have htr : (X * (U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + v)⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace =
        ((Uᴴ * X * U) * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + v)⁻¹ : ℝ) : ℂ))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [htr]
    exact trace_mul_diagonal_re (Uᴴ * X * U) (fun i => (hZ.isHermitian.eigenvalues i + v)⁻¹)
  rw [hloc.hasDerivAt_iff]
  have hd : HasDerivAt
      (fun v : ℝ => ∑ i : Fin d, ((Uᴴ * X * U) i i).re * (hZ.isHermitian.eigenvalues i + v)⁻¹)
      (∑ i : Fin d, ((Uᴴ * X * U) i i).re * (-((hZ.isHermitian.eigenvalues i + u) ^ 2)⁻¹)) u := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hne : hZ.isHermitian.eigenvalues i + u ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (hZ.eigenvalues_pos i) hu)
    have h1 : HasDerivAt (fun v : ℝ => (hZ.isHermitian.eigenvalues i + v)⁻¹)
        (-(1 : ℝ) / (hZ.isHermitian.eigenvalues i + u) ^ 2) u :=
      ((hasDerivAt_id u).const_add (hZ.isHermitian.eigenvalues i)).inv hne
    convert h1.const_mul (((Uᴴ * X * U) i i).re) using 1
    ring
  refine hd.congr_deriv ?_
  have hinv_u := resolvent_spectral hZ hu
  have hsq : (Z + (u : ℂ) • 1)⁻¹ * (Z + (u : ℂ) • 1)⁻¹ =
      U * Matrix.diagonal (fun i => ((((hZ.isHermitian.eigenvalues i + u) ^ 2)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    rw [hinv_u, unitary_diag_mul_diag U hU_l]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
      congr 1; rw [← mul_inv, ← sq]
    · simp [hij]
  rw [Matrix.mul_assoc X, hsq]
  have htr : (X * (U * Matrix.diagonal (fun i => ((((hZ.isHermitian.eigenvalues i + u) ^ 2)⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace =
      ((Uᴴ * X * U) * Matrix.diagonal (fun i => ((((hZ.isHermitian.eigenvalues i + u) ^ 2)⁻¹ : ℝ) : ℂ))).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [htr, trace_mul_diagonal_re, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Derivative of `t ↦ Re Tr(A * (σ + t X + u I)⁻¹)` along a positive-definite segment. -/
private lemma hasDerivAt_trace_resolvent_t {d : ℕ}
    {σ ω A : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.PosDef) (hω : ω.PosDef) {u t : ℝ} (hu : 0 ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let X := ω - σ
    let Zt : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s => σ + (s : ℂ) • X
    HasDerivAt (fun s : ℝ => (A * (Zt s + (u : ℂ) • 1)⁻¹).trace.re)
      (-(A * (Zt t + (u : ℂ) • 1)⁻¹ * X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) t := by
  intro X Zt
  have hZt_u : (Zt t + (u : ℂ) • 1).PosDef := posDef_add_smul_one (posDef_segment hσ hω ht0 ht1) hu
  rw [hasDerivAt_iff_tendsto_slope]
  let M := Zt t + (u : ℂ) • 1
  have hdet_ne : M.det ≠ 0 := by
    rw [hZt_u.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hZt_u.eigenvalues_pos i))
  have hcont_mat : Continuous (fun s : ℝ => Zt s + (u : ℂ) • 1) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Zt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hcont_det : Continuous (fun s : ℝ => (Zt s + (u : ℂ) • 1).det) := continuous_det_mat hcont_mat
  have hinv_cont : ContinuousAt (fun s : ℝ => (Zt s + (u : ℂ) • 1)⁻¹) t := by
    have hinv_eq : ∀ s : ℝ, (Zt s + (u : ℂ) • 1)⁻¹ =
        ((Zt s + (u : ℂ) • 1).det)⁻¹ • (Zt s + (u : ℂ) • 1).adjugate := fun s => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [hinv_eq]
    exact (hcont_det.continuousAt.inv₀ hdet_ne).smul (continuous_adjugate_mat hcont_mat).continuousAt
  have hev_det : ∀ᶠ s in nhdsWithin t {t}ᶜ, (Zt s + (u : ℂ) • 1).det ≠ 0 :=
    (hcont_det.continuousAt.eventually_ne hdet_ne).filter_mono nhdsWithin_le_nhds
  have hev_slope : ∀ᶠ s in nhdsWithin t {t}ᶜ,
      slope (fun s : ℝ => (A * (Zt s + (u : ℂ) • 1)⁻¹).trace.re) t s =
      (-(A * (Zt s + (u : ℂ) • 1)⁻¹ * X * M⁻¹).trace.re) := by
    filter_upwards [hev_det, self_mem_nhdsWithin] with s hs_det hs_ne
    have hs_sub : s - t ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs_ne)
    have hmul_s : (Zt s + (u : ℂ) • 1)⁻¹ * (Zt s + (u : ℂ) • 1) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs_det)
    have hmul_t : M * M⁻¹ = 1 := posDef_mul_inv hZt_u
    have hdiff_mat : (Zt s + (u : ℂ) • 1)⁻¹ - M⁻¹ =
        -((s - t : ℝ) : ℂ) • ((Zt s + (u : ℂ) • 1)⁻¹ * X * M⁻¹) := by
      have h1 : (Zt s + (u : ℂ) • 1) - M = ((s - t : ℝ) : ℂ) • X := by
        simp only [M, Zt, Complex.ofReal_sub, sub_smul]; abel
      calc (Zt s + (u : ℂ) • 1)⁻¹ - M⁻¹
          = (Zt s + (u : ℂ) • 1)⁻¹ * M * M⁻¹ - (Zt s + (u : ℂ) • 1)⁻¹ * (Zt s + (u : ℂ) • 1) * M⁻¹ := by
            rw [Matrix.mul_assoc _ M M⁻¹, hmul_t, Matrix.mul_one, hmul_s, Matrix.one_mul]
        _ = (Zt s + (u : ℂ) • 1)⁻¹ * (M - (Zt s + (u : ℂ) • 1)) * M⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = (Zt s + (u : ℂ) • 1)⁻¹ * (-(((s - t : ℝ) : ℂ) • X)) * M⁻¹ := by
            rw [show M - (Zt s + (u : ℂ) • 1) = -((Zt s + (u : ℂ) • 1) - M) by abel, h1]
        _ = -((s - t : ℝ) : ℂ) • ((Zt s + (u : ℂ) • 1)⁻¹ * X * M⁻¹) := by
            rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul]
    unfold slope
    rw [vsub_eq_sub, smul_eq_mul, ← Complex.sub_re, ← Matrix.trace_sub,
      ← Matrix.mul_sub, hdiff_mat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp only [Complex.neg_re, Complex.re_ofReal_mul, mul_neg, neg_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hs_sub, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine (Filter.tendsto_congr' hev_slope).mpr ?_
  have hcont_rhs : ContinuousAt (fun s : ℝ => -(A * (Zt s + (u : ℂ) • 1)⁻¹ * X * M⁻¹).trace.re) t := by
    have h1 : ContinuousAt (fun s : ℝ => A * (Zt s + (u : ℂ) • 1)⁻¹ * X * M⁻¹) t :=
      ((continuousAt_const.mul hinv_cont).mul continuousAt_const).mul continuousAt_const
    have htr : ContinuousAt (fun s : ℝ => (A * (Zt s + (u : ℂ) • 1)⁻¹ * X * M⁻¹).trace) t := by
      simp only [Matrix.trace, Matrix.diag]
      exact continuousAt_sum _ fun i _ =>
        (continuous_apply i).continuousAt.comp ((continuous_apply i).continuousAt.comp h1)
    exact (Complex.continuous_re.continuousAt.comp htr).neg
  exact hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds

/-- Triangle integration identity via 1D FTC: `∫ t in 0..1, ∫ s in 0..t, f s = ∫ s in 0..1, (1 - s) * f s`. -/
private lemma integral_triangle_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, f s) = ∫ s in (0 : ℝ)..1, (1 - s) * f s := by
  let g : ℝ → ℝ := fun x => f (max 0 (min 1 x))
  have hg_cont : Continuous g := by
    refine hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun x => ?_
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = f x := fun x hx => by
    simp [g, min_eq_right hx.2, max_eq_right hx.1]
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  let H : ℝ → ℝ := fun t => (t - 1) * G t
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (G t + (t - 1) * g t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    simpa [H, one_mul] using h1.fun_mul (hG_deriv t)
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG_deriv t).continuousAt
  have htg_cont : Continuous (fun t : ℝ => (t - 1) * g t) :=
    (continuous_id.sub continuous_const).mul hg_cont
  have hftc : (∫ t in (0 : ℝ)..1, (G t + (t - 1) * g t)) = H 1 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH_deriv t)
      ((hG_cont.add htg_cont).intervalIntegrable 0 1)
  have hH10 : H 1 - H 0 = 0 := by simp [H, G]
  rw [hH10, intervalIntegral.integral_add (hG_cont.intervalIntegrable 0 1)
    (htg_cont.intervalIntegrable 0 1)] at hftc
  have hlhs : (∫ t in (0 : ℝ)..1, G t) = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, f s := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact hg_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have hrhs : (∫ t in (0 : ℝ)..1, (t - 1) * g t) = -(∫ s in (0 : ℝ)..1, (1 - s) * f s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hg_eq t ht]; ring
  linarith

/-- Helper: `∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u`. -/
private lemma intervalIntegral_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hsum_int : IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
      have h := IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      convert h using 1; ext u; simp
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Spectral formula for the truncated logarithm integral. -/
private lemma log_approx_spectral {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) (A : Matrix (Fin d) (Fin d) ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ u in (0 : ℝ)..R, (A * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (Z + (u : ℂ) • 1)⁻¹)).trace.re) =
    let U : Matrix (Fin d) (Fin d) ℂ := hZ.isHermitian.eigenvectorUnitary
    ∑ i : Fin d, ((Uᴴ * A * U) i i).re *
      (Real.log (hZ.isHermitian.eigenvalues i) + Real.log ((1 + R) / (hZ.isHermitian.eigenvalues i + R))) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hZ.isHermitian.eigenvectorUnitary
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) R,
      (A * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (Z + (u : ℂ) • 1)⁻¹)).trace.re =
      ∑ i : Fin d, ((Uᴴ * A * U) i i).re *
        ((1 + u)⁻¹ - (hZ.isHermitian.eigenvalues i + u)⁻¹) := by
    intro u hu
    rw [resolvent_spectral hZ hu.1]
    have hU_r : U * Uᴴ = 1 := Unitary.coe_mul_star_self hZ.isHermitian.eigenvectorUnitary
    have h1 : (((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun _ => (((1 + u : ℝ)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_r]
    have hsub : (((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ =
        U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      calc (((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
            U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ
          = U * Matrix.diagonal (fun _ => (((1 + u : ℝ)⁻¹ : ℝ) : ℂ)) * Uᴴ -
            U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ := by rw [← h1]
        _ = U * (Matrix.diagonal (fun _ => (((1 + u : ℝ)⁻¹ : ℝ) : ℂ)) -
              Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub]
    have htr : (A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace =
        ((Uᴴ * A * U) * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hZ.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [htr]
    exact trace_mul_diagonal_re (Uᴴ * A * U) (fun i => (1 + u)⁻¹ - (hZ.isHermitian.eigenvalues i + u)⁻¹)
  rw [intervalIntegral.integral_congr (fun u hu => hpt u (by rwa [Set.uIcc_of_le hR] at hu))]
  rw [intervalIntegral_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hμ : 0 < hZ.isHermitian.eigenvalues i := hZ.eigenvalues_pos i
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (hZ.isHermitian.eigenvalues i + x))
          ((1 + u)⁻¹ - (hZ.isHermitian.eigenvalues i + u)⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le hR] at hu
      have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹) u := by
        have hne : (1 : ℝ) + id u ≠ 0 := ne_of_gt (by dsimp; linarith [hu.1])
        simpa [one_div] using ((hasDerivAt_id u).const_add 1).log hne
      have h2 : HasDerivAt (fun x : ℝ => Real.log (hZ.isHermitian.eigenvalues i + x))
          ((hZ.isHermitian.eigenvalues i + u)⁻¹) u := by
        have hne : hZ.isHermitian.eigenvalues i + id u ≠ 0 := ne_of_gt (by dsimp; linarith [hu.1, hμ])
        simpa [one_div] using ((hasDerivAt_id u).const_add (hZ.isHermitian.eigenvalues i)).log hne
      exact h1.sub h2
    have hcont : ContinuousOn (fun u : ℝ => (1 + u)⁻¹ - (hZ.isHermitian.eigenvalues i + u)⁻¹)
        (Set.Icc 0 R) :=
      (continuousOn_inv_const_add 1 zero_lt_one R).sub
        (continuousOn_inv_const_add (hZ.isHermitian.eigenvalues i) hμ R)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hR)]
    rw [add_zero, add_zero, Real.log_one, zero_sub, sub_neg_eq_add, add_comm]
    congr 1
    rw [Real.log_div (by linarith) (by linarith)]
  · intro i _
    have hμ : 0 < hZ.isHermitian.eigenvalues i := hZ.eigenvalues_pos i
    have hcont : ContinuousOn (fun u : ℝ => ((Uᴴ * A * U) i i).re *
        ((1 + u)⁻¹ - (hZ.isHermitian.eigenvalues i + u)⁻¹)) (Set.Icc 0 R) :=
      continuousOn_const.mul ((continuousOn_inv_const_add 1 zero_lt_one R).sub
        (continuousOn_inv_const_add (hZ.isHermitian.eigenvalues i) hμ R))
    exact hcont.intervalIntegrable_of_Icc hR

lemma tendsto_log_approx {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) (A : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R,
      (A * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (Z + (u : ℂ) • 1)⁻¹)).trace.re)
      atTop (nhds (A * matLog hZ).trace.re) := by
  let U := eigenUnitary hZ.isHermitian
  have hlim_eq : (A * matLog hZ).trace.re =
      ∑ i : Fin d, ((Uᴴ * A * U) i i).re * Real.log (hZ.isHermitian.eigenvalues i) := by
    rw [matLog_def]
    have htr : (A * (U * Matrix.diagonal (fun i => (Real.log (hZ.isHermitian.eigenvalues i) : ℂ)) * Uᴴ)).trace =
        ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hZ.isHermitian.eigenvalues i) : ℂ))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [htr]
    exact trace_mul_diagonal_re (Uᴴ * A * U) (fun i => Real.log (hZ.isHermitian.eigenvalues i))
  rw [hlim_eq]
  refine Filter.Tendsto.congr' (f₁ := fun R : ℝ => ∑ i : Fin d, ((Uᴴ * A * U) i i).re *
      (Real.log (hZ.isHermitian.eigenvalues i) + Real.log ((1 + R) / (hZ.isHermitian.eigenvalues i + R)))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (log_approx_spectral hZ A hR).symm
  · refine tendsto_sum _ fun i _ => ?_
    have hratio : Tendsto (fun R : ℝ => (1 + R) / (hZ.isHermitian.eigenvalues i + R)) atTop (nhds 1) := by
      have hrew : ∀ᶠ R : ℝ in atTop, (1 + R) / (hZ.isHermitian.eigenvalues i + R) =
          (R⁻¹ + 1) / (hZ.isHermitian.eigenvalues i * R⁻¹ + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hne : R ≠ 0 := ne_of_gt hR
        have hden : hZ.isHermitian.eigenvalues i + R ≠ 0 := ne_of_gt (by linarith [hZ.eigenvalues_pos i])
        field_simp [hne, hden]
      refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
      have h0 : Tendsto (fun R : ℝ => R⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      have hnum : Tendsto (fun R : ℝ => R⁻¹ + 1) atTop (nhds 1) := by
        simpa using h0.add tendsto_const_nhds
      have hden : Tendsto (fun R : ℝ => hZ.isHermitian.eigenvalues i * R⁻¹ + 1) atTop (nhds 1) := by
        simpa using (h0.const_mul (hZ.isHermitian.eigenvalues i)).add tendsto_const_nhds
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hlog0 : Tendsto (fun R : ℝ => Real.log ((1 + R) / (hZ.isHermitian.eigenvalues i + R)))
        atTop (nhds 0) := by
      change Tendsto (Real.log ∘ fun R : ℝ => (1 + R) / (hZ.isHermitian.eigenvalues i + R)) atTop (nhds 0)
      simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simpa using (tendsto_const_nhds.add hlog0).const_mul (((Uᴴ * A * U) i i).re)

private lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (Set.Ioc a b ×ˢ Set.Ioc c d) (volume.prod volume)) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hF' : Integrable (Function.uncurry fun x y => F (x, y))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rwa [Measure.prod_restrict]
  exact MeasureTheory.integral_integral_swap hF'

private lemma continuousOn_resolvent_t {d : ℕ} {σ ω : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.PosDef) (hω : ω.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    ContinuousOn (fun t : ℝ => (σ + (t : ℂ) • (ω - σ) + (u : ℂ) • 1)⁻¹) (Set.Icc 0 1) := by
  have hcont_mat : Continuous (fun t : ℝ => σ + (t : ℂ) • (ω - σ) + (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hinv_eq : ∀ t : ℝ, (σ + (t : ℂ) • (ω - σ) + (u : ℂ) • 1)⁻¹ =
      ((σ + (t : ℂ) • (ω - σ) + (u : ℂ) • 1).det)⁻¹ • (σ + (t : ℂ) • (ω - σ) + (u : ℂ) • 1).adjugate := fun t => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp_rw [hinv_eq]
  refine ((continuous_det_mat hcont_mat).continuousOn.inv₀ fun t ht => ?_).smul
    (continuous_adjugate_mat hcont_mat).continuousOn
  have hZ : (σ + (t : ℂ) • (ω - σ) + (u : ℂ) • 1).PosDef :=
    posDef_add_smul_one (posDef_segment hσ hω ht.1 ht.2) hu
  rw [hZ.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hZ.eigenvalues_pos i))

private lemma exact_finite_R_Z_inv_id {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z.PosDef) (hZtr : Z.trace = 1) {u : ℝ} (hu : 0 ≤ u) :
    (Z * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (Z + (u : ℂ) • 1)⁻¹)).trace.re =
    (1 + u)⁻¹ - (d : ℝ) + u * (Z + (u : ℂ) • 1)⁻¹.trace.re := by
  have hZu := posDef_add_smul_one hZ hu
  have hmul : Z * (Z + (u : ℂ) • 1)⁻¹ = 1 - (u : ℂ) • (Z + (u : ℂ) • 1)⁻¹ := by
    have h1 : (Z + (u : ℂ) • 1) * (Z + (u : ℂ) • 1)⁻¹ = 1 := posDef_mul_inv hZu
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h1
    exact eq_sub_of_add_eq h1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hmul, Matrix.trace_sub,
    Matrix.trace_smul, hZtr, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, mul_one]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.natCast_re,
    Fintype.card_fin]
  ring

private lemma exact_finite_R_diff_u {d : ℕ} {ω σ : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosDef) (hσ : σ.PosDef) {R u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) R) :
    let X := ω - σ
    let Zt : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => σ + (t : ℂ) • X
    u * ((ω + (u : ℂ) • 1)⁻¹.trace.re - (σ + (u : ℂ) • 1)⁻¹.trace.re) =
    ∫ t in (0 : ℝ)..1, (-u * (X * (Zt t + (u : ℂ) • 1)⁻¹ * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) := by
  intro X Zt
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (1 * (Zt s + (u : ℂ) • 1)⁻¹).trace.re)
        (-(1 * (Zt t + (u : ℂ) • 1)⁻¹ * X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_trace_resolvent_t hσ hω hu.1 ht.1 ht.2
  have h1 : ContinuousOn (fun t : ℝ => (Zt t + (u : ℂ) • 1)⁻¹) (Set.Icc 0 1) :=
    continuousOn_resolvent_t hσ hω hu.1
  have hcont_t : ContinuousOn (fun t : ℝ =>
      -(1 * (Zt t + (u : ℂ) • 1)⁻¹ * X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) (Set.Icc 0 1) :=
    (continuousOn_trace_mat (((continuousOn_const.mul h1).mul continuousOn_const).mul h1)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_t.intervalIntegrable_of_Icc zero_le_one)
  have hZ1 : Zt 1 = ω := by simp [Zt, X]
  have hZ0 : Zt 0 = σ := by simp [Zt]
  simp only [hZ1, hZ0, Matrix.one_mul] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hcyc : ((Zt t + (u : ℂ) • 1)⁻¹ * X * (Zt t + (u : ℂ) • 1)⁻¹).trace =
      (X * (Zt t + (u : ℂ) • 1)⁻¹ * (Zt t + (u : ℂ) • 1)⁻¹).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [hcyc]; ring

private lemma exact_finite_R_ibp_u {d : ℕ} {ω σ : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosDef) (hσ : σ.PosDef) {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let X := ω - σ
    let Zt : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s => σ + (s : ℂ) • X
    (∫ u in (0 : ℝ)..R, (-u * (X * (Zt t + (u : ℂ) • 1)⁻¹ * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)) =
    R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re -
      ∫ u in (0 : ℝ)..R, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re := by
  intro X Zt
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun v : ℝ => v * (X * (Zt t + (v : ℂ) • 1)⁻¹).trace.re)
        ((X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re +
          (-u * (X * (Zt t + (u : ℂ) • 1)⁻¹ * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)) u := by
    intro u hu
    rw [Set.uIcc_of_le hR] at hu
    have h1 := (hasDerivAt_id' u).fun_mul (hasDerivAt_trace_resolvent_u (X := X) (posDef_segment hσ hω ht.1 ht.2) hu.1)
    convert h1 using 1; ring
  have hcont_inv := continuousOn_resolvent_u (posDef_segment hσ hω ht.1 ht.2) R hR
  have hcont1 : ContinuousOn (fun u : ℝ => (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) (Set.Icc 0 R) :=
    continuousOn_trace_mat ((continuousOn_const (c := X)).mul hcont_inv)
  have hcont2' : ContinuousOn (fun u : ℝ =>
      -u * (X * (Zt t + (u : ℂ) • 1)⁻¹ * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) (Set.Icc 0 R) :=
    continuousOn_id.neg.mul (continuousOn_trace_mat (((continuousOn_const (c := X)).mul hcont_inv).mul hcont_inv))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont2').intervalIntegrable_of_Icc hR)
  rw [zero_mul, sub_zero, intervalIntegral.integral_add
    (hcont1.intervalIntegrable_of_Icc hR) (hcont2'.intervalIntegrable_of_Icc hR)] at hftc
  linarith

private lemma exact_finite_R_tri_u {d : ℕ} {ω σ : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosDef) (hσ : σ.PosDef) {R u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) R) :
    let X := ω - σ
    let Zt : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s => σ + (s : ℂ) • X
    (∫ t in (0 : ℝ)..1, ((X * (σ + (u : ℂ) • 1)⁻¹).trace.re - (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)) =
    ∫ s in (0 : ℝ)..1, (1 - s) * (X * (Zt s + (u : ℂ) • 1)⁻¹ * X * (Zt s + (u : ℂ) • 1)⁻¹).trace.re := by
  intro X Zt
  have h1 : ContinuousOn (fun s : ℝ => (Zt s + (u : ℂ) • 1)⁻¹) (Set.Icc 0 1) :=
    continuousOn_resolvent_t hσ hω hu.1
  have hcont_s : ContinuousOn (fun s : ℝ =>
      (X * (Zt s + (u : ℂ) • 1)⁻¹ * X * (Zt s + (u : ℂ) • 1)⁻¹).trace.re) (Set.Icc 0 1) :=
    continuousOn_trace_mat ((((continuousOn_const (c := X)).mul h1).mul (continuousOn_const (c := X))).mul h1)
  have hinner : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (X * (σ + (u : ℂ) • 1)⁻¹).trace.re - (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re =
      ∫ s in (0 : ℝ)..t, (X * (Zt s + (u : ℂ) • 1)⁻¹ * X * (Zt s + (u : ℂ) • 1)⁻¹).trace.re := by
    intro t ht
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ => -(X * (Zt r + (u : ℂ) • 1)⁻¹).trace.re)
          ((X * (Zt s + (u : ℂ) • 1)⁻¹ * X * (Zt s + (u : ℂ) • 1)⁻¹).trace.re) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hd := (hasDerivAt_trace_resolvent_t (A := X) hσ hω hu.1 hs.1 (hs.2.trans ht.2)).fun_neg
      exact hd.congr_deriv (neg_neg _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont_s.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hZ0 : Zt 0 = σ := by simp [Zt]
    rw [hZ0] at hftc
    linarith
  rw [intervalIntegral.integral_congr (fun t ht => hinner t (by rwa [Set.uIcc_of_le zero_le_one] at ht))]
  exact integral_triangle_eq hcont_s

/-- Exact finite-`R` integral Taylor identity. -/
private lemma exact_finite_R_identity {d : ℕ} {ω σ : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosDef) (hσ : σ.PosDef) (hω_tr : ω.trace = 1) (hσ_tr : σ.trace = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    let X := ω - σ
    let Zt : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => σ + (t : ℂ) • X
    (∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (Zt t) R X) =
    (∫ u in (0 : ℝ)..R, (ω * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (ω + (u : ℂ) • 1)⁻¹)).trace.re) -
    (∫ u in (0 : ℝ)..R, (σ * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (σ + (u : ℂ) • 1)⁻¹)).trace.re) -
    (∫ u in (0 : ℝ)..R, (X * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (σ + (u : ℂ) • 1)⁻¹)).trace.re) -
    (∫ t in (0 : ℝ)..1, R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re) := by
  intro X Zt
  have hX_tr : X.trace = 0 := by simp [X, hω_tr, hσ_tr]
  have hcont2 := continuousOn_resolvent_pair hσ hω R
  have hrect_int : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 R) →
      IntegrableOn F (Set.Ioc 0 1 ×ˢ Set.Ioc 0 R) (volume.prod volume) := by
    intro F hF
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hFub1 : (∫ u in (0 : ℝ)..R, ∫ t in (0 : ℝ)..1,
      (-u * (X * (Zt t + (u : ℂ) • 1)⁻¹ * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)) =
      ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..R,
        (-u * (X * (Zt t + (u : ℂ) • 1)⁻¹ * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        -p.2 * (X * (Zt p.1 + (p.2 : ℂ) • 1)⁻¹ * (Zt p.1 + (p.2 : ℂ) • 1)⁻¹).trace.re)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 R) :=
      continuous_snd.neg.continuousOn.mul (continuousOn_trace_mat ((continuousOn_const.mul hcont2).mul hcont2))
    exact (intervalIntegral_swap zero_le_one hR (hrect_int hcont)).symm
  have hFub2 : (∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (Zt t) R X) =
      ∫ u in (0 : ℝ)..R, ∫ t in (0 : ℝ)..1,
        (1 - t) * (X * (Zt t + (u : ℂ) • 1)⁻¹ * X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re := by
    have h1 : ∀ t : ℝ, (1 - t) * resolventFormR (Zt t) R X =
        ∫ u in (0 : ℝ)..R, (1 - t) * (X * (Zt t + (u : ℂ) • 1)⁻¹ * X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re := by
      intro t; unfold resolventFormR; rw [intervalIntegral.integral_const_mul]
    simp_rw [h1]
    let F2 : ℝ × ℝ → ℝ := fun p =>
      (1 - p.1) * (X * (Zt p.1 + (p.2 : ℂ) • 1)⁻¹ * X * (Zt p.1 + (p.2 : ℂ) • 1)⁻¹).trace.re
    have hcont : ContinuousOn F2 (Set.Icc 0 1 ×ˢ Set.Icc 0 R) :=
      (continuous_const.sub continuous_fst).continuousOn.mul
        (continuousOn_trace_mat ((((continuousOn_const (c := X)).mul hcont2).mul (continuousOn_const (c := X))).mul hcont2))
    exact intervalIntegral_swap (F := F2) zero_le_one hR (hrect_int hcont)
  have hint_X : IntegrableOn (fun p : ℝ × ℝ => (X * (Zt p.1 + (p.2 : ℂ) • 1)⁻¹).trace.re)
      (Set.Ioc 0 1 ×ˢ Set.Ioc 0 R) (volume.prod volume) :=
    hrect_int (continuousOn_trace_mat (continuousOn_const.mul hcont2))
  have hFub3 : (∫ u in (0 : ℝ)..R, ∫ t in (0 : ℝ)..1, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) =
      ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..R, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re :=
    (intervalIntegral_swap zero_le_one hR hint_X).symm
  have hΦ_diff : (∫ u in (0 : ℝ)..R, (ω * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (ω + (u : ℂ) • 1)⁻¹)).trace.re) -
      (∫ u in (0 : ℝ)..R, (σ * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (σ + (u : ℂ) • 1)⁻¹)).trace.re) =
      ∫ u in (0 : ℝ)..R, u * ((ω + (u : ℂ) • 1)⁻¹.trace.re - (σ + (u : ℂ) • 1)⁻¹.trace.re) := by
    have hcont_Z : ∀ {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef) (hZtr : Z.trace = 1),
        IntervalIntegrable (fun u : ℝ => (Z * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          (Z + (u : ℂ) • 1)⁻¹)).trace.re) volume 0 R := by
      intro Z hZ hZtr
      have hcont_u : ContinuousOn (fun u : ℝ => (1 + u)⁻¹ - (d : ℝ) + u * (Z + (u : ℂ) • 1)⁻¹.trace.re)
          (Set.Icc 0 R) :=
        ((continuousOn_inv_const_add 1 zero_lt_one R).sub continuousOn_const).add
          (continuousOn_id.mul (continuousOn_trace_mat (continuousOn_resolvent_u hZ R hR)))
      exact (hcont_u.congr fun u hu => exact_finite_R_Z_inv_id hZ hZtr hu.1).intervalIntegrable_of_Icc hR
    rw [← intervalIntegral.integral_sub (hcont_Z hω hω_tr) (hcont_Z hσ hσ_tr)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hR] at hu
    rw [exact_finite_R_Z_inv_id hω hω_tr hu.1, exact_finite_R_Z_inv_id hσ hσ_tr hu.1]; ring
  have hΨ_eq : (∫ u in (0 : ℝ)..R, (X * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (σ + (u : ℂ) • 1)⁻¹)).trace.re) =
      -(∫ u in (0 : ℝ)..R, (X * (σ + (u : ℂ) • 1)⁻¹).trace.re) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      hX_tr, smul_zero, zero_sub, Complex.neg_re]
  have hE_sub : (∫ t in (0 : ℝ)..1, (R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re -
      ∫ u in (0 : ℝ)..R, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)) =
      (∫ t in (0 : ℝ)..1, R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re) -
      (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..R, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) := by
    have hcont_E1 : ContinuousOn (fun t : ℝ => R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re) (Set.Icc 0 1) :=
      continuousOn_const.mul (continuousOn_trace_mat (continuousOn_const.mul
        (continuousOn_resolvent_t hσ hω hR)))
    have hcont_E2 : IntervalIntegrable (fun t : ℝ => ∫ u in (0 : ℝ)..R, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)
        volume 0 1 := by
      have hint_prod : Integrable (fun p : ℝ × ℝ => (X * (Zt p.1 + (p.2 : ℂ) • 1)⁻¹).trace.re)
          ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 R))) := by
        rwa [Measure.prod_restrict]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hint_prod.integral_prod_left.congr
        (Filter.Eventually.of_forall fun t => (intervalIntegral.integral_of_le hR).symm)
    exact intervalIntegral.integral_sub (hcont_E1.intervalIntegrable_of_Icc zero_le_one) hcont_E2
  have htri_sum : (∫ u in (0 : ℝ)..R, ∫ t in (0 : ℝ)..1,
      ((X * (σ + (u : ℂ) • 1)⁻¹).trace.re - (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)) =
      (∫ u in (0 : ℝ)..R, (X * (σ + (u : ℂ) • 1)⁻¹).trace.re) -
      (∫ u in (0 : ℝ)..R, ∫ t in (0 : ℝ)..1, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) := by
    have h1 : ∀ u ∈ Set.Icc (0 : ℝ) R,
        (∫ t in (0 : ℝ)..1, ((X * (σ + (u : ℂ) • 1)⁻¹).trace.re - (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)) =
        (X * (σ + (u : ℂ) • 1)⁻¹).trace.re - ∫ t in (0 : ℝ)..1, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re := by
      intro u hu
      have hcont_t : ContinuousOn (fun t : ℝ => (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re) (Set.Icc 0 1) :=
        continuousOn_trace_mat ((continuousOn_const (c := X)).mul (continuousOn_resolvent_t hσ hω hu.1))
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_t.intervalIntegrable_of_Icc zero_le_one),
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [intervalIntegral.integral_congr (fun u hu => h1 u (by rwa [Set.uIcc_of_le hR] at hu))]
    have hcont_s1 : ContinuousOn (fun u : ℝ => (X * (σ + (u : ℂ) • 1)⁻¹).trace.re) (Set.Icc 0 R) :=
      continuousOn_trace_mat ((continuousOn_const (c := X)).mul (continuousOn_resolvent_u hσ R hR))
    have hcont_s2 : IntervalIntegrable (fun u : ℝ => ∫ t in (0 : ℝ)..1, (X * (Zt t + (u : ℂ) • 1)⁻¹).trace.re)
        volume 0 R := by
      have hint_prod : Integrable (fun p : ℝ × ℝ => (X * (Zt p.1 + (p.2 : ℂ) • 1)⁻¹).trace.re)
          ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 R))) := by
        rwa [Measure.prod_restrict]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact hint_prod.integral_prod_right.congr
        (Filter.Eventually.of_forall fun u => (intervalIntegral.integral_of_le zero_le_one).symm)
    exact intervalIntegral.integral_sub (hcont_s1.intervalIntegrable_of_Icc hR) hcont_s2
  rw [hFub2, intervalIntegral.integral_congr (fun u hu => (exact_finite_R_tri_u hω hσ (by rwa [Set.uIcc_of_le hR] at hu)).symm),
    htri_sum, hFub3, hΦ_diff, hΨ_eq]
  rw [intervalIntegral.integral_congr (fun u hu => exact_finite_R_diff_u hω hσ (by rwa [Set.uIcc_of_le hR] at hu)),
    hFub1, intervalIntegral.integral_congr (fun t ht => exact_finite_R_ibp_u hω hσ hR (by rwa [Set.uIcc_of_le zero_le_one] at ht)),
    hE_sub]
  ring

/-- Error term `∫ t in 0..1, R * Re Tr(X (Z_t + R I)⁻¹) → 0` as `R → ∞`. -/
private lemma tendsto_error_term {d : ℕ} {ω σ : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosDef) (hσ : σ.PosDef) (hω_tr : ω.trace = 1) (hσ_tr : σ.trace = 1) :
    let X := ω - σ
    let Zt : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => σ + (t : ℂ) • X
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..1, R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re)
      atTop (nhds 0) := by
  intro X Zt
  have hX_tr : X.trace = 0 := by simp [X, hω_tr, hσ_tr]
  have hZt_tr : ∀ t : ℝ, (Zt t).trace = 1 := fun t => by
    simp [Zt, Matrix.trace_add, Matrix.trace_smul, hσ_tr, hX_tr]
  let C : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖
  have hbound : ∀ R : ℝ, 0 < R → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re| ≤ C / R := by
    intro R hR t ht
    have hZ := posDef_segment hσ hω ht.1 ht.2
    let U : Matrix (Fin d) (Fin d) ℂ := hZ.isHermitian.eigenvectorUnitary
    have hU_r : U * Uᴴ = 1 := Unitary.coe_mul_star_self hZ.isHermitian.eigenvectorUnitary
    have hident : (R : ℂ) • (Zt t + (R : ℂ) • 1)⁻¹ - 1 =
        -(U * Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i / (hZ.isHermitian.eigenvalues i + R) : ℝ) : ℂ)) * Uᴴ) := by
      have hres := resolvent_spectral hZ (le_of_lt hR)
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * 1 * Uᴴ := by rw [Matrix.mul_one, hU_r]
      calc (R : ℂ) • (Zt t + (R : ℂ) • 1)⁻¹ - 1
          = (R : ℂ) • (U * Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + R)⁻¹ : ℝ) : ℂ)) * Uᴴ) -
            U * 1 * Uᴴ := by rw [← hres, ← h1]
        _ = U * ((R : ℂ) • Matrix.diagonal (fun i => (((hZ.isHermitian.eigenvalues i + R)⁻¹ : ℝ) : ℂ)) - 1) * Uᴴ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = -(U * Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i / (hZ.isHermitian.eigenvalues i + R) : ℝ) : ℂ)) * Uᴴ) := by
            rw [← Matrix.neg_mul, ← Matrix.mul_neg]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              have hden : hZ.isHermitian.eigenvalues i + R ≠ 0 := ne_of_gt (by linarith [hZ.eigenvalues_pos i])
              simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
                Matrix.neg_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one,
                ← Complex.ofReal_sub, ← Complex.ofReal_neg]
              congr 1; field_simp [hden]; ring
            · simp [hij]
    have hre_eq : R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re =
        (X * ((R : ℂ) • (Zt t + (R : ℂ) • 1)⁻¹ - 1)).trace.re := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        hX_tr, sub_zero, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hre_eq, hident, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, abs_neg]
    let M := U * Matrix.diagonal (fun i => ((hZ.isHermitian.eigenvalues i / (hZ.isHermitian.eigenvalues i + R) : ℝ) : ℂ)) * Uᴴ
    have hμ_le1 : ∀ i : Fin d, hZ.isHermitian.eigenvalues i ≤ 1 := by
      intro i
      have hsum : ∑ k : Fin d, hZ.isHermitian.eigenvalues k = 1 := by
        have h := congrArg Complex.re hZ.isHermitian.trace_eq_sum_eigenvalues
        rw [hZt_tr t, Complex.one_re] at h
        simpa using h.symm
      have hle := Finset.single_le_sum (fun k _ => le_of_lt (hZ.eigenvalues_pos k)) (Finset.mem_univ i)
      linarith
    have hM_entry : ∀ j i : Fin d, ‖M j i‖ ≤ 1 / R := by
      intro j i
      have hM_eq : M j i = ∑ k : Fin d, U j k *
          ((hZ.isHermitian.eigenvalues k / (hZ.isHermitian.eigenvalues k + R) : ℝ) : ℂ) * star (U i k) := by
        simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hM_eq]
      have hrow : ∀ r : Fin d, ∑ k : Fin d, ‖U r k‖ ^ 2 = 1 := by
        intro r
        have hr := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => (A r r).re) hU_r
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Complex.one_re, Complex.re_sum] at hr
        convert hr using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      calc ‖∑ k : Fin d, U j k * ((hZ.isHermitian.eigenvalues k / (hZ.isHermitian.eigenvalues k + R) : ℝ) : ℂ) * star (U i k)‖
          ≤ ∑ k : Fin d, ‖U j k * ((hZ.isHermitian.eigenvalues k / (hZ.isHermitian.eigenvalues k + R) : ℝ) : ℂ) * star (U i k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k : Fin d, (1 / R) * (‖U j k‖ * ‖U i k‖) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real]
            have hfrac_nn : 0 ≤ hZ.isHermitian.eigenvalues k / (hZ.isHermitian.eigenvalues k + R) :=
              div_nonneg (le_of_lt (hZ.eigenvalues_pos k)) (by linarith [hZ.eigenvalues_pos k])
            have hfrac_le : hZ.isHermitian.eigenvalues k / (hZ.isHermitian.eigenvalues k + R) ≤ 1 / R := by
              rw [div_le_div_iff₀ (by linarith [hZ.eigenvalues_pos k]) hR]
              nlinarith [hμ_le1 k, hZ.eigenvalues_pos k]
            rw [Real.norm_of_nonneg hfrac_nn]
            have hnn : 0 ≤ ‖U j k‖ * ‖U i k‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
            calc ‖U j k‖ * (hZ.isHermitian.eigenvalues k / (hZ.isHermitian.eigenvalues k + R)) * ‖U i k‖
                = (hZ.isHermitian.eigenvalues k / (hZ.isHermitian.eigenvalues k + R)) * (‖U j k‖ * ‖U i k‖) := by ring
              _ ≤ (1 / R) * (‖U j k‖ * ‖U i k‖) := mul_le_mul_of_nonneg_right hfrac_le hnn
        _ = (1 / R) * ∑ k : Fin d, ‖U j k‖ * ‖U i k‖ := by rw [← Finset.mul_sum]
        _ ≤ (1 / R) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (le_of_lt hR))
            have hhalf : ∑ k : Fin d, ‖U j k‖ * ‖U i k‖ ≤
                (1 / 2) * (∑ k : Fin d, ‖U j k‖ ^ 2 + ∑ k : Fin d, ‖U i k‖ ^ 2) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖U j k‖ - ‖U i k‖)]
            rw [hrow j, hrow i] at hhalf; linarith
        _ = 1 / R := mul_one _
    calc |(X * M).trace.re| ≤ ‖(X * M).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X i j * M j i‖ := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ * (1 / R) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM_entry j i) (norm_nonneg _)
      _ = C / R := by simp only [C, ← Finset.sum_mul, div_eq_mul_inv, one_mul]
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.norm_eq_abs]
  dsimp only [id_eq]
  have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
    (f := fun t => R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re)
  have hcont_abs : ContinuousOn (fun t : ℝ => |R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re|) (Set.Icc 0 1) :=
    continuous_abs.comp_continuousOn (continuousOn_const.mul (continuousOn_trace_mat (continuousOn_const.mul
      (continuousOn_resolvent_t hσ hω (le_of_lt hR)))))
  calc |∫ t in (0 : ℝ)..1, R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re|
      ≤ ∫ t in (0 : ℝ)..1, |R * (X * (Zt t + (R : ℂ) • 1)⁻¹).trace.re| := hle
    _ ≤ ∫ _t in (0 : ℝ)..1, C / R :=
        intervalIntegral.integral_mono_on zero_le_one (hcont_abs.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const (fun t ht => hbound R hR t ht)
    _ = C / R := by simp

/-- Finite-`R` integral Taylor formula and `R → ∞` limit for `D(ω ‖ σ)` on strictly positive
definite density matrices `ω, σ > 0`. -/
theorem tendsto_integral_resolventFormR {d : ℕ} {ω σ : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosDef) (hσ : σ.PosDef) (hω_tr : ω.trace = 1) (hσ_tr : σ.trace = 1) :
    Tendsto (fun R : ℝ =>
      ∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (σ + (t : ℂ) • (ω - σ)) R (ω - σ))
      atTop (nhds (Real.log 2 * relEntropyPosDef hω hσ)) := by
  let X := ω - σ
  have hlim_comb : (ω * matLog hω).trace.re - (σ * matLog hσ).trace.re - (X * matLog hσ).trace.re - 0 =
      Real.log 2 * relEntropyPosDef hω hσ := by
    unfold relEntropyPosDef
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [mul_div_cancel₀ _ hlog2_ne, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hX : (X * matLog hσ).trace.re = (ω * matLog hσ).trace.re - (σ * matLog hσ).trace.re := by
      simp [X, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith
  rw [← hlim_comb]
  refine Filter.Tendsto.congr' ?_
    ((((tendsto_log_approx hω ω).sub (tendsto_log_approx hσ σ)).sub (tendsto_log_approx hσ X)).sub
      (tendsto_error_term hω hσ hω_tr hσ_tr))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (exact_finite_R_identity hω hσ hω_tr hσ_tr hR).symm

/-- **Klein's inequality** for positive definite density matrices: `0 ≤ D(ω ‖ σ)`. -/
theorem relEntropyPosDef_nonneg {d : ℕ} {ω σ : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosDef) (hσ : σ.PosDef) (hω_tr : ω.trace = 1) (hσ_tr : σ.trace = 1) :
    0 ≤ relEntropyPosDef hω hσ := by
  have htend := tendsto_integral_resolventFormR hω hσ hω_tr hσ_tr
  have hnn : ∀ᶠ R : ℝ in atTop,
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) * resolventFormR (σ + (t : ℂ) • (ω - σ)) R (ω - σ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_
    exact mul_nonneg (sub_nonneg.mpr ht.2)
      (resolventFormR_nonneg (posDef_segment hσ hω ht.1 ht.2) (hω.isHermitian.sub hσ.isHermitian) hR)
  have hge := ge_of_tendsto htend hnn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

private lemma matLog_eq_of_unitary_diag_lim {d : ℕ} (M V : Matrix (Fin d) (Fin d) ℂ)
    (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i)
    (hresV : ∀ u : ℝ, 0 ≤ u → (M + (u : ℂ) • 1)⁻¹ = V * Matrix.diagonal (fun i => (((ν i + u)⁻¹ : ℝ) : ℂ)) * Vᴴ)
    (hVr : V * Vᴴ = 1) (r s : Fin d) :
    Tendsto (fun R : ℝ =>
      ∫ u in (0 : ℝ)..R, ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (M + (u : ℂ) • 1)⁻¹) r s)
      atTop (nhds ((V * Matrix.diagonal (fun i => (Real.log (ν i) : ℂ)) * Vᴴ) r s)) := by
  have hpt : ∀ R : ℝ, 0 ≤ R →
      (∫ u in (0 : ℝ)..R, ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (M + (u : ℂ) • 1)⁻¹) r s) =
      ∑ i : Fin d, V r i * ((Real.log (ν i) + Real.log ((1 + R) / (ν i + R)) : ℝ) : ℂ) * star (V s i) := by
    intro R hR
    have h1 : ∀ u ∈ Set.Icc (0 : ℝ) R,
        ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (M + (u : ℂ) • 1)⁻¹) r s =
        ∑ i : Fin d, V r i * (((1 + u)⁻¹ - (ν i + u)⁻¹ : ℝ) : ℂ) * star (V s i) := by
      intro u hu
      have h1V : (((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          V * Matrix.diagonal (fun _ => (((1 + u : ℝ)⁻¹ : ℝ) : ℂ)) * Vᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVr]
      have hsub : (((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (M + (u : ℂ) • 1)⁻¹ =
          V * (Matrix.diagonal (fun _ => (((1 + u : ℝ)⁻¹ : ℝ) : ℂ)) -
            Matrix.diagonal (fun i => (((ν i + u)⁻¹ : ℝ) : ℂ))) * Vᴴ := by
        rw [h1V, hresV u hu.1, Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [intervalIntegral.integral_congr (fun u hu => h1 u (by rwa [Set.uIcc_of_le hR] at hu))]
    rw [intervalIntegral_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hconst : (∫ u in (0 : ℝ)..R, V r i * (((1 + u)⁻¹ - (ν i + u)⁻¹ : ℝ) : ℂ) * star (V s i)) =
          (V r i * star (V s i)) * ((∫ u in (0 : ℝ)..R, ((1 + u)⁻¹ - (ν i + u)⁻¹) : ℝ) : ℂ) := by
        have hrew : ∀ u : ℝ, V r i * (((1 + u)⁻¹ - (ν i + u)⁻¹ : ℝ) : ℂ) * star (V s i) =
            (V r i * star (V s i)) * (((1 + u)⁻¹ - (ν i + u)⁻¹ : ℝ) : ℂ) := fun u => by ring
        simp_rw [hrew, intervalIntegral.integral_const_mul]
        congr 1
        exact Complex.ofRealCLM.intervalIntegral_comp_comm
          (((continuousOn_inv_const_add 1 zero_lt_one R).sub
            (continuousOn_inv_const_add (ν i) (hν i) R)).intervalIntegrable_of_Icc hR)
      rw [hconst]
      have hint_real : (∫ u in (0 : ℝ)..R, ((1 + u)⁻¹ - (ν i + u)⁻¹)) =
          Real.log (ν i) + Real.log ((1 + R) / (ν i + R)) := by
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (ν i + x))
              ((1 + u)⁻¹ - (ν i + u)⁻¹) u := by
          intro u hu; rw [Set.uIcc_of_le hR] at hu
          have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹) u := by
            have hne : (1 : ℝ) + id u ≠ 0 := ne_of_gt (by dsimp; linarith [hu.1])
            simpa [one_div] using ((hasDerivAt_id u).const_add 1).log hne
          have hd2 : HasDerivAt (fun x : ℝ => Real.log (ν i + x)) ((ν i + u)⁻¹) u := by
            have hne : ν i + id u ≠ 0 := ne_of_gt (by dsimp; linarith [hu.1, hν i])
            simpa [one_div] using ((hasDerivAt_id u).const_add (ν i)).log hne
          exact hd1.sub hd2
        have hcont : ContinuousOn (fun u : ℝ => (1 + u)⁻¹ - (ν i + u)⁻¹) (Set.Icc 0 R) :=
          (continuousOn_inv_const_add 1 zero_lt_one R).sub
            (continuousOn_inv_const_add (ν i) (hν i) R)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hR),
          add_zero, add_zero, Real.log_one, zero_sub, sub_neg_eq_add, add_comm,
          Real.log_div (by linarith) (by linarith [hν i])]
      rw [hint_real]; ring
    · intro i _
      have hcont : ContinuousOn (fun u : ℝ => V r i * (((1 + u)⁻¹ - (ν i + u)⁻¹ : ℝ) : ℂ) * star (V s i))
          (Set.Icc 0 R) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_inv_const_add 1 zero_lt_one R).sub
            (continuousOn_inv_const_add (ν i) (hν i) R)))).mul continuousOn_const
      exact hcont.intervalIntegrable_of_Icc hR
  have hrhs_eq : (V * Matrix.diagonal (fun i => (Real.log (ν i) : ℂ)) * Vᴴ) r s =
      ∑ i : Fin d, V r i * (Real.log (ν i) : ℂ) * star (V s i) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs_eq]
  refine Filter.Tendsto.congr' (f₁ := fun R : ℝ =>
      ∑ i : Fin d, V r i * ((Real.log (ν i) + Real.log ((1 + R) / (ν i + R)) : ℝ) : ℂ) * star (V s i)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hpt R hR).symm
  · refine tendsto_sum _ fun i _ => ?_
    have hratio : Tendsto (fun R : ℝ => (1 + R) / (ν i + R)) atTop (nhds 1) := by
      have hrew : ∀ᶠ R : ℝ in atTop, (1 + R) / (ν i + R) = (R⁻¹ + 1) / (ν i * R⁻¹ + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hden : ν i + R ≠ 0 := ne_of_gt (by linarith [hν i])
        field_simp [ne_of_gt hR, hden]
      refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
      have h0 : Tendsto (fun R : ℝ => R⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      have hnum : Tendsto (fun R : ℝ => R⁻¹ + 1) atTop (nhds 1) := by
        simpa using h0.add tendsto_const_nhds
      have hden : Tendsto (fun R : ℝ => ν i * R⁻¹ + 1) atTop (nhds 1) := by
        simpa using (h0.const_mul (ν i)).add tendsto_const_nhds
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hlog0 : Tendsto (fun R : ℝ => Real.log ((1 + R) / (ν i + R))) atTop (nhds 0) := by
      change Tendsto (Real.log ∘ fun R : ℝ => (1 + R) / (ν i + R)) atTop (nhds 0)
      simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    have hsum_r : Tendsto (fun R : ℝ => Real.log (ν i) + Real.log ((1 + R) / (ν i + R)))
        atTop (nhds (Real.log (ν i))) := by
      simpa using tendsto_const_nhds.add hlog0
    have hc : Tendsto (fun R : ℝ => ((Real.log (ν i) + Real.log ((1 + R) / (ν i + R)) : ℝ) : ℂ))
        atTop (nhds (Real.log (ν i) : ℂ)) := by
      change Tendsto (Complex.ofReal ∘ fun R : ℝ => Real.log (ν i) + Real.log ((1 + R) / (ν i + R)))
        atTop (nhds (Real.log (ν i) : ℂ))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hsum_r
    exact (hc.const_mul (V r i)).mul_const (star (V s i))

set_option maxHeartbeats 400000 in
/-- Uniqueness of `matLog`: if `M = U diag(μ) Uᴴ` with unitary `U` and `μ > 0`,
then `matLog hM = U diag(ln μ) Uᴴ`. -/
lemma matLog_eq_of_unitary_diag {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef)
    (U : Matrix (Fin d) (Fin d) ℂ) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i)
    (hdiag : M = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) :
    matLog hM = U * Matrix.diagonal (fun i => (Real.log (μ i) : ℂ)) * Uᴴ := by
  have hresU : ∀ u : ℝ, 0 ≤ u →
      (M + (u : ℂ) • 1)⁻¹ = U * Matrix.diagonal (fun i => (((μ i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    intro u hu
    apply Matrix.inv_eq_right_inv
    have h1 : (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (u : ℂ)) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUr]
    have hadd : M + (u : ℂ) • 1 = U * Matrix.diagonal (fun i => ((μ i + u : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag, h1, ← Matrix.add_mul, ← Matrix.mul_add]
      apply congrArg (· * Uᴴ); apply congrArg (U * ·)
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hadd, unitary_diag_mul_diag U hUl]
    have hdiag1 : Matrix.diagonal (fun i => ((μ i + u : ℝ) : ℂ) * (((μ i + u)⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
        rw [mul_inv_cancel₀ (ne_of_gt (by linarith [hμ i])), Complex.ofReal_one]
      · simp [hij]
    rw [hdiag1, Matrix.mul_one, hUr]
  rw [matLog_def]
  ext r s
  have h1 := matLog_eq_of_unitary_diag_lim M (eigenUnitary hM.isHermitian)
    hM.isHermitian.eigenvalues hM.eigenvalues_pos (fun u hu => resolvent_spectral hM hu)
    (eigenUnitary_mul_conjTranspose hM.isHermitian) r s
  have h2 := matLog_eq_of_unitary_diag_lim M U μ hμ hresU hUr r s
  exact tendsto_nhds_unique h1 h2

/-- `matLog (A ⊗ B) = (matLog A) ⊗ I + I ⊗ (matLog B)` for positive definite `A, B`. -/
lemma matLog_kron {dA dB : ℕ} {A : Matrix (Fin dA) (Fin dA) ℂ} {B : Matrix (Fin dB) (Fin dB) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (kronMat A B).PosDef) :
    matLog hAB =
      kronMat (matLog hA) (1 : Matrix (Fin dB) (Fin dB) ℂ) +
      kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (matLog hB) := by
  let UA := eigenUnitary hA.isHermitian
  let UB := eigenUnitary hB.isHermitian
  have hUA_l : UAᴴ * UA = 1 := eigenUnitary_conjTranspose_mul hA.isHermitian
  have hUA_r : UA * UAᴴ = 1 := eigenUnitary_mul_conjTranspose hA.isHermitian
  have hUB_l : UBᴴ * UB = 1 := eigenUnitary_conjTranspose_mul hB.isHermitian
  have hUB_r : UB * UBᴴ = 1 := eigenUnitary_mul_conjTranspose hB.isHermitian
  let UAB := kronMat UA UB
  have hUAB_l : UABᴴ * UAB = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, hUA_l, hUB_l, kronMat_one]
  have hUAB_r : UAB * UABᴴ = 1 := by
    rw [kronMat_conjTranspose, kronMat_mul, hUA_r, hUB_r, kronMat_one]
  let μAB : Fin (dA * dB) → ℝ := fun idx =>
    let hBpos : 0 < dB := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.2
    hA.isHermitian.eigenvalues ⟨idx.1 / dB, Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩ *
    hB.isHermitian.eigenvalues ⟨idx.1 % dB, Nat.mod_lt _ hBpos⟩
  have hμAB_pos : ∀ idx, 0 < μAB idx := fun idx => mul_pos (hA.eigenvalues_pos _) (hB.eigenvalues_pos _)
  have hdiag : kronMat A B = UAB * Matrix.diagonal (fun idx => (μAB idx : ℂ)) * UABᴴ := by
    have hA_spec : A = UA * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * UAᴴ :=
      eigenUnitary_spectral hA.isHermitian
    have hB_spec : B = UB * Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) * UBᴴ :=
      eigenUnitary_spectral hB.isHermitian
    calc kronMat A B
        = kronMat (UA * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * UAᴴ)
            (UB * Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) * UBᴴ) := by
          rw [← hA_spec, ← hB_spec]
      _ = UAB * kronMat (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)))
            (Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ))) * UABᴴ := by
          simp only [UAB, kronMat_conjTranspose, kronMat_mul]
      _ = UAB * Matrix.diagonal (fun idx => (μAB idx : ℂ)) * UABᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [kronMat, μAB]
          · have hne : (i.1 / dB ≠ j.1 / dB) ∨ (i.1 % dB ≠ j.1 % dB) := by
              by_contra h; push Not at h
              apply hij; ext
              rw [← Nat.div_add_mod i.1 dB, ← Nat.div_add_mod j.1 dB, h.1, h.2]
            simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply_ne _ hij]
            rcases hne with h1 | h2
            · have hneA : (⟨i.1 / dB, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩ : Fin dA) ≠
                  ⟨j.1 / dB, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩ := fun he => h1 (congrArg Fin.val he)
              rw [Matrix.diagonal_apply_ne _ hneA, zero_mul]
            · have hneB : (⟨i.1 % dB, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ i.2)⟩ : Fin dB) ≠
                  ⟨j.1 % dB, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ j.2)⟩ :=
                fun he => h2 (congrArg Fin.val he)
              rw [Matrix.diagonal_apply_ne _ hneB, mul_zero]
  rw [matLog_eq_of_unitary_diag hAB UAB hUAB_l hUAB_r μAB hμAB_pos hdiag]
  rw [matLog_def hA, matLog_def hB]
  have h1A : (1 : Matrix (Fin dA) (Fin dA) ℂ) = UA * 1 * UAᴴ := by rw [Matrix.mul_one, hUA_r]
  have h1B : (1 : Matrix (Fin dB) (Fin dB) ℂ) = UB * 1 * UBᴴ := by rw [Matrix.mul_one, hUB_r]
  have hrhs1 : kronMat (UA * Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) * UAᴴ)
      (1 : Matrix (Fin dB) (Fin dB) ℂ) =
      UAB * kronMat (Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ))) 1 * UABᴴ := by
    conv_lhs => rw [h1B]
    simp only [UAB, kronMat_conjTranspose, kronMat_mul]
  have hrhs2 : kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ)
      (UB * Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ)) * UBᴴ) =
      UAB * kronMat 1 (Matrix.diagonal (fun j => (Real.log (hB.isHermitian.eigenvalues j) : ℂ))) * UABᴴ := by
    conv_lhs => rw [h1A]
    simp only [UAB, kronMat_conjTranspose, kronMat_mul]
  rw [hrhs1, hrhs2, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, kronMat, Matrix.of_apply,
      Matrix.one_apply_eq, mul_one, one_mul, μAB]
    rw [Real.log_mul (ne_of_gt (hA.eigenvalues_pos _)) (ne_of_gt (hB.eigenvalues_pos _)), Complex.ofReal_add]
  · have hne : (i.1 / dB ≠ j.1 / dB) ∨ (i.1 % dB ≠ j.1 % dB) := by
      by_contra h; push Not at h
      apply hij; ext
      rw [← Nat.div_add_mod i.1 dB, ← Nat.div_add_mod j.1 dB, h.1, h.2]
    simp only [Matrix.diagonal_apply_ne _ hij, Matrix.add_apply, kronMat, Matrix.of_apply]
    rcases hne with h1 | h2
    · have hneA : (⟨i.1 / dB, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩ : Fin dA) ≠
          ⟨j.1 / dB, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩ := fun he => h1 (congrArg Fin.val he)
      rw [Matrix.diagonal_apply_ne _ hneA, Matrix.one_apply_ne hneA, zero_mul, zero_mul, add_zero]
    · have hneB : (⟨i.1 % dB, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ i.2)⟩ : Fin dB) ≠
          ⟨j.1 % dB, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ j.2)⟩ :=
        fun he => h2 (congrArg Fin.val he)
      rw [Matrix.diagonal_apply_ne _ hneB, Matrix.one_apply_ne hneB, mul_zero, mul_zero, add_zero]

/-- Row-major equivalence `Fin dA × Fin dB ≃ Fin (dA * dB)` matching `kronMat` and `partialTraceA/B`. -/
private def rowMajorEquiv (dA dB : ℕ) : Fin dA × Fin dB ≃ Fin (dA * dB) where
  toFun p := ⟨p.1.1 * dB + p.2.1, by
    have h1 := p.1.2; have h2 := p.2.2
    calc p.1.1 * dB + p.2.1 < p.1.1 * dB + dB := Nat.add_lt_add_left h2 _
      _ = (p.1.1 + 1) * dB := by ring
      _ ≤ dA * dB := Nat.mul_le_mul_right dB h1⟩
  invFun idx :=
    have hBpos : 0 < dB := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ idx.2
    (⟨idx.1 / dB, Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩,
     ⟨idx.1 % dB, Nat.mod_lt _ hBpos⟩)
  left_inv p := by
    have hBpos : 0 < dB := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ p.2.2
    ext
    · dsimp; rw [mul_comm p.1.1 dB, Nat.mul_add_div hBpos, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp; rw [mul_comm p.1.1 dB, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv idx := by
    ext; dsimp; rw [mul_comm, Nat.div_add_mod]

/-- For strictly positive definite `ω` and `σ = ω_A ⊗ ω_B`, `D(ω ‖ ω_A ⊗ ω_B) = I(A:B)_ω`. -/
lemma relEntropyPosDef_eq_mutualInfo {dA dB : ℕ} {ω : DensityMatrix (dA * dB)}
    (hω : ω.mat.PosDef) (hA : (marginalA ω).mat.PosDef) (hB : (marginalB ω).mat.PosDef) :
    let σ := kronDensity (marginalA ω) (marginalB ω)
    ∀ hσ : σ.mat.PosDef, relEntropyPosDef hω hσ = quantumMutualInfo ω := by
  intro σ hσ
  let e : Fin dA × Fin dB ≃ Fin (dA * dB) := rowMajorEquiv dA dB
  have hdiv_e : ∀ (a : Fin dA) (b : Fin dB), (e (a, b)).1 / dB = a.1 := fun a b => by
    have hBpos : 0 < dB := Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ b.2
    change (a.1 * dB + b.1) / dB = a.1
    rw [mul_comm a.1 dB, Nat.mul_add_div hBpos, Nat.div_eq_of_lt b.2, add_zero]
  have hmod_e : ∀ (a : Fin dA) (b : Fin dB), (e (a, b)).1 % dB = b.1 := fun a b => by
    change (a.1 * dB + b.1) % dB = b.1
    rw [mul_comm a.1 dB, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  have htrA : (ω.mat * kronMat (matLog hA) (1 : Matrix (Fin dB) (Fin dB) ℂ)).trace =
      ((marginalA ω).mat * matLog hA).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, marginalA, partialTraceB, kronMat,
      Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    trans ∑ b : Fin dB, ∑ a₂ : Fin dA, ω.mat (e (a₁, b)) (e (a₂, b)) * matLog hA a₂ a₁
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [hdiv_e, hmod_e]
        left; rfl
      · intro b₂ _ hb₂
        have hne : (⟨(e (a₂, b₂)).1 % dB, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ b.2)⟩ : Fin dB) ≠
            ⟨(e (a₁, b)).1 % dB, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ b.2)⟩ := by
          intro h; apply hb₂; ext
          have hv := congrArg Fin.val h; dsimp at hv; rwa [hmod_e, hmod_e] at hv
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => rfl
  have htrB : (ω.mat * kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (matLog hB)).trace =
      ((marginalB ω).mat * matLog hB).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, marginalB, partialTraceA, kronMat,
      Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    trans ∑ a : Fin dA, ∑ b₂ : Fin dB, ω.mat (e (a, b₁)) (e (a, b₂)) * matLog hB b₂ b₁
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [hdiv_e, hmod_e]
        left; rfl
      · intro a₂ _ ha₂
        have hne : (⟨(e (a₂, b₂)).1 / dB, Nat.div_lt_of_lt_mul (by have := (e (a₂, b₂)).2; nlinarith)⟩ : Fin dA) ≠
            ⟨(e (a, b₁)).1 / dB, Nat.div_lt_of_lt_mul (by have := (e (a, b₁)).2; nlinarith)⟩ := by
          intro h; apply ha₂; ext
          have hv := congrArg Fin.val h; dsimp at hv; rwa [hdiv_e, hdiv_e] at hv
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => rfl
  unfold relEntropyPosDef quantumMutualInfo
  have hσ_log : matLog hσ =
      kronMat (matLog hA) (1 : Matrix (Fin dB) (Fin dB) ℂ) +
      kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (matLog hB) :=
    matLog_kron hA hB hσ
  rw [hσ_log, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
    htrA, htrB, Complex.sub_re, Complex.add_re,
    trace_mul_matLog_eq_neg_entropy hω,
    trace_mul_matLog_eq_neg_entropy hA,
    trace_mul_matLog_eq_neg_entropy hB,
    matEntropy_eq_vonNeumannEntropy, matEntropy_eq_vonNeumannEntropy,
    matEntropy_eq_vonNeumannEntropy]
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2_ne]
  ring

end

end InfoTheory.PaperProofs.QubitHolevoStability
