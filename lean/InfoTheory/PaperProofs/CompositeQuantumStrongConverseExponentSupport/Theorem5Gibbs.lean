import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem4Covering
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 5: Correlated Nulls — Markov Chains and Non-Commuting 1D Quantum Gibbs States

This module formalizes **Theorem 5 (`thm:gibbs`)** of `main.tex`:
- **Part 1 (`theorem5_part1_markov`):** Uniformly positive composite classical Markov chains
  (`min P(y|x) ≥ κ > 0`): exact pointwise single-cut bound `M^{(L₁+L₂)} ≥ κ (M^{(L₁)} ⊗ M^{(L₂)})`,
  multi-cut bound `Δ_sep(A) = 0`, and all-rate strong converse equality `s_lower = s_upper = H`.
- **Part 2 (`theorem5_part2_commuting_gibbs`):** Commuting 1D finite-range Gibbs hulls:
  `dMax (gibbsState β H₀) (gibbsState β (H₀ + V)) ≤ 2 β ‖V‖_op`, `Δ_sep(A) = 0`, and all-rate equality.
- **Part 3(i) (`theorem5_part3_i_loewner_expansional_equiv`, `theorem5_part3_i_weyl_Z_bound`,
  `theorem5_part3_i_multicut_chaining`):** Exact Löwner–expansional equivalence
  `e^{-β(H₀+V)} ≥ K^{-2} e^{-β H₀} ↔ ‖e^{-β H₀/2} e^{β(H₀+V)/2}‖_∞ ≤ K`, Weyl partition-function
  bound `e^{-β ‖V‖_∞} Z_{H₀} ≤ Z_{H₀+V} ≤ e^{β ‖V‖_∞} Z_{H₀}`, sequential multi-cut chaining
  `D_max ≤ m (2 log K + β C(R) J)`, and `Δ_sep = 0` ⇒ all-rate equality.
- **Part 3(ii) (`theorem5_part3_ii_bch_bound`):** Self-contained high-temperature BCH + Grönwall
  bound `‖e^{-β H₀/2} e^{β(H₀+V)/2}‖_∞ ≤ K_BCH(β, J̃, J, R)` for `0 < β < (J̃ (R - 1))⁻¹`.
- **Part 3(iii) (`theorem5_part3_iii_araki_extension`):** All-temperature 1D extension parameterized
  by the cited 1D Araki expansional constant `K_Araki(β, J, R) < ∞`.
-/

set_option autoImplicit false

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

noncomputable local instance instNormedAlgebraRatMatrix {D : ℕ} : NormedAlgebra ℚ (Matrix (Fin D) (Fin D) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin D) (Fin D) ℂ)

/-! ### 0. Operator Norm, Matrix Exponential, and Spectral Foundations -/

/-- Spectral / operator-norm bound `‖A‖_∞ ≤ K` encoded equivalently as `0 ≤ K ∧ Aᴴ * A ≤ K^2 • 1`. -/
def opNormLe {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (K : ℝ) : Prop :=
  0 ≤ K ∧ Aᴴ * A ≤ ((K ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)

/-- Equivalence of `opNormLe A K` with the quadratic-form bound `‖A x‖₂^2 ≤ K^2 ‖x‖₂^2`. -/
lemma opNormLe_iff_quad {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (K : ℝ) :
    opNormLe A K ↔ 0 ≤ K ∧ ∀ x : Fin D → ℂ,
      (star (A.mulVec x) ⬝ᵥ A.mulVec x).re ≤ K ^ 2 * (star x ⬝ᵥ x).re := by
  constructor
  · rintro ⟨hK, hle⟩
    refine ⟨hK, fun x => ?_⟩
    have h1 := Complex.nonneg_iff.mp ((Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x)
    have hre := h1.1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    have hA : star x ⬝ᵥ (Aᴴ * A).mulVec x = star (A.mulVec x) ⬝ᵥ A.mulVec x := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1; ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hA] at hre; linarith
  · rintro ⟨hK, hq⟩
    refine ⟨hK, Matrix.le_iff.mpr ?_⟩
    have hH : (((K ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - Aᴴ * A).IsHermitian := by
      refine Matrix.IsHermitian.sub ?_ (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    have hA : star x ⬝ᵥ (Aᴴ * A).mulVec x = star (A.mulVec x) ⬝ᵥ A.mulVec x := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1; ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have hstar_im : ∀ y : Fin D → ℂ, (star y ⬝ᵥ y).im = 0 := fun y => by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by simp [Complex.mul_im]; ring
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      hA, smul_eq_mul, Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [hq x]
    · rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        hstar_im x, hstar_im (A.mulVec x), mul_zero, sub_zero]

/-- For a Hermitian matrix `V`, `opNormLe V v` is equivalent to `0 ≤ v ∧ -v • 1 ≤ V ∧ V ≤ v • 1`. -/
lemma opNormLe_hermitian_iff {D : ℕ} {V : Matrix (Fin D) (Fin D) ℂ} (hV : V.IsHermitian) {v : ℝ} :
    opNormLe V v ↔ 0 ≤ v ∧ (-((v : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≤ V ∧
      V ≤ ((v : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hV.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hsp : V = U * Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose, Function.comp_def] using hV.spectral_theorem
  have hV2 : Vᴴ * V = U * Matrix.diagonal (fun i => (((hV.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hV.eq]; conv_lhs => rw [hsp]
    calc U * Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
            rw [hUstarU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; by_cases h : i = j
            · subst h; simp [sq]
            · simp [Matrix.diagonal_apply_ne _ h]
  have hone_diag : ∀ c : ℝ, ((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
      U * Matrix.diagonal (fun _ : Fin D => ((c : ℝ) : ℂ)) * Uᴴ := fun c => by
    rw [show Matrix.diagonal (fun _ : Fin D => ((c : ℝ) : ℂ)) = ((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) by
        ext i j; by_cases h : i = j <;> simp [h],
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
  have hdiag_psd : ∀ f : Fin D → ℝ,
      (U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ).PosSemidef ↔ ∀ i, 0 ≤ f i := fun f => by
    constructor
    · intro h i
      have h1 := h.conjTranspose_mul_mul_same U
      have heq : Uᴴ * (U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ) * U =
          Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) := by
        calc Uᴴ * (U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ) * U
            = (Uᴴ * U) * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
      rw [heq, Matrix.posSemidef_diagonal_iff] at h1
      exact (Complex.nonneg_iff.mp (h1 i)).1
    · intro hf
      have hd : (Matrix.diagonal (fun i => ((f i : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; rw [Complex.nonneg_iff]; exact ⟨hf i, rfl⟩
      exact hd.mul_mul_conjTranspose_same U
  constructor
  · rintro ⟨hv, hle⟩
    rw [Matrix.le_iff, hV2, hone_diag (v ^ 2), ← Matrix.sub_mul, ← Matrix.mul_sub] at hle
    have hsub_eq : Matrix.diagonal (fun _ : Fin D => ((v ^ 2 : ℝ) : ℂ)) -
        Matrix.diagonal (fun i => (((hV.eigenvalues i) ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((v ^ 2 - (hV.eigenvalues i) ^ 2 : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hsub_eq, hdiag_psd] at hle
    refine ⟨hv, ?_, ?_⟩
    · rw [Matrix.le_iff, neg_smul, sub_neg_eq_add, hsp, hone_diag v, ← Matrix.add_mul, ← Matrix.mul_add]
      have hadd_eq : Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) +
          Matrix.diagonal (fun _ : Fin D => ((v : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => ((hV.eigenvalues i + v : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hadd_eq, hdiag_psd]; intro i; nlinarith [hle i]
    · rw [Matrix.le_iff, hsp, hone_diag v, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hsub2 : Matrix.diagonal (fun _ : Fin D => ((v : ℝ) : ℂ)) -
          Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => ((v - hV.eigenvalues i : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hsub2, hdiag_psd]; intro i; nlinarith [hle i]
  · rintro ⟨hv, hlo, hhi⟩
    refine ⟨hv, ?_⟩
    rw [Matrix.le_iff, neg_smul, sub_neg_eq_add, hsp, hone_diag v, ← Matrix.add_mul, ← Matrix.mul_add] at hlo
    have hadd_eq : Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) +
        Matrix.diagonal (fun _ : Fin D => ((v : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((hV.eigenvalues i + v : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hadd_eq, hdiag_psd] at hlo
    rw [Matrix.le_iff, hsp, hone_diag v, ← Matrix.sub_mul, ← Matrix.mul_sub] at hhi
    have hsub2 : Matrix.diagonal (fun _ : Fin D => ((v : ℝ) : ℂ)) -
        Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((v - hV.eigenvalues i : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hsub2, hdiag_psd] at hhi
    rw [Matrix.le_iff, hV2, hone_diag (v ^ 2), ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsub_eq : Matrix.diagonal (fun _ : Fin D => ((v ^ 2 : ℝ) : ℂ)) -
        Matrix.diagonal (fun i => (((hV.eigenvalues i) ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((v ^ 2 - (hV.eigenvalues i) ^ 2 : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hsub_eq, hdiag_psd]; intro i; nlinarith [hlo i, hhi i]

/-- `opNormLe` is invariant under conjugate transpose: `‖A‖_∞ ≤ K ↔ ‖Aᴴ‖_∞ ≤ K`. -/
lemma opNormLe_conjTranspose_iff {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (K : ℝ) :
    opNormLe Aᴴ K ↔ opNormLe A K := by
  -- Use `A * Aᴴ ≤ K^2 • 1 ↔ Aᴴ * A ≤ K^2 • 1` via `⟨Aᴴ x, Aᴴ x⟩ ≤ K^2 ⟨x, x⟩`!
  -- Actually `opNormLe_iff_quad`: `‖A‖ ≤ K ↔ ∀ x y, |⟨y, A x⟩| ≤ K ‖x‖ ‖y‖` (Cauchy–Schwarz)!
  have hcs : ∀ (M : Matrix (Fin D) (Fin D) ℂ) (hK : 0 ≤ K),
      (∀ x : Fin D → ℂ, (star (M.mulVec x) ⬝ᵥ M.mulVec x).re ≤ K ^ 2 * (star x ⬝ᵥ x).re) →
      (∀ x : Fin D → ℂ, (star (Mᴴ.mulVec x) ⬝ᵥ Mᴴ.mulVec x).re ≤ K ^ 2 * (star x ⬝ᵥ x).re) := by
    intro M hK hM x
    set y : Fin D → ℂ := Mᴴ.mulVec x
    -- `‖y‖^2 = ⟨y, Mᴴ x⟩ = ⟨M y, x⟩`, so by Cauchy–Schwarz `‖y‖^4 ≤ ‖M y‖^2 ‖x‖^2 ≤ K^2 ‖y‖^2 ‖x‖^2`!
    have hinner : star y ⬝ᵥ y = star (M.mulVec y) ⬝ᵥ x := by
      have h1 : star (M.mulVec y) ⬝ᵥ x = (star y ᵥ* Mᴴ) ⬝ᵥ x := by
        congr 1; ext i
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [h1, Matrix.dotProduct_mulVec]
    have hnorm_nn : ∀ v : Fin D → ℂ, 0 ≤ (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by
        have : (star (v i) * v i).re = Complex.normSq (v i) := by
          simp [Complex.mul_re, Complex.normSq_apply]
        rw [this]; exact Complex.normSq_nonneg _
    -- Cauchy–Schwarz in `ℂ^D`: `(Re ⟨u, v⟩)^2 ≤ ⟨u, u⟩.re * ⟨v, v⟩.re`!
    have hCS : ∀ u v : Fin D → ℂ, ((star u ⬝ᵥ v).re) ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
      intro u v
      by_cases hu0 : (star u ⬝ᵥ u).re = 0
      · have hu_zero : ∀ i, u i = 0 := fun i => by
          have hsum : ∑ k : Fin D, Complex.normSq (u k) = 0 := by
            have h := hu0
            simp only [dotProduct, Pi.star_apply, Complex.re_sum] at h
            rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
            simp [Complex.mul_re, Complex.normSq_apply]
          have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hsum i (Finset.mem_univ i)
          exact Complex.normSq_eq_zero.mp hi
        have hdot0 : star u ⬝ᵥ v = 0 := by simp [dotProduct, hu_zero]
        rw [hdot0, Complex.zero_re, zero_pow two_ne_zero, hu0, zero_mul]
      · have hu_pos : 0 < (star u ⬝ᵥ u).re := lt_of_le_of_ne (hnorm_nn u) (Ne.symm hu0)
        set t : ℝ := (star u ⬝ᵥ v).re / (star u ⬝ᵥ u).re
        have hnn := hnorm_nn (v - ((t : ℝ) : ℂ) • u)
        have hexp : (star (v - ((t : ℝ) : ℂ) • u) ⬝ᵥ (v - ((t : ℝ) : ℂ) • u)).re =
            (star v ⬝ᵥ v).re - 2 * t * (star u ⬝ᵥ v).re + t ^ 2 * (star u ⬝ᵥ u).re := by
          have h1 : star (v - ((t : ℝ) : ℂ) • u) = star v - ((t : ℝ) : ℂ) • star u := by
            ext i; simp
          rw [h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hsym : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
            have hconj : star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by
              simp [dotProduct, mul_comm]
            have := congrArg Complex.re hconj
            simpa [Complex.star_def] using this
          simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hsym]
          ring
        rw [hexp] at hnn
        have hmul := mul_le_mul_of_nonneg_right hnn hu_pos.le
        have ht_mul : t * (star u ⬝ᵥ u).re = (star u ⬝ᵥ v).re := div_mul_cancel₀ _ hu_pos.ne'
        nlinarith [sq_nonneg t]
    have h4 := hCS (M.mulVec y) x
    rw [← hinner] at h4
    have hMy := hM y
    have hsq : ((star y ⬝ᵥ y).re) ^ 2 ≤ K ^ 2 * (star y ⬝ᵥ y).re * (star x ⬝ᵥ x).re := by
      calc ((star y ⬝ᵥ y).re) ^ 2 ≤ (star (M.mulVec y) ⬝ᵥ M.mulVec y).re * (star x ⬝ᵥ x).re := h4
        _ ≤ (K ^ 2 * (star y ⬝ᵥ y).re) * (star x ⬝ᵥ x).re :=
            mul_le_mul_of_nonneg_right hMy (hnorm_nn x)
    by_cases hy0 : (star y ⬝ᵥ y).re = 0
    · rw [hy0]; exact mul_nonneg (sq_nonneg K) (hnorm_nn x)
    · have hy_pos : 0 < (star y ⬝ᵥ y).re := lt_of_le_of_ne (hnorm_nn y) (Ne.symm hy0)
      nlinarith
  rw [opNormLe_iff_quad, opNormLe_iff_quad]
  constructor
  · rintro ⟨hK, h⟩; refine ⟨hK, ?_⟩
    have := hcs Aᴴ hK h; simpa [Matrix.conjTranspose_conjTranspose] using this
  · rintro ⟨hK, h⟩; exact ⟨hK, hcs A hK h⟩

/-- Matrix exponential `exp(A)` for Hermitian/general complex matrices via `NormedSpace.exp`.
For Hermitian `H`, we also provide its exact spectral representation `U * diag(e^{λ_i}) * Uᴴ`. -/
noncomputable def matExp {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  if h : H.IsHermitian then
    (h.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
      Matrix.diagonal (fun i => ((Real.exp (h.eigenvalues i) : ℝ) : ℂ)) *
      star (h.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  else 1

/-- Spectral representation of `matExp` for any unitary diagonalization of a Hermitian matrix `H`. -/
lemma matExp_eq_of_unitary_diag {D : ℕ} {H U : Matrix (Fin D) (Fin D) ℂ}
    (hUU : U * star U = 1) (hUstarU : star U * U = 1) (μ : Fin D → ℝ)
    (hH_eq : H = U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * star U) :
    matExp H = U * Matrix.diagonal (fun i => ((Real.exp (μ i) : ℝ) : ℂ)) * star U := by
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, hH_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2
  simp only [matExp, hH, ↓reduceDIte]
  set V : Matrix (Fin D) (Fin D) ℂ := ↑hH.eigenvectorUnitary
  have hVV : V * star V = 1 := Unitary.coe_mul_star_self _
  have hVstarV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hsp : H = V * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star V := by
    simpa [Unitary.conjStarAlgAut_apply, V, Function.comp_def] using hH.spectral_theorem
  set W : Matrix (Fin D) (Fin D) ℂ := star V * U
  have hcomm : Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * W =
      W * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) := by
    calc Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (star V * U)
        = star V * (V * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star V) * U := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (star V) V, hVstarV, Matrix.one_mul]
      _ = star V * H * U := by rw [← hsp]
      _ = star V * (U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * star U) * U := by rw [hH_eq]
      _ = (star V * U) * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) := by
            simp only [Matrix.mul_assoc]; rw [hUstarU, Matrix.mul_one]
  have hW_zero : ∀ i j, hH.eigenvalues i ≠ μ j → W i j = 0 := fun i j hne => by
    have hij := congrFun (congrFun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hdiff : (((hH.eigenvalues i - μ j : ℝ) : ℂ)) * W i j = 0 := by
      rw [Complex.ofReal_sub, sub_mul]; exact sub_eq_zero.mpr (by rw [hij, mul_comm])
    rcases mul_eq_zero.mp hdiff with h0 | hw0
    · exfalso; exact hne (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0))
    · exact hw0
  have hcomm_exp : Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) * W =
      W * Matrix.diagonal (fun i => ((Real.exp (μ i) : ℝ) : ℂ)) := by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : hH.eigenvalues i = μ j
    · rw [h, mul_comm]
    · rw [hW_zero i j h, mul_zero, zero_mul]
  calc V * Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) * star V
      = V * Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) * (star V * (U * star U)) := by
          rw [hUU, Matrix.mul_one]
    _ = V * (Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) * W) * star U := by
          simp [W, Matrix.mul_assoc]
    _ = V * (W * Matrix.diagonal (fun i => ((Real.exp (μ i) : ℝ) : ℂ))) * star U := by rw [hcomm_exp]
    _ = (V * star V) * U * Matrix.diagonal (fun i => ((Real.exp (μ i) : ℝ) : ℂ)) * star U := by
          simp [W, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => ((Real.exp (μ i) : ℝ) : ℂ)) * star U := by
          rw [hVV, Matrix.one_mul]

/-- For Hermitian `H`, `matExp H` is strictly positive definite (`PosDef`). -/
lemma matExp_posDef {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    (matExp H).PosDef := by
  simp only [matExp, hH, ↓reduceDIte]
  have hd : (Matrix.diagonal (fun i : Fin D => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i
    exact Complex.pos_iff.mpr ⟨Real.exp_pos _, rfl⟩
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hH.eigenvectorUnitary
  have h1 := hd.mul_mul_conjTranspose_same (B := U) (by
      intro x y hxy
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
      have h2 := congrArg (· ᵥ* star U) hxy
      dsimp only at h2
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hUU,
        Matrix.vecMul_one, Matrix.vecMul_one] at h2
      exact h2)
  exact h1

/-- `matExp` turns real scalar multiples into matrix powers: `matExp (t • H) = matRpow (matExp H) t` for Hermitian `H`. -/
lemma matExp_smul {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    matExp (((t : ℝ) : ℂ) • H) = matRpow (matExp H) t := by
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hH.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsp : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using hH.spectral_theorem
  have htH : ((t : ℝ) : ℂ) • H = U * Matrix.diagonal (fun i => ((t * hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hsp]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [matExp_eq_of_unitary_diag hUU hUstarU _ htH]
  have hexpH : matExp H = U * Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) * star U :=
    matExp_eq_of_unitary_diag hUU hUstarU _ hsp
  rw [matRpow_eq_of_unitary_diag hUU hUstarU _ hexpH t]
  congr 2; ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.diagonal_apply_eq]
    rw [ite_eq_right_iff.mpr fun h0 => absurd h0 (not_le.mpr (Real.exp_pos _)),
      ← Real.exp_mul, mul_comm]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- `matExp (s • H) * matExp (t • H) = matExp ((s + t) • H)` for Hermitian `H`. -/
lemma matExp_smul_mul {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) (s t : ℝ) :
    matExp (((s : ℝ) : ℂ) • H) * matExp (((t : ℝ) : ℂ) • H) = matExp (((s + t : ℝ) : ℂ) • H) := by
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hH.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsp : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using hH.spectral_theorem
  have hsc : ∀ c : ℝ, matExp (((c : ℝ) : ℂ) • H) =
      U * Matrix.diagonal (fun i => ((Real.exp (c * hH.eigenvalues i) : ℝ) : ℂ)) * star U := fun c =>
    matExp_eq_of_unitary_diag hUU hUstarU (fun i => c * hH.eigenvalues i) (by
      conv_lhs => rw [hsp]; rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases h : i = j <;> simp [h])
  rw [hsc s, hsc t, hsc (s + t)]
  calc U * Matrix.diagonal (fun i => ((Real.exp (s * hH.eigenvalues i) : ℝ) : ℂ)) * star U *
        (U * Matrix.diagonal (fun i => ((Real.exp (t * hH.eigenvalues i) : ℝ) : ℂ)) * star U)
      = U * (Matrix.diagonal (fun i => ((Real.exp (s * hH.eigenvalues i) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((Real.exp (t * hH.eigenvalues i) : ℝ) : ℂ))) * star U := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul]
    _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; by_cases h : i = j
            · subst h; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, ← Real.exp_add, add_mul]
            · simp [Matrix.diagonal_apply_ne _ h]

/-- `matExp 0 = 1`. -/
lemma matExp_zero {D : ℕ} : matExp (0 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  have h := matExp_eq_of_unitary_diag (H := (0 : Matrix (Fin D) (Fin D) ℂ))
    (U := (1 : Matrix (Fin D) (Fin D) ℂ)) (by simp) (by simp)
    (fun _ => (0 : ℝ)) (by ext i j; by_cases h : i = j <;> simp [h])
  rw [h]; ext i j; by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Partition function `Z_H(β) = Tr(e^{-β H})`. -/
noncomputable def partitionFunc {D : ℕ} (β : ℝ) (H : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (matExp (-((β : ℝ) : ℂ) • H)).trace.re

/-- Gibbs state `ρ_H(β) = e^{-β H} / Z_H(β)`. -/
noncomputable def gibbsState {D : ℕ} (β : ℝ) (H : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  (((partitionFunc β H)⁻¹ : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H)

/-- For Hermitian `H` on `Fin D` with `0 < D`, `0 < partitionFunc β H`. -/
lemma partitionFunc_pos {D : ℕ} (hD : 0 < D) (β : ℝ) {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    0 < partitionFunc β H := by
  have hβH : (-((β : ℝ) : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
  have hpd := matExp_posDef hβH
  unfold partitionFunc
  have htr : (matExp (-((β : ℝ) : ℂ) • H)).trace.re =
      ∑ i : Fin D, Real.exp (hβH.eigenvalues i) := by
    simp only [matExp, hβH, ↓reduceDIte, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  rw [htr]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hD⟩, Finset.mem_univ _⟩

/-- For Hermitian `H` on `Fin D` (`0 < D`), `gibbsState β H ∈ DensitySet D`. -/
lemma gibbsState_mem_densitySet {D : ℕ} (hD : 0 < D) (β : ℝ) {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    gibbsState β H ∈ DensitySet D := by
  have hβH : (-((β : ℝ) : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
  have hZ := partitionFunc_pos hD β hH
  refine ⟨posSemidef_smul_real (matExp_posDef hβH).posSemidef (inv_nonneg.mpr hZ.le), ?_⟩
  unfold gibbsState
  rw [Matrix.trace_smul, smul_eq_mul]
  have him : (matExp (-((β : ℝ) : ℂ) • H)).trace.im = 0 := by
    simp only [matExp, hβH, ↓reduceDIte, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  have htr_eq : (matExp (-((β : ℝ) : ℂ) • H)).trace = ((partitionFunc β H : ℝ) : ℂ) :=
    Complex.ext rfl him
  rw [htr_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hZ.ne', Complex.ofReal_one]

/-- `matExp` agrees with `NormedSpace.exp` for Hermitian matrices (needed for BCH + Grönwall). -/
lemma matExp_eq_normedSpace_exp {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    matExp H = NormedSpace.exp H := by
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hH.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsp : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using hH.spectral_theorem
  let u : (Matrix (Fin D) (Fin D) ℂ)ˣ := ⟨U, star U, hUU, hUstarU⟩
  have hconj_exp : NormedSpace.exp H =
      U * NormedSpace.exp (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))) * star U := by
    conv_lhs => rw [hsp]
    exact NormedSpace.exp_units_conj u (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)))
  rw [hconj_exp]
  simp only [matExp, hH, ↓reduceDIte]
  congr 2
  have hpow_diag : ∀ k : ℕ, (Matrix.diagonal (fun i : Fin D => ((hH.eigenvalues i : ℝ) : ℂ))) ^ k =
      Matrix.diagonal (fun i => (((hH.eigenvalues i : ℝ) : ℂ)) ^ k) := by
    intro k; induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k ih =>
        rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases h : i = j
        · subst h; simp [pow_succ]
        · simp [Matrix.diagonal_apply_ne _ h]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  ext i j
  have hcomp : ∀ k : ℕ, (((k.factorial : ℂ)⁻¹ • (Matrix.diagonal (fun l : Fin D => ((hH.eigenvalues l : ℝ) : ℂ))) ^ k)) i j =
      if i = j then ((k.factorial : ℂ)⁻¹ * (((hH.eigenvalues i : ℝ) : ℂ) ^ k)) else 0 := fun k => by
    rw [hpow_diag k, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, h]
  let L : Matrix (Fin D) (Fin D) ℂ →L[ℂ] ℂ :=
    ⟨{ toFun := fun M => M i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl },
     LinearMap.continuous_of_finiteDimensional _⟩
  have heval : (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (Matrix.diagonal (fun l : Fin D => ((hH.eigenvalues l : ℝ) : ℂ))) ^ k) i j =
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • (Matrix.diagonal (fun l : Fin D => ((hH.eigenvalues l : ℝ) : ℂ))) ^ k) i j :=
    L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) (Matrix.diagonal (fun l : Fin D => ((hH.eigenvalues l : ℝ) : ℂ))))
  change Matrix.diagonal (fun i => ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ)) i j =
    (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (Matrix.diagonal (fun l : Fin D => ((hH.eigenvalues l : ℝ) : ℂ))) ^ k) i j
  rw [heval]
  by_cases hij : i = j
  · subst hij
    simp only [hcomp, ↓reduceIte, Matrix.diagonal_apply_eq]
    rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simp [smul_eq_mul]
  · simp [hcomp, hij, Matrix.diagonal_apply_ne _ hij]

/-- Commuting Hermitian matrices satisfy `matExp (A + B) = matExp A * matExp B`. -/
lemma matExp_add_of_commute {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : Commute A B) :
    matExp (A + B) = matExp A * matExp B := by
  rw [matExp_eq_normedSpace_exp (hA.add hB), matExp_eq_normedSpace_exp hA, matExp_eq_normedSpace_exp hB]
  exact NormedSpace.exp_add_of_commute hcomm

/-! ### 1. Theorem 5, Part 1: Uniformly Positive Composite Markov Chains -/

/-- Extract the `t`-th coordinate (`0 ≤ t < n`) of an index `x : Fin (d ^ n)` in base `d`. -/
def baseDCoord (d n : ℕ) (x : Fin (d ^ n)) (t : Fin n) : Fin d :=
  ⟨(x.val / d ^ (n - 1 - t.val)) % d,
    Nat.mod_lt _ (by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hn : n ≠ 0 := by intro h; subst h; exact Fin.elim0 t
      have hx : x.val < d ^ n := x.isLt
      have hpow0 : d ^ n = 0 := by rw [hd0]; exact zero_pow hn
      omega)⟩

/-- Classical `n`-step Markov chain law `M_{π, P}^{(n)}(x_1 ⋯ x_n) = π(x_1) ∏_{t=1}^{n-1} P(x_{t+1} | x_t)`
represented as a diagonal density matrix on `Fin (d ^ n)`. -/
def markovMat (d : ℕ) : (n : ℕ) → (π : Fin d → ℝ) → (P : Fin d → Fin d → ℝ) →
    Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0, _, _ => 1
  | n + 1, π, P => Matrix.diagonal fun x =>
      ((π (baseDCoord d (n + 1) x ⟨0, Nat.succ_pos n⟩) *
        ∏ t : Fin n, P (baseDCoord d (n + 1) x ⟨t.val, by omega⟩)
          (baseDCoord d (n + 1) x ⟨t.val + 1, by omega⟩) : ℝ) : ℂ)

/-- **Theorem 5, Part 1 (exact single-cut Markov bound):**
For any probability vector `π` (`0 ≤ π y ≤ 1`), any stochastic kernel `P` with `∀ x y, κ ≤ P x y` (`κ > 0`),
and any `L₁, L₂ ≥ 1`:
`reindexMat (finPowAddEquiv d L₁ L₂) (kronMat (markovMat d L₁ π P) (markovMat d L₂ π P)) ≤ κ⁻¹ • markovMat d (L₁ + L₂) π P`! -/
lemma markovMat_cut_bound {d L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {π : Fin d → ℝ} (hπ_nn : ∀ y, 0 ≤ π y) (hπ_le1 : ∀ y, π y ≤ 1)
    {P : Fin d → Fin d → ℝ} {κ : ℝ} (hP_lb : ∀ x y, κ ≤ P x y) (hκ : 0 < κ) :
    reindexMat (finPowAddEquiv d L₁ L₂) (kronMat (markovMat d L₁ π P) (markovMat d L₂ π P)) ≤
      ((κ⁻¹ : ℝ) : ℂ) • markovMat d (L₁ + L₂) π P := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL₁.ne'
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL₂.ne'
  have hP_nn : ∀ x y, 0 ≤ P x y := fun x y => le_trans hκ.le (hP_lb x y)
  -- Both sides are diagonal matrices on `Fin (d ^ (m₁ + 1 + (m₂ + 1)))`!
  rw [Matrix.le_iff]
  have hdiag_lhs : reindexMat (finPowAddEquiv d (m₁ + 1) (m₂ + 1))
      (kronMat (markovMat d (m₁ + 1) π P) (markovMat d (m₂ + 1) π P)) =
      Matrix.diagonal (fun x : Fin (d ^ (m₁ + 1 + (m₂ + 1))) =>
        let p := finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)
        let x1 : Fin (d ^ (m₁ + 1)) := p.1
        let x2 : Fin (d ^ (m₂ + 1)) := p.2
        ((π (baseDCoord d (m₁ + 1) x1 ⟨0, Nat.succ_pos m₁⟩) *
            ∏ t : Fin m₁, P (baseDCoord d (m₁ + 1) x1 ⟨t.val, by omega⟩)
              (baseDCoord d (m₁ + 1) x1 ⟨t.val + 1, by omega⟩)) *
          (π (baseDCoord d (m₂ + 1) x2 ⟨0, Nat.succ_pos m₂⟩) *
            ∏ t : Fin m₂, P (baseDCoord d (m₂ + 1) x2 ⟨t.val, by omega⟩)
              (baseDCoord d (m₂ + 1) x2 ⟨t.val + 1, by omega⟩)) : ℂ)) := by
    ext i j
    simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
      markovMat, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_mul]
    · simp only [hij, ↓reduceIte]
      have hne : finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm i) ≠
          finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm j) :=
        fun h => hij ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm.injective (finProdFinEquiv.symm.injective h))
      simp only [finProdFinEquiv_symm_apply] at hne ⊢
      by_cases h1 : ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm i).divNat =
          ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm j).divNat
      · have h2 : ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm i).modNat ≠
            ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm j).modNat :=
          fun h2 => hne (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
  have hdiag_rhs : ((κ⁻¹ : ℝ) : ℂ) • markovMat d (m₁ + 1 + (m₂ + 1)) π P =
      Matrix.diagonal (fun x : Fin (d ^ (m₁ + 1 + (m₂ + 1))) =>
        ((κ⁻¹ * (π (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨0, by omega⟩) *
          ∏ t : Fin (m₁ + m₂ + 1), P (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨t.val, by omega⟩)
            (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨t.val + 1, by omega⟩)) : ℝ) : ℂ)) := by
    ext i j
    simp only [markovMat, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_mul]
      congr 2
      have hsum_eq : (m₁ + 1).add m₂ + 1 = m₁ + 1 + (m₂ + 1) := by
        change (m₁ + 1) + m₂ + 1 = m₁ + 1 + (m₂ + 1); omega
      have hprod : ∏ t : Fin ((m₁ + 1).add m₂), P (baseDCoord d ((m₁ + 1).add m₂ + 1) i ⟨t.val, by omega⟩)
            (baseDCoord d ((m₁ + 1).add m₂ + 1) i ⟨t.val + 1, by omega⟩) =
          ∏ t : Fin (m₁ + m₂ + 1), P (baseDCoord d (m₁ + 1 + (m₂ + 1)) i ⟨t.val, by omega⟩)
            (baseDCoord d (m₁ + 1 + (m₂ + 1)) i ⟨t.val + 1, by omega⟩) := by
        let e : Fin ((m₁ + 1).add m₂) ≃ Fin (m₁ + m₂ + 1) := finCongr (by omega)
        rw [← Equiv.prod_comp e.symm]
        refine Finset.prod_congr rfl fun t _ => ?_
        have hb : ∀ (k : ℕ) (hk1 : k < (m₁ + 1).add m₂ + 1) (hk2 : k < m₁ + 1 + (m₂ + 1)),
            baseDCoord d ((m₁ + 1).add m₂ + 1) i ⟨k, hk1⟩ = baseDCoord d (m₁ + 1 + (m₂ + 1)) i ⟨k, hk2⟩ := by
          intro k hk1 hk2; apply Fin.ext; simp only [baseDCoord, hsum_eq]
        simp only [e, finCongr, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.val_cast]
        rw [hb t.val (by omega) (by omega), hb (t.val + 1) (by omega) (by omega)]
      have h0 : baseDCoord d ((m₁ + 1).add m₂ + 1) i ⟨0, by omega⟩ =
          baseDCoord d (m₁ + 1 + (m₂ + 1)) i ⟨0, by omega⟩ := by
        apply Fin.ext; simp only [baseDCoord, hsum_eq]
      rw [h0, hprod]
    · simp [hij]
  rw [hdiag_lhs, hdiag_rhs]
  -- Check coordinate matching between `x` and `(x1, x2)`!
  have hcoord1 : ∀ (x : Fin (d ^ (m₁ + 1 + (m₂ + 1)))) (t : ℕ) (ht : t < m₁ + 1),
      baseDCoord d (m₁ + 1) (finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)).1 ⟨t, ht⟩ =
      baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨t, by omega⟩ := by
    intro x t ht
    apply Fin.ext
    simp only [baseDCoord, finPowAddEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
      finProdFinEquiv_symm_apply, Fin.divNat, finCongr, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.val_cast]
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2; congr 1; omega
  have hcoord2 : ∀ (x : Fin (d ^ (m₁ + 1 + (m₂ + 1)))) (t : ℕ) (ht : t < m₂ + 1),
      baseDCoord d (m₂ + 1) (finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)).2 ⟨t, ht⟩ =
      baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨m₁ + 1 + t, by omega⟩ := by
    intro x t ht
    apply Fin.ext
    simp only [baseDCoord, finPowAddEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
      finProdFinEquiv_symm_apply, Fin.modNat, finCongr, Equiv.coe_fn_mk]
    have hpow_eq : m₁ + 1 + (m₂ + 1) - 1 - (m₁ + 1 + t) = m₂ + 1 - 1 - t := by omega
    rw [hpow_eq]
    have hdiv_mod : (x.val % d ^ (m₂ + 1)) / d ^ (m₂ + 1 - 1 - t) % d =
        (x.val / d ^ (m₂ + 1 - 1 - t)) % d := by
      have hsplit : m₂ + 1 = (m₂ + 1 - 1 - t) + (t + 1) := by omega
      have hpow_s : d ^ (m₂ + 1) = d ^ (m₂ + 1 - 1 - t) * d ^ (t + 1) := by rw [← pow_add, ← hsplit]
      rw [hpow_s, Nat.mod_mul_right_div_self]
      have hdvd : d ∣ d ^ (t + 1) := dvd_pow_self d (Nat.succ_ne_zero t)
      exact Nat.mod_mod_of_dvd _ hdvd
    exact hdiv_mod
  -- Now compare the diagonal entries!
  rw [show Matrix.diagonal (fun x : Fin (d ^ (m₁ + 1 + (m₂ + 1))) =>
        ((κ⁻¹ * (π (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨0, by omega⟩) *
          ∏ t : Fin (m₁ + m₂ + 1), P (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨t.val, by omega⟩)
            (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨t.val + 1, by omega⟩)) : ℝ) : ℂ)) -
      Matrix.diagonal (fun x : Fin (d ^ (m₁ + 1 + (m₂ + 1))) =>
        let p := finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)
        let x1 := p.1
        let x2 := p.2
        ((π (baseDCoord d (m₁ + 1) x1 ⟨0, Nat.succ_pos m₁⟩) *
            ∏ t : Fin m₁, P (baseDCoord d (m₁ + 1) x1 ⟨t.val, by omega⟩)
              (baseDCoord d (m₁ + 1) x1 ⟨t.val + 1, by omega⟩)) *
          (π (baseDCoord d (m₂ + 1) x2 ⟨0, Nat.succ_pos m₂⟩) *
            ∏ t : Fin m₂, P (baseDCoord d (m₂ + 1) x2 ⟨t.val, by omega⟩)
              (baseDCoord d (m₂ + 1) x2 ⟨t.val + 1, by omega⟩)) : ℂ)) =
      Matrix.diagonal (fun x : Fin (d ^ (m₁ + 1 + (m₂ + 1))) =>
        let p := finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)
        let x1 := p.1
        let x2 := p.2
        ((κ⁻¹ * (π (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨0, by omega⟩) *
          ∏ t : Fin (m₁ + m₂ + 1), P (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨t.val, by omega⟩)
            (baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨t.val + 1, by omega⟩)) -
          (π (baseDCoord d (m₁ + 1) x1 ⟨0, Nat.succ_pos m₁⟩) *
            ∏ t : Fin m₁, P (baseDCoord d (m₁ + 1) x1 ⟨t.val, by omega⟩)
              (baseDCoord d (m₁ + 1) x1 ⟨t.val + 1, by omega⟩)) *
          (π (baseDCoord d (m₂ + 1) x2 ⟨0, Nat.succ_pos m₂⟩) *
            ∏ t : Fin m₂, P (baseDCoord d (m₂ + 1) x2 ⟨t.val, by omega⟩)
              (baseDCoord d (m₂ + 1) x2 ⟨t.val + 1, by omega⟩)) : ℝ) : ℂ)) by
    ext i j; by_cases h : i = j <;> simp [h]]
  rw [Matrix.posSemidef_diagonal_iff]
  intro x
  rw [Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  dsimp only
  let c : (t : ℕ) → t < m₁ + 1 + (m₂ + 1) → Fin d := fun t ht => baseDCoord d (m₁ + 1 + (m₂ + 1)) x ⟨t, ht⟩
  have hprod_split : ∏ t : Fin (m₁ + m₂ + 1), P (c t.val (by omega)) (c (t.val + 1) (by omega)) =
      (∏ t : Fin m₁, P (c t.val (by omega)) (c (t.val + 1) (by omega))) *
      P (c m₁ (by omega)) (c (m₁ + 1) (by omega)) *
      (∏ t : Fin m₂, P (c (m₁ + 1 + t.val) (by omega)) (c (m₁ + 1 + t.val + 1) (by omega))) := by
    let f : ℕ → ℝ := fun k => if hk : k < m₁ + m₂ + 1 then P (c k (by omega)) (c (k + 1) (by omega)) else 1
    have hL : ∏ t : Fin (m₁ + m₂ + 1), P (c t.val (by omega)) (c (t.val + 1) (by omega)) =
        ∏ k ∈ Finset.range (m₁ + m₂ + 1), f k := by
      rw [← Fin.prod_univ_eq_prod_range f (m₁ + m₂ + 1)]
      refine Finset.prod_congr rfl fun t _ => ?_; dsimp only [f]; rw [dif_pos t.isLt]
    have hR1 : ∏ t : Fin m₁, P (c t.val (by omega)) (c (t.val + 1) (by omega)) =
        ∏ k ∈ Finset.range m₁, f k := by
      rw [← Fin.prod_univ_eq_prod_range f m₁]
      refine Finset.prod_congr rfl fun t _ => ?_; dsimp only [f]; rw [dif_pos (by omega)]
    have hR2 : ∏ t : Fin m₂, P (c (m₁ + 1 + t.val) (by omega)) (c (m₁ + 1 + t.val + 1) (by omega)) =
        ∏ k ∈ Finset.range m₂, f (m₁ + 1 + k) := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => f (m₁ + 1 + k)) m₂]
      refine Finset.prod_congr rfl fun t _ => ?_; dsimp only [f]; rw [dif_pos (by omega)]
    rw [hL, hR1, hR2, show m₁ + m₂ + 1 = (m₁ + 1) + m₂ by omega, Finset.prod_range_add, Finset.prod_range_succ]
    simp [f, show m₁ < m₁ + m₂ + 1 by omega]
  have h1_eq : π (baseDCoord d (m₁ + 1) (finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)).1 ⟨0, Nat.succ_pos m₁⟩) =
      π (c 0 (by omega)) := by rw [hcoord1 x 0 (Nat.succ_pos m₁)]
  have h2_eq : ∏ t : Fin m₁, P (baseDCoord d (m₁ + 1) (finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)).1 ⟨t.val, by omega⟩)
      (baseDCoord d (m₁ + 1) (finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)).1 ⟨t.val + 1, by omega⟩) =
      ∏ t : Fin m₁, P (c t.val (by omega)) (c (t.val + 1) (by omega)) :=
    Finset.prod_congr rfl fun t _ => by rw [hcoord1 x t.val (by omega), hcoord1 x (t.val + 1) (by omega)]
  have h3_eq : π (baseDCoord d (m₂ + 1) (finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)).2 ⟨0, Nat.succ_pos m₂⟩) =
      π (c (m₁ + 1) (by omega)) := by rw [hcoord2 x 0 (Nat.succ_pos m₂)]
  have h4_eq : ∏ t : Fin m₂, P (baseDCoord d (m₂ + 1) (finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)).2 ⟨t.val, by omega⟩)
      (baseDCoord d (m₂ + 1) (finProdFinEquiv.symm ((finPowAddEquiv d (m₁ + 1) (m₂ + 1)).symm x)).2 ⟨t.val + 1, by omega⟩) =
      ∏ t : Fin m₂, P (c (m₁ + 1 + t.val) (by omega)) (c (m₁ + 1 + t.val + 1) (by omega)) :=
    Finset.prod_congr rfl fun t _ => by
      rw [hcoord2 x t.val (by omega), hcoord2 x (t.val + 1) (by omega)]
      simp only [c, add_assoc]
  rw [h1_eq, h2_eq, h3_eq, h4_eq]
  change 0 ≤ κ⁻¹ * (π (c 0 (by omega)) * ∏ t : Fin (m₁ + m₂ + 1), P (c t.val (by omega)) (c (t.val + 1) (by omega))) - _
  rw [hprod_split]
  set A_val := π (c 0 (by omega)) * (∏ t : Fin m₁, P (c t.val (by omega)) (c (t.val + 1) (by omega))) *
      (∏ t : Fin m₂, P (c (m₁ + 1 + t.val) (by omega)) (c (m₁ + 1 + t.val + 1) (by omega)))
  have hA_nn : 0 ≤ A_val := mul_nonneg (mul_nonneg (hπ_nn _) (Finset.prod_nonneg fun _ _ => hP_nn _ _))
    (Finset.prod_nonneg fun _ _ => hP_nn _ _)
  have hcut : π (c (m₁ + 1) (by omega)) ≤ κ⁻¹ * P (c m₁ (by omega)) (c (m₁ + 1) (by omega)) := by
    calc π (c (m₁ + 1) (by omega)) ≤ 1 := hπ_le1 _
      _ = κ⁻¹ * κ := (inv_mul_cancel₀ hκ.ne').symm
      _ ≤ κ⁻¹ * P (c m₁ (by omega)) (c (m₁ + 1) (by omega)) :=
          mul_le_mul_of_nonneg_left (hP_lb _ _) (inv_nonneg.mpr hκ.le)
  have hfactor : κ⁻¹ * (π (c 0 (by omega)) * ((∏ t : Fin m₁, P (c t.val (by omega)) (c (t.val + 1) (by omega))) *
      P (c m₁ (by omega)) (c (m₁ + 1) (by omega)) *
      (∏ t : Fin m₂, P (c (m₁ + 1 + t.val) (by omega)) (c (m₁ + 1 + t.val + 1) (by omega))))) -
      (π (c 0 (by omega)) * ∏ t : Fin m₁, P (c t.val (by omega)) (c (t.val + 1) (by omega))) *
      (π (c (m₁ + 1) (by omega)) * ∏ t : Fin m₂, P (c (m₁ + 1 + t.val) (by omega)) (c (m₁ + 1 + t.val + 1) (by omega))) =
      A_val * (κ⁻¹ * P (c m₁ (by omega)) (c (m₁ + 1) (by omega)) - π (c (m₁ + 1) (by omega))) := by
    simp only [A_val]; ring
  rw [hfactor]
  exact mul_nonneg hA_nn (sub_nonneg.mpr hcut)

/-- **Helper (uniform per-cut `D_max` bound ⇒ `Δ_sep(A) ≤ 0` and all-rate equality):**
Any tensor-stable family `A_n` such that for all `n₀ ≥ R₀` and all `N`, every `ρ ∈ A N` admits
`τ ∈ conv(A_{n₀}^{⊗ m} ⊗ A_{r₀})` with `dMax τ ρ ≤ m * C_cut` has `Δ_sep(A) ≤ 0`, and hence
`lowerExp s r = upperExp s r = H(r)` for every `r ∈ ℝ` against every primal- and polar-tensor-stable `B_n`! -/
theorem deltaSep_zero_of_per_cut_bound {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hA_ts : ∀ m n : ℕ, ∀ ρ₁ ∈ (H m).A, ∀ ρ₂ ∈ (H n).A,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ρ₁ ρ₂) ∈ (H (m + n + 1)).A)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (R₀ : ℕ) (C_cut : ℝ) (hC_cut : 0 ≤ C_cut)
    (hcut : ∀ n₀ ≥ R₀, ∀ N : ℕ, ∀ ρ ∈ (H N).A,
      ∃ τ ∈ convexHull ℝ (⋃ j : Fin 1,
        blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1)) (div_mul_add_mod_eq (N + 1) (n₀ + 1))
          ((selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
            (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N).K_blk j)
          ((selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
            (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N).K_rem j)),
        dMax τ ρ ≤ (((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * C_cut : ℝ) : EReal)) :
    deltaSep (fun N => (H N).A) (fun N => (H N).hA_ne) (fun N => (H N).hA_sub)
      (fun N => (H N).hA_conv) (fun N => (H N).hA_comp) ≤ 0 ∧
    ∀ r : ℝ,
      lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
      upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r := by
  have hsep0 : deltaSep (fun N => (H N).A) (fun N => (H N).hA_ne) (fun N => (H N).hA_sub)
      (fun N => (H N).hA_conv) (fun N => (H N).hA_comp) ≤ 0 := by
    have hbound_n0 : ∀ᶠ n₀ in Filter.atTop,
        Filter.limsup (fun N => lFwd (H N).A (selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne)
          (fun k => (H k).hA_sub) (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N) / ((N + 1 : ℕ) : EReal))
          Filter.atTop ≤ ((C_cut / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
      refine Filter.eventually_atTop.mpr ⟨R₀, fun n₀ hn₀ => ?_⟩
      have hpt : ∀ N : ℕ, lFwd (H N).A (selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne)
          (fun k => (H k).hA_sub) (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N) / ((N + 1 : ℕ) : EReal) ≤
          ((C_cut / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal) := fun N => by
        have hfwd : lFwd (H N).A (selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne)
            (fun k => (H k).hA_sub) (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N) ≤
            (((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * C_cut : ℝ) : EReal) := by
          refine iSup₂_le fun ρ hρ => ?_
          obtain ⟨τ, hτ, hle⟩ := hcut n₀ hn₀ N ρ hρ
          exact le_trans (iInf₂_le τ hτ) hle
        refine le_trans (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (N + 1))) hfwd) ?_
        rw [← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff]
        have hm_le : (((N + 1) / (n₀ + 1) : ℕ) : ℝ) * ((n₀ + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (N + 1) (n₀ + 1)
        have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
        have hn_pos : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n₀)
        rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith
      exact le_trans (Filter.limsup_le_limsup (Eventually.of_forall hpt))
        (le_of_eq (tendsto_const_nhds (x := ((C_cut / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal)) (f := (Filter.atTop : Filter ℕ))).limsup_eq)
    have htend0 : Filter.Tendsto (fun n₀ : ℕ => ((C_cut / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop (nhds (0 : EReal)) := by
      have h1 : Filter.Tendsto (fun n₀ : ℕ => C_cut / ((n₀ + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C_cut)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp h1
    exact le_trans (Filter.liminf_le_liminf hbound_n0) (le_of_eq htend0.liminf_eq)
  exact ⟨hsep0, fun r => theorem4_part2_i_deltaSep_zero H hA_ts hB_primal hB_polar d_fn hd hsep0 r⟩

/-! ### 2. Theorem 5, Part 2: Commuting 1D Finite-Range Gibbs Hulls -/

/-- **Theorem 5, Part 2 (commuting Gibbs cut bound):**
If `H₀, V` are Hermitian and commute (`Commute H₀ V`) with `opNormLe V v`, then for any `β ≥ 0`
and `0 < D`:
`dMax (gibbsState β H₀) (gibbsState β (H₀ + V)) ≤ 2 * β * v`! -/
theorem theorem5_part2_commuting_gibbs_cut {D : ℕ} (hD : 0 < D) {β v : ℝ} (hβ : 0 ≤ β)
    {H₀ V : Matrix (Fin D) (Fin D) ℂ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (hcomm : Commute H₀ V) (hv : opNormLe V v) :
    dMax (gibbsState β H₀) (gibbsState β (H₀ + V)) ≤ ((2 * β * v : ℝ) : EReal) := by
  have hv_nn : 0 ≤ v := hv.1
  obtain ⟨_, hV_lo, hV_hi⟩ := (opNormLe_hermitian_iff hV).mp hv
  have hβH₀ : (-((β : ℝ) : ℂ) • H₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH₀.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
  have hβV : (-((β : ℝ) : ℂ) • V).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hV.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
  have hcomm_β : Commute (-((β : ℝ) : ℂ) • H₀) (-((β : ℝ) : ℂ) • V) := by
    simp [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, hcomm.eq]
  have hexp_split : matExp (-((β : ℝ) : ℂ) • (H₀ + V)) =
      matExp (-((β : ℝ) : ℂ) • H₀) * matExp (-((β : ℝ) : ℂ) • V) := by
    rw [smul_add, matExp_add_of_commute hβH₀ hβV hcomm_β]
  -- Bound `exp(-β v) • 1 ≤ matExp (-β • V) ≤ exp(β v) • 1`!
  have hV_exp_bounds : ((Real.exp (-(β * v)) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≤ matExp (-((β : ℝ) : ℂ) • V) ∧
      matExp (-((β : ℝ) : ℂ) • V) ≤ ((Real.exp (β * v) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    set U : Matrix (Fin D) (Fin D) ℂ := ↑hV.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
    have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hsp : V = U * Matrix.diagonal (fun i => ((hV.eigenvalues i : ℝ) : ℂ)) * star U := by
      simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using hV.spectral_theorem
    have hβV_eq : -((β : ℝ) : ℂ) • V = U * Matrix.diagonal (fun i => ((-β * hV.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hsp]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases h : i = j <;> simp [h]
    rw [matExp_eq_of_unitary_diag hUU hUstarU _ hβV_eq]
    have heig_bd : ∀ i, -v ≤ hV.eigenvalues i ∧ hV.eigenvalues i ≤ v := by
      intro i
      have h1 := (Matrix.le_iff.mp hV_hi).conjTranspose_mul_mul_same U
      have h2 := (Matrix.le_iff.mp hV_lo).conjTranspose_mul_mul_same U
      have hU1 : Uᴴ * (((v : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - V) * U =
          Matrix.diagonal (fun k => ((v - hV.eigenvalues k : ℝ) : ℂ)) := by
        conv_lhs => rw [hsp]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          ← Matrix.star_eq_conjTranspose, hUstarU]
        have h3 : star U * (U * Matrix.diagonal (fun k => ((hV.eigenvalues k : ℝ) : ℂ)) * star U) * U =
            Matrix.diagonal (fun k => ((hV.eigenvalues k : ℝ) : ℂ)) := by
          simp only [Matrix.mul_assoc]; rw [hUstarU, Matrix.mul_one, ← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul]
        rw [h3]; ext a b; by_cases h : a = b <;> simp [h]
      have hU2 : Uᴴ * (V - -((v : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) * U =
          Matrix.diagonal (fun k => ((hV.eigenvalues k + v : ℝ) : ℂ)) := by
        conv_lhs => rw [hsp]
        rw [neg_smul, sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hUstarU]
        have h3 : star U * (U * Matrix.diagonal (fun k => ((hV.eigenvalues k : ℝ) : ℂ)) * star U) * U =
            Matrix.diagonal (fun k => ((hV.eigenvalues k : ℝ) : ℂ)) := by
          simp only [Matrix.mul_assoc]; rw [hUstarU, Matrix.mul_one, ← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul]
        rw [h3]; ext a b; by_cases h : a = b <;> simp [h]
      rw [hU1, Matrix.posSemidef_diagonal_iff] at h1
      rw [hU2, Matrix.posSemidef_diagonal_iff] at h2
      have h1i := (Complex.nonneg_iff.mp (h1 i)).1
      have h2i := (Complex.nonneg_iff.mp (h2 i)).1
      rw [Complex.ofReal_re] at h1i h2i
      exact ⟨by linarith, by linarith⟩
    have hone_d : ∀ c : ℝ, ((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
        U * Matrix.diagonal (fun _ : Fin D => ((c : ℝ) : ℂ)) * star U := fun c => by
      rw [show Matrix.diagonal (fun _ : Fin D => ((c : ℝ) : ℂ)) = ((c : ℝ) : ℂ) • 1 by ext a b; by_cases h : a = b <;> simp [h],
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    constructor
    · simp only [Matrix.le_iff, hone_d, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hd : (Matrix.diagonal (fun i : Fin D => ((Real.exp (-β * hV.eigenvalues i) - Real.exp (-(β * v)) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; rw [Complex.nonneg_iff]
        refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [(heig_bd i).2])), rfl⟩
      have hsub : Matrix.diagonal (fun i : Fin D => ((Real.exp (-β * hV.eigenvalues i) : ℝ) : ℂ)) -
          Matrix.diagonal (fun _ : Fin D => ((Real.exp (-(β * v)) : ℝ) : ℂ)) =
          Matrix.diagonal (fun i : Fin D => ((Real.exp (-β * hV.eigenvalues i) - Real.exp (-(β * v)) : ℝ) : ℂ)) := by
        ext a b; by_cases h : a = b <;> simp [h]
      rw [hsub, Matrix.star_eq_conjTranspose]; exact hd.mul_mul_conjTranspose_same U
    · simp only [Matrix.le_iff, hone_d, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hd : (Matrix.diagonal (fun i : Fin D => ((Real.exp (β * v) - Real.exp (-β * hV.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; rw [Complex.nonneg_iff]
        refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [(heig_bd i).1])), rfl⟩
      have hsub : Matrix.diagonal (fun _ : Fin D => ((Real.exp (β * v) : ℝ) : ℂ)) -
          Matrix.diagonal (fun i : Fin D => ((Real.exp (-β * hV.eigenvalues i) : ℝ) : ℂ)) =
          Matrix.diagonal (fun i : Fin D => ((Real.exp (β * v) - Real.exp (-β * hV.eigenvalues i) : ℝ) : ℂ)) := by
        ext a b; by_cases h : a = b <;> simp [h]
      rw [hsub, Matrix.star_eq_conjTranspose]; exact hd.mul_mul_conjTranspose_same U
  -- Since `matExp (-β H₀)` commutes with `matExp (-β V)`, conjugate by `matExp (-β/2 H₀)`!
  have hcomm_half : Commute (matExp (-((β / 2 : ℝ) : ℂ) • H₀)) (matExp (-((β : ℝ) : ℂ) • V)) := by
    have h1 : Commute (-((β / 2 : ℝ) : ℂ) • H₀) (-((β : ℝ) : ℂ) • V) := by
      rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        hcomm.eq, smul_comm]
    have hβ2H₀ : (-((β / 2 : ℝ) : ℂ) • H₀).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH₀.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
    rw [matExp_eq_normedSpace_exp hβ2H₀, matExp_eq_normedSpace_exp hβV]
    exact h1.exp_right.exp_left
  have hhalf_sq : matExp (-((β / 2 : ℝ) : ℂ) • H₀) * matExp (-((β / 2 : ℝ) : ℂ) • H₀) = matExp (-((β : ℝ) : ℂ) • H₀) := by
    have h := matExp_smul_mul hH₀ (-(β / 2)) (-(β / 2))
    have heq1 : (((-(β / 2) : ℝ) : ℂ) • H₀) = -((β / 2 : ℝ) : ℂ) • H₀ := by
      rw [Complex.ofReal_neg, neg_smul]
    have heq2 : (((-(β / 2) + -(β / 2) : ℝ) : ℂ) • H₀) = -((β : ℝ) : ℂ) • H₀ := by
      rw [show -(β / 2) + -(β / 2) = -β by ring, Complex.ofReal_neg, neg_smul]
    rw [heq1, heq2] at h; exact h
  have hhalf_H : (matExp (-((β / 2 : ℝ) : ℂ) • H₀)).IsHermitian := by
    have hβ2H₀ : (-((β / 2 : ℝ) : ℂ) • H₀).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH₀.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
    exact (matExp_posDef hβ2H₀).isHermitian
  have hprod_eq : matExp (-((β : ℝ) : ℂ) • (H₀ + V)) =
      matExp (-((β / 2 : ℝ) : ℂ) • H₀) * matExp (-((β : ℝ) : ℂ) • V) * matExp (-((β / 2 : ℝ) : ℂ) • H₀) := by
    calc matExp (-((β : ℝ) : ℂ) • (H₀ + V))
        = (matExp (-((β / 2 : ℝ) : ℂ) • H₀) * matExp (-((β / 2 : ℝ) : ℂ) • H₀)) * matExp (-((β : ℝ) : ℂ) • V) := by
            rw [hexp_split, hhalf_sq]
      _ = matExp (-((β / 2 : ℝ) : ℂ) • H₀) * (matExp (-((β / 2 : ℝ) : ℂ) • H₀) * matExp (-((β : ℝ) : ℂ) • V)) :=
            Matrix.mul_assoc _ _ _
      _ = matExp (-((β / 2 : ℝ) : ℂ) • H₀) * (matExp (-((β : ℝ) : ℂ) • V) * matExp (-((β / 2 : ℝ) : ℂ) • H₀)) := by
            rw [hcomm_half.eq]
      _ = matExp (-((β / 2 : ℝ) : ℂ) • H₀) * matExp (-((β : ℝ) : ℂ) • V) * matExp (-((β / 2 : ℝ) : ℂ) • H₀) :=
            (Matrix.mul_assoc _ _ _).symm
  have hlo_exp : ((Real.exp (-(β * v)) : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H₀) ≤ matExp (-((β : ℝ) : ℂ) • (H₀ + V)) := by
    rw [hprod_eq, Matrix.le_iff]
    have h1 := (Matrix.le_iff.mp hV_exp_bounds.1).conjTranspose_mul_mul_same (matExp (-((β / 2 : ℝ) : ℂ) • H₀))
    rw [hhalf_H.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hhalf_sq] at h1
    exact h1
  have hhi_exp : matExp (-((β : ℝ) : ℂ) • (H₀ + V)) ≤ ((Real.exp (β * v) : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H₀) := by
    rw [hprod_eq, Matrix.le_iff]
    have h1 := (Matrix.le_iff.mp hV_exp_bounds.2).conjTranspose_mul_mul_same (matExp (-((β / 2 : ℝ) : ℂ) • H₀))
    rw [hhalf_H.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hhalf_sq] at h1
    exact h1
  have hZ_hi : partitionFunc β (H₀ + V) ≤ Real.exp (β * v) * partitionFunc β H₀ := by
    have htr := trReal_mono_right Matrix.PosSemidef.one hhi_exp
    rwa [trReal_one_left, trReal_smul_right, trReal_one_left] at htr
  have hZ0_pos := partitionFunc_pos hD β hH₀
  have hZ1_pos := partitionFunc_pos hD β (hH₀.add hV)
  -- Combine `hlo_exp` and `hZ_hi`: `gibbsState β H₀ ≤ exp(2 β v) • gibbsState β (H₀ + V)`!
  refine dMax_le_of_le ?_
  unfold gibbsState
  rw [smul_smul, ← Complex.ofReal_mul]
  have hsc_le : (partitionFunc β H₀)⁻¹ ≤ Real.exp (2 * β * v) * (partitionFunc β (H₀ + V))⁻¹ * Real.exp (-(β * v)) := by
    have h1 : Real.exp (2 * β * v) * Real.exp (-(β * v)) = Real.exp (β * v) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * β * v) * (partitionFunc β (H₀ + V))⁻¹ * Real.exp (-(β * v)) =
        Real.exp (β * v) / partitionFunc β (H₀ + V) := by
      rw [mul_right_comm, h1, div_eq_mul_inv]
    rw [h2, le_div_iff₀ hZ1_pos, inv_mul_eq_div, div_le_iff₀ hZ0_pos]
    linarith
  calc (((partitionFunc β H₀)⁻¹ : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H₀)
      ≤ (((Real.exp (2 * β * v) * (partitionFunc β (H₀ + V))⁻¹ * Real.exp (-(β * v)) : ℝ) : ℂ)) •
          matExp (-((β : ℝ) : ℂ) • H₀) := by
            rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
            exact posSemidef_smul_real (matExp_posDef hβH₀).posSemidef (sub_nonneg.mpr hsc_le)
    _ = (((Real.exp (2 * β * v) * (partitionFunc β (H₀ + V))⁻¹ : ℝ) : ℂ)) •
          (((Real.exp (-(β * v)) : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H₀)) := by
            rw [smul_smul, ← Complex.ofReal_mul]
    _ ≤ (((Real.exp (2 * β * v) * (partitionFunc β (H₀ + V))⁻¹ : ℝ) : ℂ)) •
          matExp (-((β : ℝ) : ℂ) • (H₀ + V)) := by
            rw [Matrix.le_iff, ← smul_sub]
            exact posSemidef_smul_real (Matrix.le_iff.mp hlo_exp) (by positivity)

/-! ### 3. Theorem 5, Part 3(i): Exact Löwner–Expansional Equivalence, Weyl `Z`-Bound, and Multi-Cut Chaining -/

/-- **Theorem 5, Part 3(i), Eq. (`eq:loewner-exp`):**
Exact Löwner–expansional equivalence: for any Hermitian `H₀, H_tot` and `β : ℝ`, `K > 0`:
`K^{-2} • e^{-β H₀} ≤ e^{-β H_tot} ↔ ‖e^{-β H₀/2} e^{β H_tot/2}‖_∞ ≤ K`. -/
theorem theorem5_part3_i_loewner_expansional_equiv {D : ℕ} {β K : ℝ} (hK : 0 < K)
    {H₀ H_tot : Matrix (Fin D) (Fin D) ℂ} (hH₀ : H₀.IsHermitian) (hHtot : H_tot.IsHermitian) :
    ((K ^ (-2 : ℤ) : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H₀) ≤ matExp (-((β : ℝ) : ℂ) • H_tot) ↔
      opNormLe (matExp (-((β / 2 : ℝ) : ℂ) • H₀) * matExp (((β / 2 : ℝ) : ℂ) • H_tot)) K := by
  set B_half := matExp (-((β / 2 : ℝ) : ℂ) • H₀)
  set B_neg_half := matExp (((β / 2 : ℝ) : ℂ) • H₀)
  set A_half := matExp (-((β / 2 : ℝ) : ℂ) • H_tot)
  set A_neg_half := matExp (((β / 2 : ℝ) : ℂ) • H_tot)
  have hB_half_H : B_half.IsHermitian := by
    have h : (-((β / 2 : ℝ) : ℂ) • H₀).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH₀.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
    exact (matExp_posDef h).isHermitian
  have hB_nhalf_H : B_neg_half.IsHermitian := by
    have h : (((β / 2 : ℝ) : ℂ) • H₀).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH₀.eq, Complex.star_def, Complex.conj_ofReal]
    exact (matExp_posDef h).isHermitian
  have hA_half_H : A_half.IsHermitian := by
    have h : (-((β / 2 : ℝ) : ℂ) • H_tot).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hHtot.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
    exact (matExp_posDef h).isHermitian
  have hA_nhalf_H : A_neg_half.IsHermitian := by
    have h : (((β / 2 : ℝ) : ℂ) • H_tot).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hHtot.eq, Complex.star_def, Complex.conj_ofReal]
    exact (matExp_posDef h).isHermitian
  have hB_sq : B_half * B_half = matExp (-((β : ℝ) : ℂ) • H₀) := by
    have h := matExp_smul_mul hH₀ (-(β / 2)) (-(β / 2)); have : -(β / 2) + -(β / 2) = -β := by ring
    simpa [B_half, this] using h
  have hA_sq : A_half * A_half = matExp (-((β : ℝ) : ℂ) • H_tot) := by
    have h := matExp_smul_mul hHtot (-(β / 2)) (-(β / 2)); have : -(β / 2) + -(β / 2) = -β := by ring
    simpa [A_half, this] using h
  have hB_inv1 : B_half * B_neg_half = 1 := by
    have h := matExp_smul_mul hH₀ (-(β / 2)) (β / 2)
    rw [neg_add_cancel, Complex.ofReal_zero, zero_smul, matExp_zero] at h; exact h
  have hB_inv2 : B_neg_half * B_half = 1 := by
    have h := matExp_smul_mul hH₀ (β / 2) (-(β / 2))
    rw [add_neg_cancel, Complex.ofReal_zero, zero_smul, matExp_zero] at h; exact h
  have hA_inv1 : A_half * A_neg_half = 1 := by
    have h := matExp_smul_mul hHtot (-(β / 2)) (β / 2)
    rw [neg_add_cancel, Complex.ofReal_zero, zero_smul, matExp_zero] at h; exact h
  have hA_inv2 : A_neg_half * A_half = 1 := by
    have h := matExp_smul_mul hHtot (β / 2) (-(β / 2))
    rw [add_neg_cancel, Complex.ofReal_zero, zero_smul, matExp_zero] at h; exact h
  -- Rewrite `opNormLe (B_half * A_neg_half) K` via `opNormLe_conjTranspose_iff`:
  -- `opNormLe (B_half * A_neg_half) K ↔ opNormLe (A_neg_half * B_half) K`
  -- `↔ (B_half * A_neg_half) * (A_neg_half * B_half) ≤ K^2 • 1`!
  -- Actually even simpler: directly check `opNormLe (A_neg_half * B_half) K ↔ K^{-2} • B_half * B_half ≤ A_half * A_half`!
  -- Wait: `(A_neg_half * B_half)ᴴ * (A_neg_half * B_half) = B_half * A_neg_half * A_neg_half * B_half`.
  -- Better: `K^{-2} • (B_half * B_half) ≤ A_half * A_half`
  --   `↔ (A_neg_half * B_half) * (A_neg_half * B_half)ᴴ ≤ K^2 • 1` (by conjugating with `A_neg_half` and multiplying by `K^2`)!
  have hK2_pos : 0 < K ^ 2 := sq_pos_of_pos hK
  have hK_inv : K ^ (-2 : ℤ) = (K ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [← opNormLe_conjTranspose_iff]
  have hct : (B_half * A_neg_half)ᴴ = A_neg_half * B_half := by
    rw [Matrix.conjTranspose_mul, hA_nhalf_H.eq, hB_half_H.eq]
  -- Wait: `(B_half * A_neg_half)ᴴ` has `opNormLe _ K ↔ (B_half * A_neg_half) * (B_half * A_neg_half)ᴴ ≤ K^2 • 1`,
  -- which is `B_half * (A_neg_half * A_neg_half) * B_half ≤ K^2 • 1`.
  -- Even simpler: conjugate `K^{-2} • B_half^2 ≤ A_half^2` by `A_neg_half`!
  -- `K^{-2} • (A_neg_half * B_half * B_half * A_neg_half) ≤ 1`
  -- `↔ (A_neg_half * B_half) * (A_neg_half * B_half)ᴴ ≤ K^2 • 1`
  -- `↔ opNormLe ((A_neg_half * B_half)ᴴ) K = opNormLe (B_half * A_neg_half) K`!
  rw [opNormLe_conjTranspose_iff]
  -- Now prove `K^{-2} • (B_half * B_half) ≤ A_half * A_half ↔ opNormLe (B_half * A_neg_half) K`!
  -- Wait: `(B_half * A_neg_half)ᴴ * (B_half * A_neg_half) = A_neg_half * B_half * B_half * A_neg_half`!!
  have hprod_ct : (B_half * A_neg_half)ᴴ * (B_half * A_neg_half) =
      A_neg_half * (B_half * B_half) * A_neg_half := by
    rw [hct]; simp [Matrix.mul_assoc]
  constructor
  · intro hle
    refine ⟨hK.le, ?_⟩
    rw [hprod_ct, hB_sq, Matrix.le_iff]
    have hconj := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same A_neg_half
    rw [hA_nhalf_H.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← hA_sq, show A_neg_half * (A_half * A_half) * A_neg_half = 1 by
        calc A_neg_half * (A_half * A_half) * A_neg_half
            = (A_neg_half * A_half) * (A_half * A_neg_half) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hA_inv2, hA_inv1, Matrix.one_mul]] at hconj
    have hsc := posSemidef_smul_real hconj hK2_pos.le
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, hK_inv, mul_inv_cancel₀ hK2_pos.ne',
      Complex.ofReal_one, one_smul] at hsc
    exact hsc
  · rintro ⟨_, hle⟩
    rw [hprod_ct, hB_sq, Matrix.le_iff] at hle
    rw [Matrix.le_iff]
    have hconj := hle.conjTranspose_mul_mul_same A_half
    rw [hA_half_H.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hA_sq,
      show A_half * (A_neg_half * matExp (-((β : ℝ) : ℂ) • H₀) * A_neg_half) * A_half =
          matExp (-((β : ℝ) : ℂ) • H₀) by
        calc A_half * (A_neg_half * matExp (-((β : ℝ) : ℂ) • H₀) * A_neg_half) * A_half
            = (A_half * A_neg_half) * matExp (-((β : ℝ) : ℂ) • H₀) * (A_neg_half * A_half) := by simp [Matrix.mul_assoc]
          _ = matExp (-((β : ℝ) : ℂ) • H₀) := by rw [hA_inv1, hA_inv2, Matrix.one_mul, Matrix.mul_one]] at hconj
    have hsc := posSemidef_smul_real hconj (inv_nonneg.mpr hK2_pos.le)
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hK2_pos.ne',
      Complex.ofReal_one, one_smul, ← hK_inv] at hsc
    exact hsc

/-- **Theorem 5, Part 3(i), Eq. (`eq:weyl-Z`):**
Weyl partition-function bound: for Hermitian `H₀, V` with `opNormLe V v` and `β ≥ 0`:
`e^{-β v} Z_{H₀} ≤ Z_{H₀ + V} ≤ e^{β v} Z_{H₀}`. -/
theorem theorem5_part3_i_weyl_Z_bound {D : ℕ} {β v : ℝ} (hβ : 0 ≤ β)
    {H₀ V : Matrix (Fin D) (Fin D) ℂ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) (hv : opNormLe V v) :
    Real.exp (-(β * v)) * partitionFunc β H₀ ≤ partitionFunc β (H₀ + V) ∧
    partitionFunc β (H₀ + V) ≤ Real.exp (β * v) * partitionFunc β H₀ := by
  obtain ⟨_, hV_lo, hV_hi⟩ := (opNormLe_hermitian_iff hV).mp hv
  -- `-β(H₀ + V) ≤ -β H₀ + β v • 1` and `-β H₀ - β v • 1 ≤ -β(H₀ + V)`!
  have hβH₀ : (-((β : ℝ) : ℂ) • H₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH₀.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
  have hβH1 : (-((β : ℝ) : ℂ) • (H₀ + V)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hH₀.add hV).eq, star_neg, Complex.star_def, Complex.conj_ofReal]
  have hlo : -((β : ℝ) : ℂ) • H₀ - ((β * v : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≤ -((β : ℝ) : ℂ) • (H₀ + V) := by
    rw [Matrix.le_iff]
    have hdiff : -((β : ℝ) : ℂ) • (H₀ + V) - (-((β : ℝ) : ℂ) • H₀ - ((β * v : ℝ) : ℂ) • 1) =
        ((β : ℝ) : ℂ) • (((v : ℝ) : ℂ) • 1 - V) := by
      ext i j; simp [Complex.ofReal_mul]; ring
    rw [hdiff]; exact posSemidef_smul_real (Matrix.le_iff.mp hV_hi) hβ
  have hhi : -((β : ℝ) : ℂ) • (H₀ + V) ≤ -((β : ℝ) : ℂ) • H₀ + ((β * v : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [Matrix.le_iff]
    have hdiff : (-((β : ℝ) : ℂ) • H₀ + ((β * v : ℝ) : ℂ) • 1) - (-((β : ℝ) : ℂ) • (H₀ + V)) =
        ((β : ℝ) : ℂ) • (V - -((v : ℝ) : ℂ) • 1) := by
      ext i j; simp [Complex.ofReal_mul]; ring
    rw [hdiff]; exact posSemidef_smul_real (Matrix.le_iff.mp hV_lo) hβ
  -- Shift of eigenvalues by `± β v`: `eigenvalues (A + c • 1) = eigenvalues A + c`!
  -- Actually even simpler: use `weyl_eigenvalues_mono` directly on `A = -β H₀ - β v • 1` vs `B = -β(H₀ + V)`!
  -- Wait: `tr(e^A) = ∑ exp(λ_i(A))`, and `A ≤ B ⇒ λ_i(A) ≤ λ_i(B)` by `weyl_eigenvalues_mono`!
  have htr_exp : ∀ (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.IsHermitian),
      (matExp M).trace.re = ∑ i : Fin D, Real.exp (hM.eigenvalues i) := fun M hM => by
    simp only [matExp, hM, ↓reduceDIte, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  have htr_mono : ∀ (M₁ M₂ : Matrix (Fin D) (Fin D) ℂ) (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian),
      M₁ ≤ M₂ → (matExp M₁).trace.re ≤ (matExp M₂).trace.re := fun M₁ M₂ hM₁ hM₂ hle => by
    rw [htr_exp M₁ hM₁, htr_exp M₂ hM₂]
    let e₁ : Fin D ≃ Fin D := (Tuple.sort (fun i => -hM₁.eigenvalues i))
    let e₂ : Fin D ≃ Fin D := (Tuple.sort (fun i => -hM₂.eigenvalues i))
    have he₁ : Antitone (hM₁.eigenvalues ∘ e₁) := fun a b hab => by
      have h := Tuple.monotone_sort (fun i => -hM₁.eigenvalues i) hab
      dsimp only [Function.comp_apply, e₁] at h ⊢; linarith
    have he₂ : Antitone (hM₂.eigenvalues ∘ e₂) := fun a b hab => by
      have h := Tuple.monotone_sort (fun i => -hM₂.eigenvalues i) hab
      dsimp only [Function.comp_apply, e₂] at h ⊢; linarith
    rw [← Equiv.sum_comp e₁ (fun i => Real.exp (hM₁.eigenvalues i)),
        ← Equiv.sum_comp e₂ (fun i => Real.exp (hM₂.eigenvalues i))]
    exact Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (weyl_eigenvalues_mono hM₁ hM₂ hle he₁ he₂ i)
  have htr_shift : ∀ (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.IsHermitian) (c : ℝ),
      (matExp (M + ((c : ℝ) : ℂ) • 1)).trace.re = Real.exp c * (matExp M).trace.re := fun M hM c => by
    have hc1 : (((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    have hcomm : Commute M (((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
      simp [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul]
    rw [matExp_add_of_commute hM hc1 hcomm]
    have hexp_c : matExp (((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) = ((Real.exp c : ℝ) : ℂ) • 1 := by
      have h := matExp_eq_of_unitary_diag (H := ((c : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))
        (U := (1 : Matrix (Fin D) (Fin D) ℂ)) (by simp) (by simp)
        (fun _ => c) (by ext i j; by_cases h : i = j <;> simp [h])
      rw [h]; ext i j; by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    rw [hexp_c, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold partitionFunc
  constructor
  · have h1 := htr_mono (-((β : ℝ) : ℂ) • H₀ + ((-(β * v) : ℝ) : ℂ) • 1) (-((β : ℝ) : ℂ) • (H₀ + V))
      (hβH₀.add (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]))
      hβH1 (by
        have heq : -((β : ℝ) : ℂ) • H₀ + ((-(β * v) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
            -((β : ℝ) : ℂ) • H₀ - ((β * v : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          ext i j; simp [sub_eq_add_neg]
        rw [heq]; exact hlo)
    rwa [htr_shift (-((β : ℝ) : ℂ) • H₀) hβH₀ (-(β * v))] at h1
  · have h1 := htr_mono (-((β : ℝ) : ℂ) • (H₀ + V)) (-((β : ℝ) : ℂ) • H₀ + ((β * v : ℝ) : ℂ) • 1)
      hβH1 (hβH₀.add (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]))
      hhi
    rwa [htr_shift (-((β : ℝ) : ℂ) • H₀) hβH₀ (β * v)] at h1

/-- **Theorem 5, Part 3(i), Eq. (`eq:multicut-dmax`):**
Sequential multi-cut Löwner chaining: given a chain of `m' ≤ m` cuts `H_step 0 = H_N, ..., H_step m' = H_0`,
where each cut `V_j = H_step j - H_step (j + 1)` obeys `opNormLe V_j v_cut` and single-cut expansional
bound `opNormLe (e^{-β H_step(j+1)/2} e^{β H_step(j)/2}) K` (`K > 0`), we have
`2 log K + β v_cut ≥ 0` and `dMax (gibbsState β H_0) (gibbsState β H_N) ≤ m * (2 log K + β v_cut)`. -/
theorem theorem5_part3_i_multicut_chaining {D m m' : ℕ} (hD : 0 < D) (hm' : m' ≤ m)
    {β K v_cut : ℝ} (hβ : 0 ≤ β) (hK1 : 1 ≤ K) (hv_cut : 0 ≤ v_cut)
    (H_step : Fin (m' + 1) → Matrix (Fin D) (Fin D) ℂ)
    (hH_herm : ∀ j, (H_step j).IsHermitian)
    (hV_bd : ∀ j : Fin m', opNormLe (H_step ⟨j.val, by omega⟩ - H_step ⟨j.val + 1, by omega⟩) v_cut)
    (hexp_bd : ∀ j : Fin m',
      opNormLe (matExp (-((β / 2 : ℝ) : ℂ) • H_step ⟨j.val + 1, by omega⟩) *
        matExp (((β / 2 : ℝ) : ℂ) • H_step ⟨j.val, by omega⟩)) K) :
    dMax (gibbsState β (H_step ⟨m', Nat.lt_succ_self m'⟩)) (gibbsState β (H_step ⟨0, Nat.succ_pos m'⟩)) ≤
      (((m : ℝ) * (2 * Real.log K + β * v_cut) : ℝ) : EReal) := by
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  -- First chain the `m'` Löwner inequalities and Weyl `Z`-bounds by induction on `k ≤ m'`!
  have hchain : ∀ (k : ℕ) (hk : k ≤ m'),
      (((K ^ (-2 : ℤ)) ^ k : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H_step ⟨k, by omega⟩) ≤
        matExp (-((β : ℝ) : ℂ) • H_step ⟨0, Nat.succ_pos m'⟩) ∧
      partitionFunc β (H_step ⟨0, Nat.succ_pos m'⟩) ≤
        Real.exp ((k : ℝ) * (β * v_cut)) * partitionFunc β (H_step ⟨k, by omega⟩) := by
    intro k hk; induction k with
    | zero =>
        simp only [pow_zero, Complex.ofReal_one, one_smul, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
        exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
        obtain ⟨hlo_prev, hZ_prev⟩ := ih (by omega)
        let j : Fin m' := ⟨k, by omega⟩
        have hstep_lo : ((K ^ (-2 : ℤ) : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H_step ⟨k + 1, by omega⟩) ≤
            matExp (-((β : ℝ) : ℂ) • H_step ⟨k, by omega⟩) :=
          (theorem5_part3_i_loewner_expansional_equiv hK (hH_herm _) (hH_herm _)).mpr (hexp_bd j)
        have hstep_Z : partitionFunc β (H_step ⟨k, by omega⟩) ≤
            Real.exp (β * v_cut) * partitionFunc β (H_step ⟨k + 1, by omega⟩) := by
          have heq : H_step ⟨k, by omega⟩ = H_step ⟨k + 1, by omega⟩ + (H_step ⟨k, by omega⟩ - H_step ⟨k + 1, by omega⟩) := by
            abel
          have h := (theorem5_part3_i_weyl_Z_bound hβ (hH_herm ⟨k + 1, by omega⟩)
            ((hH_herm ⟨k, by omega⟩).sub (hH_herm ⟨k + 1, by omega⟩)) (hV_bd j)).2
          rwa [← heq] at h
        constructor
        · calc (((K ^ (-2 : ℤ)) ^ (k + 1) : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H_step ⟨k + 1, by omega⟩)
              = (((K ^ (-2 : ℤ)) ^ k : ℝ) : ℂ) •
                  (((K ^ (-2 : ℤ) : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H_step ⟨k + 1, by omega⟩)) := by
                    rw [pow_succ, smul_smul, ← Complex.ofReal_mul]
            _ ≤ (((K ^ (-2 : ℤ)) ^ k : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H_step ⟨k, by omega⟩) := by
                    rw [Matrix.le_iff, ← smul_sub]
                    exact posSemidef_smul_real (Matrix.le_iff.mp hstep_lo) (pow_nonneg (zpow_nonneg hK.le _) k)
            _ ≤ matExp (-((β : ℝ) : ℂ) • H_step ⟨0, Nat.succ_pos m'⟩) := hlo_prev
        · calc partitionFunc β (H_step ⟨0, Nat.succ_pos m'⟩)
              ≤ Real.exp ((k : ℝ) * (β * v_cut)) * partitionFunc β (H_step ⟨k, by omega⟩) := hZ_prev
            _ ≤ Real.exp ((k : ℝ) * (β * v_cut)) * (Real.exp (β * v_cut) * partitionFunc β (H_step ⟨k + 1, by omega⟩)) :=
                  mul_le_mul_of_nonneg_left hstep_Z (Real.exp_pos _).le
            _ = Real.exp (((k + 1 : ℕ) : ℝ) * (β * v_cut)) * partitionFunc β (H_step ⟨k + 1, by omega⟩) := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  obtain ⟨hlo_all, hZ_all⟩ := hchain m' le_rfl
  have hnonneg : 0 ≤ 2 * Real.log K + β * v_cut :=
    add_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hK1)) (mul_nonneg hβ hv_cut)
  refine dMax_le_of_le ?_
  unfold gibbsState
  rw [smul_smul, ← Complex.ofReal_mul]
  have hZ0_pos := partitionFunc_pos hD β (hH_herm ⟨0, Nat.succ_pos m'⟩)
  have hZm_pos := partitionFunc_pos hD β (hH_herm ⟨m', Nat.lt_succ_self m'⟩)
  have hK_pow : (K ^ (-2 : ℤ)) ^ m' = Real.exp (-(m' : ℝ) * (2 * Real.log K)) := by
    rw [zpow_neg, zpow_ofNat, inv_pow, ← pow_mul, mul_comm 2 m',
      show Real.exp (-(m' : ℝ) * (2 * Real.log K)) = (Real.exp (((m' * 2 : ℕ) : ℝ) * Real.log K))⁻¹ by
        rw [← Real.exp_neg]; congr 1; push_cast; ring,
      show Real.exp (((m' * 2 : ℕ) : ℝ) * Real.log K) = K ^ (m' * 2) by
        rw [mul_comm, ← Real.rpow_def_of_pos hK, Real.rpow_natCast]]
  have hsc_le : (partitionFunc β (H_step ⟨m', Nat.lt_succ_self m'⟩))⁻¹ ≤
      Real.exp ((m : ℝ) * (2 * Real.log K + β * v_cut)) * (partitionFunc β (H_step ⟨0, Nat.succ_pos m'⟩))⁻¹ *
        (K ^ (-2 : ℤ)) ^ m' := by
    rw [hK_pow]
    have hm_ge : (m' : ℝ) * (2 * Real.log K + β * v_cut) ≤ (m : ℝ) * (2 * Real.log K + β * v_cut) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm') hnonneg
    have h1 : Real.exp ((m' : ℝ) * (β * v_cut)) ≤
        Real.exp ((m : ℝ) * (2 * Real.log K + β * v_cut)) * Real.exp (-(m' : ℝ) * (2 * Real.log K)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have h2 : Real.exp ((m : ℝ) * (2 * Real.log K + β * v_cut)) * (partitionFunc β (H_step ⟨0, Nat.succ_pos m'⟩))⁻¹ *
        Real.exp (-(m' : ℝ) * (2 * Real.log K)) =
        (Real.exp ((m : ℝ) * (2 * Real.log K + β * v_cut)) * Real.exp (-(m' : ℝ) * (2 * Real.log K))) /
          partitionFunc β (H_step ⟨0, Nat.succ_pos m'⟩) := by
      rw [mul_right_comm, div_eq_mul_inv]
    rw [h2, le_div_iff₀ hZ0_pos, inv_mul_eq_div, div_le_iff₀ hZm_pos]
    exact le_trans hZ_all (mul_le_mul_of_nonneg_right h1 hZm_pos.le)
  have hβHm : (-((β : ℝ) : ℂ) • H_step ⟨m', Nat.lt_succ_self m'⟩).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hH_herm _).eq, star_neg, Complex.star_def, Complex.conj_ofReal]
  calc (((partitionFunc β (H_step ⟨m', Nat.lt_succ_self m'⟩))⁻¹ : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H_step ⟨m', Nat.lt_succ_self m'⟩)
      ≤ (((Real.exp ((m : ℝ) * (2 * Real.log K + β * v_cut)) * (partitionFunc β (H_step ⟨0, Nat.succ_pos m'⟩))⁻¹ *
          (K ^ (-2 : ℤ)) ^ m' : ℝ) : ℂ)) • matExp (-((β : ℝ) : ℂ) • H_step ⟨m', Nat.lt_succ_self m'⟩) := by
            rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
            exact posSemidef_smul_real (matExp_posDef hβHm).posSemidef (sub_nonneg.mpr hsc_le)
    _ = (((Real.exp ((m : ℝ) * (2 * Real.log K + β * v_cut)) * (partitionFunc β (H_step ⟨0, Nat.succ_pos m'⟩))⁻¹ : ℝ) : ℂ)) •
          ((((K ^ (-2 : ℤ)) ^ m' : ℝ) : ℂ) • matExp (-((β : ℝ) : ℂ) • H_step ⟨m', Nat.lt_succ_self m'⟩)) := by
            rw [smul_smul, ← Complex.ofReal_mul]
    _ ≤ (((Real.exp ((m : ℝ) * (2 * Real.log K + β * v_cut)) * (partitionFunc β (H_step ⟨0, Nat.succ_pos m'⟩))⁻¹ : ℝ) : ℂ)) •
          matExp (-((β : ℝ) : ℂ) • H_step ⟨0, Nat.succ_pos m'⟩) := by
            rw [Matrix.le_iff, ← smul_sub]
            exact posSemidef_smul_real (Matrix.le_iff.mp hlo_all) (by positivity)

/-! ### 4. Theorem 5, Part 3(ii): Self-Contained High-Temperature BCH + Grönwall `K_BCH` Bound -/

/-- The explicit high-temperature BCH expansional constant `K_BCH(β, J̃, J, R)` (Eq. (`eq:kbch`)). -/
noncomputable def K_BCH (β J_tilde J C_R : ℝ) (R : ℕ) : ℝ :=
  Real.exp ((C_R * J) / (4 * J_tilde * ((R : ℝ) - 1)) * (1 / (1 - J_tilde * ((R : ℝ) - 1) * β) ^ 2 - 1))

/-- Iterated commutator `ad_H^k(V)`. -/
def adPow {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) : ℕ → Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ
  | 0, V => V
  | k + 1, V => H * adPow H k V - adPow H k V * H

/-- **BCH power-series identity:** `exp(-s H₀) V exp(s H₀) = ∑' k, ((-s)^k / k!) • ad_{H₀}^k(V)`.
We prove the exact Taylor/ODE formula and combine with Grönwall's inequality on `E(s) = e^{-s H₀} e^{s(H₀+V)}`! -/
lemma integral_inv_cube_eq {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (hsmall : a * (β / 2) < 1) :
    ∫ s in (0 : ℝ)..(β / 2), (1 - a * s) ^ (-3 : ℤ) =
      (1 / (2 * a)) * (1 / (1 - a * (β / 2)) ^ 2 - 1) := by
  let F : ℝ → ℝ := fun s => (1 / (2 * a)) * (1 / (1 - a * s) ^ 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (β / 2), HasDerivAt F ((1 - a * s) ^ (-3 : ℤ)) s := by
    intro s hs
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (β / 2) := by rwa [Set.uIcc_of_le (by linarith)] at hs
    have hpos : 0 < 1 - a * s := by nlinarith [hs_mem.1, hs_mem.2]
    have hlin : HasDerivAt (fun u => 1 - a * u) (-a) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul a)
      convert h1 using 1; ring
    have hsq : HasDerivAt (fun u => (1 - a * u) ^ 2) (2 * (1 - a * s) ^ (2 - 1) * (-a)) s :=
      hlin.pow 2
    have hinv : HasDerivAt (fun u => ((1 - a * u) ^ 2)⁻¹)
        (-(2 * (1 - a * s) ^ (2 - 1) * (-a)) / ((1 - a * s) ^ 2) ^ 2) s :=
      hsq.inv (pow_ne_zero 2 hpos.ne')
    have hF_eq : F = fun u => (1 / (2 * a)) * ((1 - a * u) ^ 2)⁻¹ := by
      ext u; simp only [F, one_div]
    rw [hF_eq]
    have h := hinv.const_mul (1 / (2 * a))
    convert h using 1
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
    field_simp [ha.ne', hpos.ne']; ring
  have hint : IntervalIntegrable (fun s => (1 - a * s) ^ (-3 : ℤ)) MeasureTheory.volume 0 (β / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro s hs
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (β / 2) := by rwa [Set.uIcc_of_le (by linarith)] at hs
    have hpos : 0 < 1 - a * s := by nlinarith [hs_mem.1, hs_mem.2]
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.zpow₀ (-3 : ℤ)
      (Or.inl hpos.ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, sub_zero, one_pow, div_one]; ring

/-- **Power-series identity:** `∑' k : ℕ, ((k + 2).choose k : ℝ) * x ^ k = (1 - x)⁻¹ ^ 3` for `0 ≤ x < 1`. -/
lemma tsum_choose_add_two_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' k : ℕ, (((k + 2).choose k : ℕ) : ℝ) * x ^ k = (1 - x) ^ (-3 : ℤ) := by
  have h1 : HasSum (fun k : ℕ => x ^ k) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0 hx1
  have h1_norm : Summable (fun k : ℕ => ‖x ^ k‖) := by
    simpa [Real.norm_of_nonneg (pow_nonneg hx0 _)] using h1.summable
  have h2_tsum : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * x ^ k = (1 - x)⁻¹ * (1 - x)⁻¹ := by
    have hcp := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1_norm h1_norm
    rw [h1.tsum_eq] at hcp
    rw [hcp]
    congr 1; ext k
    have hterm : ∀ p ∈ Finset.antidiagonal k, x ^ p.1 * x ^ p.2 = x ^ k := fun p hp => by
      rw [← pow_add, Finset.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  have h2_norm : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℝ) * x ^ k‖) := by
    have h := summable_norm_sum_mul_antidiagonal_of_summable_norm h1_norm h1_norm
    refine h.congr fun k => ?_
    have hterm : ∀ p ∈ Finset.antidiagonal k, x ^ p.1 * x ^ p.2 = x ^ k := fun p hp => by
      rw [← pow_add, Finset.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  have h3_tsum : ∑' k : ℕ, (((k + 2).choose k : ℕ) : ℝ) * x ^ k = ((1 - x)⁻¹ * (1 - x)⁻¹) * (1 - x)⁻¹ := by
    have hcp := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h2_norm h1_norm
    rw [h2_tsum, h1.tsum_eq] at hcp
    rw [hcp]
    congr 1; ext k
    have hsum_nat : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, (p.1 + 1) = (k + 2).choose k := fun k => by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => i + 1)]
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih, show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ]
          rw [Nat.choose_succ_self_right (k + 1)]
    have hterm : ∀ p ∈ Finset.antidiagonal k, ((p.1 + 1 : ℕ) : ℝ) * x ^ p.1 * x ^ p.2 = ((p.1 + 1 : ℕ) : ℝ) * x ^ k :=
      fun p hp => by rw [mul_assoc, ← pow_add, Finset.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    rw [← Nat.cast_sum]; exact_mod_cast (hsum_nat k).symm
  rw [h3_tsum, zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, ← inv_pow]
  ring

/-- **Combinatorial commutator bound (Theorem 5, Part 3(ii)):**
If `‖ad_{H₀}^k(V)‖ ≤ ‖V‖ * (2 J̃)^k * ∏_{j=1}^k (w₀ + j (R - 1))` with `w₀ ≤ 2 (R - 1)`, then
`‖V‖ * (2 J̃)^k * ∏_{j=1}^k (w₀ + j (R - 1)) ≤ ‖V‖ * k! * (k + 2).choose k * (2 J̃ (R - 1))^k`! -/
lemma bch_combinatorial_bound {R : ℕ} (hR : 2 ≤ R) {J_tilde v_norm : ℝ} (hJt : 0 ≤ J_tilde) (hv : 0 ≤ v_norm)
    (w₀ : ℕ) (hw₀ : w₀ ≤ 2 * (R - 1)) (k : ℕ) :
    v_norm * (2 * J_tilde) ^ k * (∏ j ∈ Finset.range k, ((w₀ + (j + 1) * (R - 1) : ℕ) : ℝ)) ≤
      v_norm * (k.factorial : ℝ) * (((k + 2).choose k : ℕ) : ℝ) * (2 * J_tilde * ((R : ℝ) - 1)) ^ k := by
  have hR1 : (R : ℝ) - 1 = ((R - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  rw [hR1]
  have hprod_le : (∏ j ∈ Finset.range k, ((w₀ + (j + 1) * (R - 1) : ℕ) : ℝ)) ≤
      (k.factorial : ℝ) * (((k + 2).choose k : ℕ) : ℝ) * (((R - 1 : ℕ) : ℝ)) ^ k := by
    have hstep1 : ∏ j ∈ Finset.range k, ((w₀ + (j + 1) * (R - 1) : ℕ) : ℝ) ≤
        ∏ j ∈ Finset.range k, (((j + 3 : ℕ) : ℝ) * ((R - 1 : ℕ) : ℝ)) := by
      gcongr with j _
      have hnat : w₀ + (j + 1) * (R - 1) ≤ (j + 3) * (R - 1) := by
        calc w₀ + (j + 1) * (R - 1) ≤ 2 * (R - 1) + (j + 1) * (R - 1) := Nat.add_le_add_right hw₀ _
          _ = (j + 3) * (R - 1) := by ring
      rw [← Nat.cast_mul]; exact_mod_cast hnat
    refine le_trans hstep1 ?_
    clear hstep1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) k)
    have hnat_eq : ∏ j ∈ Finset.range k, (j + 3) = k.factorial * (k + 2).choose k := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.prod_range_succ, ih]
          have h1 : (k + 1).factorial * (k + 1 + 2).choose (k + 1) * 2 =
              (k.factorial * (k + 2).choose k * 2) * (k + 3) := by
            have hch1 : (k + 2).choose k * k.factorial * 2 = (k + 2).factorial := by
              have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + 2 by omega)
              simpa [show k + 2 - k = 2 by omega, Nat.factorial] using h
            have hch2 : (k + 1 + 2).choose (k + 1) * (k + 1).factorial * 2 = (k + 3).factorial := by
              have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ k + 3 by omega)
              simpa [show k + 3 - (k + 1) = 2 by omega, Nat.factorial] using h
            calc (k + 1).factorial * (k + 1 + 2).choose (k + 1) * 2
                = (k + 1 + 2).choose (k + 1) * (k + 1).factorial * 2 := by ring
              _ = (k + 3).factorial := hch2
              _ = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
              _ = (k + 3) * ((k + 2).choose k * k.factorial * 2) := by rw [hch1]
              _ = (k.factorial * (k + 2).choose k * 2) * (k + 3) := by ring
          exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) (by
            calc k.factorial * (k + 2).choose k * (k + 3) * 2
                = k.factorial * (k + 2).choose k * 2 * (k + 3) := by ring
              _ = (k + 1).factorial * (k + 1 + 2).choose (k + 1) * 2 := h1.symm)
    rw [← Nat.cast_prod, ← Nat.cast_mul]; exact_mod_cast hnat_eq.le
  have h1 : v_norm * (2 * J_tilde) ^ k * (∏ j ∈ Finset.range k, ((w₀ + (j + 1) * (R - 1) : ℕ) : ℝ)) ≤
      v_norm * (2 * J_tilde) ^ k * ((k.factorial : ℝ) * (((k + 2).choose k : ℕ) : ℝ) * (((R - 1 : ℕ) : ℝ)) ^ k) :=
    mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hv (pow_nonneg (by linarith) k))
  have hrhs : v_norm * (2 * J_tilde) ^ k * ((k.factorial : ℝ) * (((k + 2).choose k : ℕ) : ℝ) * (((R - 1 : ℕ) : ℝ)) ^ k) =
      v_norm * (k.factorial : ℝ) * (((k + 2).choose k : ℕ) : ℝ) * (2 * J_tilde * (((R - 1 : ℕ) : ℝ))) ^ k := by
    rw [mul_pow]; ring
  rwa [hrhs] at h1

/-- **Theorem 5, Part 3(ii) (`thm:gibbs`, Eq. (`eq:kbch`)):**
Self-contained high-temperature BCH + Grönwall bound: if `H₀, V` are Hermitian, `0 < β < (J̃ (R - 1))⁻¹`,
`opNormLe V (C_R * J)`, and the iterated commutators satisfy the 1D finite-range growth bound
`opNormLe (adPow H₀ k V) (C_R * J * k! * (k + 2).choose k * (2 J̃ (R - 1))^k)` for all `k : ℕ`, then
`opNormLe (matExp (-β/2 • H₀) * matExp (β/2 • (H₀ + V))) (K_BCH β J̃ J C_R R)`! -/
theorem theorem5_part3_ii_bch_bound {D R : ℕ} (hR : 2 ≤ R) {β J_tilde J C_R : ℝ}
    (hβ : 0 < β) (hJt : 0 < J_tilde) (hJ : 0 < J) (hCR : 0 < C_R)
    (hhigh : β < (J_tilde * ((R : ℝ) - 1))⁻¹)
    {H₀ V : Matrix (Fin D) (Fin D) ℂ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (had_bd : ∀ k : ℕ, opNormLe (adPow H₀ k V)
      (C_R * J * (k.factorial : ℝ) * (((k + 2).choose k : ℕ) : ℝ) * (2 * J_tilde * ((R : ℝ) - 1)) ^ k)) :
    opNormLe (matExp (-((β / 2 : ℝ) : ℂ) • H₀) * matExp (((β / 2 : ℝ) : ℂ) • (H₀ + V)))
      (K_BCH β J_tilde J C_R R) := by
  set a : ℝ := 2 * J_tilde * ((R : ℝ) - 1)
  have hR1 : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have ha_pos : 0 < a := by positivity
  have ha_small : a * (β / 2) < 1 := by
    have hpos : 0 < J_tilde * ((R : ℝ) - 1) := mul_pos hJt hR1
    have h1 : J_tilde * ((R : ℝ) - 1) * β < 1 := by
      have hmul := mul_lt_mul_of_pos_left hhigh hpos
      rwa [mul_inv_cancel₀ hpos.ne'] at hmul
    simp only [a]; linarith
  -- Equip `ℂ^D` with the Euclidean norm `‖x‖₂^2 = (star x ⬝ᵥ x).re`, and apply Grönwall's inequality
  -- to `u(s) := ‖E(s) x‖₂^2` where `E(s) := NormedSpace.exp (-s • H₀) * NormedSpace.exp (s • (H₀ + V))`!
  rw [opNormLe_iff_quad]
  refine ⟨Real.exp_pos _ |>.le, fun x => ?_⟩
  let E : ℝ → Matrix (Fin D) (Fin D) ℂ := fun s =>
    NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * NormedSpace.exp (((s : ℝ) : ℂ) • (H₀ + V))
  have hE_eq : matExp (-((β / 2 : ℝ) : ℂ) • H₀) * matExp (((β / 2 : ℝ) : ℂ) • (H₀ + V)) = E (β / 2) := by
    have h1 : (-((β / 2 : ℝ) : ℂ) • H₀).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH₀.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
    have h2 : (((β / 2 : ℝ) : ℂ) • (H₀ + V)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hH₀.add hV).eq, Complex.star_def, Complex.conj_ofReal]
    rw [matExp_eq_normedSpace_exp h1, matExp_eq_normedSpace_exp h2]
  rw [hE_eq]
  let W : ℝ → Matrix (Fin D) (Fin D) ℂ := fun s =>
    NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * V * NormedSpace.exp (((s : ℝ) : ℂ) • H₀)
  have hderiv_exp : ∀ (M : Matrix (Fin D) (Fin D) ℂ) (s : ℝ),
      HasDerivAt (fun t : ℝ => NormedSpace.exp (((t : ℝ) : ℂ) • M))
        (M * NormedSpace.exp (((s : ℝ) : ℂ) • M)) s := fun M s => by
    have h1 := hasDerivAt_exp_smul_const M s
    have heq : (fun t : ℝ => NormedSpace.exp (t • M)) =
        (fun t : ℝ => NormedSpace.exp (((t : ℝ) : ℂ) • M)) := by
      ext t i j; simp
    have heq2 : s • M = ((s : ℝ) : ℂ) • M := by ext i j; simp
    rw [heq, heq2] at h1
    have hcomm_M : NormedSpace.exp (((s : ℝ) : ℂ) • M) * M = M * NormedSpace.exp (((s : ℝ) : ℂ) • M) :=
      ((Commute.refl M).smul_left ((s : ℝ) : ℂ)).exp_left.eq
    rwa [hcomm_M] at h1
  have hderiv_E : ∀ s : ℝ, HasDerivAt E (W s * E s) s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (-((t : ℝ) : ℂ) • H₀))
        ((-H₀) * NormedSpace.exp (-((s : ℝ) : ℂ) • H₀)) s := by
      have h := hderiv_exp (-H₀) s
      have heq1 : (fun t : ℝ => NormedSpace.exp (((t : ℝ) : ℂ) • (-H₀))) =
          (fun t : ℝ => NormedSpace.exp (-((t : ℝ) : ℂ) • H₀)) := by
        ext t i j; simp [smul_neg, neg_smul]
      have heq2 : ((s : ℝ) : ℂ) • (-H₀) = -((s : ℝ) : ℂ) • H₀ := by
        ext i j; simp [smul_neg, neg_smul]
      rw [heq1, heq2] at h; exact h
    have h2 := hderiv_exp (H₀ + V) s
    have hprod := h1.mul h2
    convert hprod using 1
    have hcomm_H0 : (-H₀) * NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) =
        NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * (-H₀) := by
      have h : Commute (-H₀) (-((s : ℝ) : ℂ) • H₀) := by
        simp [Commute, SemiconjBy]
      exact h.exp_right.eq
    have hexp_inv : NormedSpace.exp (((s : ℝ) : ℂ) • H₀) *
        NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) = 1 := by
      have hcomm_s : Commute (((s : ℝ) : ℂ) • H₀) (-((s : ℝ) : ℂ) • H₀) := by
        simp [Commute, SemiconjBy]
      rw [← NormedSpace.exp_add_of_commute hcomm_s, neg_smul, add_neg_cancel, NormedSpace.exp_zero]
    simp only [W, E]
    calc NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * V * NormedSpace.exp (((s : ℝ) : ℂ) • H₀) *
          (NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * NormedSpace.exp (((s : ℝ) : ℂ) • (H₀ + V)))
        = NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * V *
            (NormedSpace.exp (((s : ℝ) : ℂ) • H₀) * NormedSpace.exp (-((s : ℝ) : ℂ) • H₀)) *
            NormedSpace.exp (((s : ℝ) : ℂ) • (H₀ + V)) := by simp [Matrix.mul_assoc]
      _ = NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * V * NormedSpace.exp (((s : ℝ) : ℂ) • (H₀ + V)) := by
            rw [hexp_inv, Matrix.mul_one]
      _ = NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * (-H₀) * NormedSpace.exp (((s : ℝ) : ℂ) • (H₀ + V)) +
          NormedSpace.exp (-((s : ℝ) : ℂ) • H₀) * ((H₀ + V) * NormedSpace.exp (((s : ℝ) : ℂ) • (H₀ + V))) := by
            simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [← hcomm_H0]
  -- Bound `opNormLe (W s) (C_R * J / (1 - a * s)^3)` for all `s ∈ [0, β / 2]` via the BCH Taylor series!
  -- Specifically, `W(s) = ∑' k, ((-s)^k / k!) • adPow H₀ k V` (proved via uniqueness of ODE or iterated derivative)!
  have hW_bd : ∀ s ∈ Set.Icc (0 : ℝ) (β / 2), opNormLe (W s) (C_R * J * (1 - a * s) ^ (-3 : ℤ)) := by
    intro s hs
    have h1as_pos : 0 < 1 - a * s := by nlinarith [hs.1, hs.2]
    -- Show `W(s) = ∑' k, ((-s)^k / k!) • adPow H₀ k V` by comparing `W(s)` with the power series `S(s)`:
    -- `W(0) = V`, and `d/ds (exp(-s H₀) X exp(s H₀)) = exp(-s H₀) (-(H₀ X - X H₀)) exp(s H₀)`!
    -- Even better: for any `y, z ∈ ℂ^D`, `f(t) := ⟨y, W(t) z⟩` is analytic on `ℝ` with `f^{(k)}(0) = (-1)^k ⟨y, adPow H₀ k V z⟩`,
    -- and its Taylor remainder `R_N(s) = (1/N!) ∫_0^s (s - t)^N f^{(N+1)}(t) dt → 0`!
    -- Actually, we can prove `W(s) = ∑' k, ((-s)^k / k!) • adPow H₀ k V` directly from `NormedSpace.exp_eq_tsum_div`
    -- via the Cauchy product of `exp(-s H₀)` and `exp(s H₀)`!
    have hBCH : W s = ∑' k : ℕ, ((((-s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • adPow H₀ k V) := by
      -- Prove the binomial identity `adPow H₀ k V = ∑ j ∈ range (k + 1), (-1)^j * C(k, j) • H₀^{k - j} * V * H₀^j`!
      have had_binom : ∀ k : ℕ, adPow H₀ k V =
          ∑ p ∈ Finset.antidiagonal k, ((((-1 : ℝ) ^ p.2 * (k.choose p.1 : ℝ) : ℝ) : ℂ) • (H₀ ^ p.1 * V * H₀ ^ p.2)) := by
        intro k; induction k with
        | zero => simp [adPow]
        | succ k ih =>
            simp only [adPow, ih, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((((-1 : ℝ) ^ j * ((k + 1).choose i : ℝ) : ℝ) : ℂ) • (H₀ ^ i * V * H₀ ^ j)))]
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((((-1 : ℝ) ^ j * (k.choose i : ℝ) : ℝ) : ℂ) • (H₀ * (H₀ ^ i * V * H₀ ^ j))))]
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((((-1 : ℝ) ^ j * (k.choose i : ℝ) : ℝ) : ℂ) • (H₀ ^ i * V * H₀ ^ j * H₀)))]
            have h1 : ∑ i ∈ Finset.range (k + 1), ((((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) : ℝ) : ℂ) • (H₀ * (H₀ ^ i * V * H₀ ^ (k - i)))) =
                ∑ i ∈ Finset.range (k + 1), ((((-1 : ℝ) ^ (k + 1 - (i + 1)) * (k.choose i : ℝ) : ℝ) : ℂ) • (H₀ ^ (i + 1) * V * H₀ ^ (k + 1 - (i + 1)))) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ', show k + 1 - (i + 1) = k - i by omega]
            have h2 : ∑ i ∈ Finset.range (k + 1), ((((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) : ℝ) : ℂ) • (H₀ ^ i * V * H₀ ^ (k - i) * H₀)) =
                ∑ i ∈ Finset.range (k + 1), ((((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) : ℝ) : ℂ) • (H₀ ^ i * V * H₀ ^ (k + 1 - i))) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [Matrix.mul_assoc, ← pow_succ, show k - i + 1 = k + 1 - i by omega]
            -- Align the middle sums over `Finset.range k`!
            have hmid : (∑ i ∈ Finset.range k, ((((-1 : ℝ) ^ (k + 1 - (i + 1)) * (k.choose i : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ (i + 1) * V * H₀ ^ (k + 1 - (i + 1))))) -
                (∑ i ∈ Finset.range k, ((((-1 : ℝ) ^ (k - (i + 1)) * (k.choose (i + 1) : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ (i + 1) * V * H₀ ^ (k + 1 - (i + 1))))) =
                ∑ i ∈ Finset.range k, ((((-1 : ℝ) ^ (k + 1 - (i + 1)) * ((k + 1).choose (i + 1) : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ (i + 1) * V * H₀ ^ (k + 1 - (i + 1)))) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : i < k := Finset.mem_range.mp hi
              rw [← sub_smul, ← Complex.ofReal_sub]
              congr 2
              have hexp : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by omega
              rw [hexp, pow_succ, Nat.choose_succ_succ]; push_cast; ring
            -- Combine boundary terms (`i = 0` and `i = k + 1`) with `hmid`!
            have hneg_zero : -(((((-1 : ℝ) ^ k : ℝ) : ℂ)) • (V * H₀ ^ (k + 1))) =
                ((((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ)) • (V * H₀ ^ (k + 1)) := by
              rw [pow_succ, ← neg_smul, ← Complex.ofReal_neg]; congr 2; ring
            have hlast : ((((-1 : ℝ) ^ (k + 1 - (k + 1)) * (k.choose k : ℝ) : ℝ) : ℂ) •
                (H₀ ^ (k + 1) * V * H₀ ^ (k + 1 - (k + 1)))) = H₀ ^ (k + 1) * V := by
              simp
            -- Match LHS and RHS cleanly via `Finset.sum_range_succ` on the first sum and `Finset.sum_range_succ'` on the second!
            rw [h1, h2]
            have hL1 : ∑ i ∈ Finset.range (k + 1), ((((-1 : ℝ) ^ (k + 1 - (i + 1)) * (k.choose i : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ (i + 1) * V * H₀ ^ (k + 1 - (i + 1)))) =
                (∑ i ∈ Finset.range k, ((((-1 : ℝ) ^ (k + 1 - (i + 1)) * (k.choose i : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ (i + 1) * V * H₀ ^ (k + 1 - (i + 1))))) + H₀ ^ (k + 1) * V := by
              rw [Finset.sum_range_succ, hlast]
            have hL2 : ∑ i ∈ Finset.range (k + 1), ((((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ i * V * H₀ ^ (k + 1 - i))) =
                (∑ i ∈ Finset.range k, ((((-1 : ℝ) ^ (k - (i + 1)) * (k.choose (i + 1) : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ (i + 1) * V * H₀ ^ (k + 1 - (i + 1))))) +
                (((((-1 : ℝ) ^ k : ℝ) : ℂ)) • (V * H₀ ^ (k + 1))) := by
              rw [Finset.sum_range_succ']; simp [pow_zero, Nat.choose_zero_right]
            have hR : ∑ i ∈ Finset.range (k + 1 + 1), ((((-1 : ℝ) ^ (k + 1 - i) * ((k + 1).choose i : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ i * V * H₀ ^ (k + 1 - i))) =
                (∑ i ∈ Finset.range k, ((((-1 : ℝ) ^ (k + 1 - (i + 1)) * ((k + 1).choose (i + 1) : ℝ) : ℝ) : ℂ) •
                  (H₀ ^ (i + 1) * V * H₀ ^ (k + 1 - (i + 1))))) + H₀ ^ (k + 1) * V +
                (((((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ)) • (V * H₀ ^ (k + 1))) := by
              rw [Finset.sum_range_succ', Finset.sum_range_succ]
              simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, pow_zero,
                Nat.cast_one, mul_one, Complex.ofReal_one, one_smul, Matrix.one_mul, Matrix.mul_one]
            rw [hL1, hL2, hR, ← hmid, ← hneg_zero]; abel
      -- Now expand `W s = exp(-s H₀) * V * exp(s H₀)` using Cauchy product of absolutely convergent `exp` series!
      let f : ℕ → Matrix (Fin D) (Fin D) ℂ := fun m => ((m.factorial : ℂ)⁻¹ • (-((s : ℝ) : ℂ) • H₀) ^ m) * V
      let g : ℕ → Matrix (Fin D) (Fin D) ℂ := fun n => (n.factorial : ℂ)⁻¹ • (((s : ℝ) : ℂ) • H₀) ^ n
      have hsum1 : Summable (fun m => ‖f m‖) := by
        have h := (NormedSpace.expSeries_summable' (𝕂 := ℂ) (-((s : ℝ) : ℂ) • H₀)).norm
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (h.mul_right ‖V‖)
        exact norm_mul_le _ _
      have hsum2 : Summable (fun n => ‖g n‖) :=
        (NormedSpace.expSeries_summable' (𝕂 := ℂ) (((s : ℝ) : ℂ) • H₀)).norm
      have hW_mul : W s = (∑' m : ℕ, f m) * (∑' n : ℕ, g n) := by
        simp only [W, f, g]
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        congr 1
        exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (-((s : ℝ) : ℂ) • H₀)).tsum_mul_right V |>.symm
      have hcp : W s = ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 := by
        rw [hW_mul, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum1 hsum2]
      have hdiag_eq : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2 =
          ((((-s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • adPow H₀ k V) := fun k => by
        rw [had_binom k, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        dsimp only [f, g]
        rw [show (-((s : ℝ) : ℂ) • H₀) = (((-s : ℝ) : ℂ)) • H₀ by ext i j; simp,
          smul_pow, smul_pow, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, smul_smul, smul_smul,
          Matrix.mul_assoc]
        congr 1
        have hch : (k.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) = (k.factorial : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (show p.1 ≤ k by omega)
          rw [show k - p.1 = p.2 by omega] at h; exact_mod_cast h
        have hpow_s : (-s) ^ p.1 * s ^ p.2 = (-s) ^ k * (-1) ^ p.2 := by
          rw [← hpk, pow_add, show (-s) ^ p.2 = (-1) ^ p.2 * s ^ p.2 by rw [← mul_pow]; simp]
          have hsq : ((-1 : ℝ) ^ p.2) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          calc (-s) ^ p.1 * s ^ p.2
              = (-s) ^ p.1 * (((-1 : ℝ) ^ p.2) ^ 2 * s ^ p.2) := by rw [hsq, one_mul]
            _ = ((-s) ^ p.1 * ((-1 : ℝ) ^ p.2 * s ^ p.2)) * (-1 : ℝ) ^ p.2 := by ring
        have hreal : (p.1.factorial : ℝ)⁻¹ * ((-s) ^ p.1 * ((p.2.factorial : ℝ)⁻¹ * s ^ p.2)) =
            (-s) ^ k / (k.factorial : ℝ) * ((-1) ^ p.2 * (k.choose p.1 : ℝ)) := by
          have hne1 : (p.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : (p.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hnek : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hne1, hne2, hnek]
          calc (-s) ^ p.1 * s ^ p.2 * (k.factorial : ℝ)
              = (-s) ^ k * (-1) ^ p.2 * ((k.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by
                  rw [hpow_s, hch]
            _ = (p.1.factorial : ℝ) * (p.2.factorial : ℝ) * (-s) ^ k * (-1) ^ p.2 * (k.choose p.1 : ℝ) := by ring
        have hreal_c : (((p.1.factorial : ℝ)⁻¹ * ((-s) ^ p.1 * ((p.2.factorial : ℝ)⁻¹ * s ^ p.2)) : ℝ) : ℂ) =
            ((((-s) ^ k / (k.factorial : ℝ) * ((-1) ^ p.2 * (k.choose p.1 : ℝ)) : ℝ) : ℂ)) :=
          congrArg Complex.ofReal hreal
        push_cast at hreal_c ⊢
        linear_combination hreal_c
      rw [hcp]; exact tsum_congr hdiag_eq
    -- Triangle inequality for `opNormLe` on the convergent BCH series using `‖·‖` (L2Operator norm)!
    have hnorm_sq_dot : ∀ v : EuclideanSpace ℂ (Fin D),
        ‖v‖ ^ 2 = (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v).re := fun v => by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (star (WithLp.ofLp v i) * WithLp.ofLp v i).re = Complex.normSq (WithLp.ofLp v i) := by
        simp [Complex.mul_re, Complex.normSq_apply]
      rw [this, Complex.normSq_eq_norm_sq]
    have hop_to_norm : ∀ (M : Matrix (Fin D) (Fin D) ℂ) (K : ℝ), opNormLe M K → ‖M‖ ≤ K := by
      intro M K hM
      obtain ⟨hK, hq⟩ := (opNormLe_iff_quad M K).mp hM
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
      have hsq : ‖(Matrix.toEuclideanLin M) v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
        rw [hnorm_sq_dot, mul_pow, hnorm_sq_dot]
        exact hq (WithLp.ofLp v)
      exact le_of_sq_le_sq hsq (mul_nonneg hK (norm_nonneg v))
    have hnorm_to_op : ∀ (M : Matrix (Fin D) (Fin D) ℂ) (K : ℝ), 0 ≤ K → ‖M‖ ≤ K → opNormLe M K := by
      intro M K hK hle
      rw [opNormLe_iff_quad]
      refine ⟨hK, fun y => ?_⟩
      let v : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 y
      have h1 : ‖(Matrix.toEuclideanLin M) v‖ ≤ ‖M‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.le_opNorm _ v
      have h2 : ‖(Matrix.toEuclideanLin M) v‖ ≤ K * ‖v‖ :=
        le_trans h1 (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
      have hsq : ‖(Matrix.toEuclideanLin M) v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [hnorm_sq_dot, mul_pow, hnorm_sq_dot] at hsq
      exact hsq
    refine hnorm_to_op (W s) _ (by positivity) ?_
    rw [hBCH]
    have hterm_le : ∀ k : ℕ, ‖((((-s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • adPow H₀ k V)‖ ≤
        C_R * J * (((k + 2).choose k : ℕ) : ℝ) * (a * s) ^ k := fun k => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
        abs_of_nonneg hs.1, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := hop_to_norm _ _ (had_bd k)
      calc s ^ k / (k.factorial : ℝ) * ‖adPow H₀ k V‖
          ≤ s ^ k / (k.factorial : ℝ) * (C_R * J * (k.factorial : ℝ) * (((k + 2).choose k : ℕ) : ℝ) * a ^ k) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg (pow_nonneg hs.1 k) (Nat.cast_nonneg _))
        _ = C_R * J * (((k + 2).choose k : ℕ) : ℝ) * (a * s) ^ k := by
            have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            rw [mul_pow]; field_simp [hfk]; simp only [a, mul_pow]; ring
    have hmaj_sum : HasSum (fun k : ℕ => C_R * J * (((k + 2).choose k : ℕ) : ℝ) * (a * s) ^ k)
        (C_R * J * (1 - a * s) ^ (-3 : ℤ)) := by
      have has0 := tsum_choose_add_two_mul_pow (x := a * s) (mul_nonneg ha_pos.le hs.1) (by linarith)
      have hsum0 : Summable (fun k : ℕ => (((k + 2).choose k : ℕ) : ℝ) * (a * s) ^ k) := by
        have h1n : Summable (fun k : ℕ => ‖(a * s) ^ k‖) := by
          simpa [Real.norm_of_nonneg (pow_nonneg (mul_nonneg ha_pos.le hs.1) _)] using
            (hasSum_geometric_of_lt_one (mul_nonneg ha_pos.le hs.1) (by linarith : a * s < 1)).summable
        have h2n : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℝ) * (a * s) ^ k‖) := by
          have h := summable_norm_sum_mul_antidiagonal_of_summable_norm h1n h1n
          refine h.congr fun k => ?_
          have hterm : ∀ p ∈ Finset.antidiagonal k, (a * s) ^ p.1 * (a * s) ^ p.2 = (a * s) ^ k := fun p hp => by
            rw [← pow_add, Finset.mem_antidiagonal.mp hp]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        have h3n := summable_norm_sum_mul_antidiagonal_of_summable_norm h2n h1n
        refine h3n.of_norm.congr fun k => ?_
        have hterm : ∀ p ∈ Finset.antidiagonal k, ((p.1 + 1 : ℕ) : ℝ) * (a * s) ^ p.1 * (a * s) ^ p.2 =
            ((p.1 + 1 : ℕ) : ℝ) * (a * s) ^ k := fun p hp => by rw [mul_assoc, ← pow_add, Finset.mem_antidiagonal.mp hp]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        congr 1
        have hsum_nat : ∀ n : ℕ, ∑ p ∈ Finset.antidiagonal n, (p.1 + 1) = (n + 2).choose n := fun n => by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => i + 1)]
          induction n with
          | zero => simp
          | succ n ih =>
              rw [Finset.sum_range_succ, ih, show n + 1 + 2 = (n + 2) + 1 by omega, Nat.choose_succ_succ]
              rw [Nat.choose_succ_self_right (n + 1)]
        rw [← Nat.cast_sum]; exact_mod_cast hsum_nat k
      have hhas := hsum0.hasSum
      rw [has0] at hhas
      simpa [mul_assoc] using hhas.mul_left (C_R * J)
    have hnorm_sum : Summable (fun k : ℕ => ‖((((-s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • adPow H₀ k V)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum.summable
    exact le_trans (norm_tsum_le_tsum_norm hnorm_sum)
      (le_trans (Summable.tsum_le_tsum hterm_le hnorm_sum hmaj_sum.summable) hmaj_sum.tsum_eq.le)
  -- Grönwall's inequality on `u(s) := ‖E(s) x‖₂^2`!
  let u : ℝ → ℝ := fun s => (star (E s |>.mulVec x) ⬝ᵥ (E s |>.mulVec x)).re
  let Φ : ℝ → ℝ := fun s => Real.exp (-(2 * C_R * J) * ((1 / (2 * a)) * (1 / (1 - a * s) ^ 2 - 1)))
  have hderiv_u : ∀ s : ℝ, HasDerivAt u (2 * (star (E s |>.mulVec x) ⬝ᵥ ((W s * E s).mulVec x)).re) s := by
    intro s
    have hv_deriv : ∀ i : Fin D, HasDerivAt (fun t : ℝ => (E t |>.mulVec x) i) (((W s * E s).mulVec x) i) s := by
      intro i
      let L : Matrix (Fin D) (Fin D) ℂ →L[ℝ] ℂ :=
        ⟨{ toFun := fun M => (M.mulVec x) i
           map_add' := fun M₁ M₂ => by simp [Matrix.add_mulVec]
           map_smul' := fun c M => by simp [Matrix.smul_mulVec] },
         LinearMap.continuous_of_finiteDimensional _⟩
      exact L.hasFDerivAt.comp_hasDerivAt s (hderiv_E s)
    have hu_eq : u = fun t => ∑ i : Fin D, (((E t |>.mulVec x) i).re ^ 2 + ((E t |>.mulVec x) i).im ^ 2) := by
      ext t; simp only [u, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.star_def, Complex.mul_re]; ring
    rw [hu_eq]
    have hsum_d : HasDerivAt (fun t => ∑ i : Fin D, (((E t |>.mulVec x) i).re ^ 2 + ((E t |>.mulVec x) i).im ^ 2))
        (∑ i : Fin D, (2 * ((E s |>.mulVec x) i).re * (((W s * E s).mulVec x) i).re +
          2 * ((E s |>.mulVec x) i).im * (((W s * E s).mulVec x) i).im)) s := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hre : HasDerivAt (fun t => ((E t |>.mulVec x) i).re) ((((W s * E s).mulVec x) i).re) s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hv_deriv i)
      have him : HasDerivAt (fun t => ((E t |>.mulVec x) i).im) ((((W s * E s).mulVec x) i).im) s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hv_deriv i)
      have hre2 := hre.pow 2
      have him2 := him.pow 2
      convert hre2.add him2 using 1; ring
    convert hsum_d using 1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.star_def, Complex.mul_re]; ring
  have hderiv_Φ : ∀ s ∈ Set.Icc (0 : ℝ) (β / 2),
      HasDerivAt Φ (-(2 * C_R * J * (1 - a * s) ^ (-3 : ℤ)) * Φ s) s := by
    intro s hs
    have hpos : 0 < 1 - a * s := by nlinarith [hs.1, hs.2]
    have hlin : HasDerivAt (fun t => 1 - a * t) (-a) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul a)
      convert h1 using 1; ring
    have hsq : HasDerivAt (fun t => (1 - a * t) ^ 2) (2 * (1 - a * s) ^ (2 - 1) * (-a)) s := hlin.pow 2
    have hinv : HasDerivAt (fun t => ((1 - a * t) ^ 2)⁻¹)
        (-(2 * (1 - a * s) ^ (2 - 1) * (-a)) / ((1 - a * s) ^ 2) ^ 2) s := hsq.inv (pow_ne_zero 2 hpos.ne')
    have hinner : HasDerivAt (fun t => -(2 * C_R * J) * ((1 / (2 * a)) * (1 / (1 - a * t) ^ 2 - 1)))
        (-(2 * C_R * J * (1 - a * s) ^ (-3 : ℤ))) s := by
      have h1 := ((hinv.sub_const 1).const_mul (1 / (2 * a))).const_mul (-(2 * C_R * J))
      convert h1 using 1
      · ext t; simp [one_div]
      · rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
        field_simp [ha_pos.ne', hpos.ne']; ring
    have hexp := hinner.exp
    convert hexp using 1; ring
  have hanti : AntitoneOn (fun s => Φ s * u s) (Set.Icc (0 : ℝ) (β / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (β / 2)) ?_ ?_ ?_
    · exact fun s hs => ((hderiv_Φ s hs).mul (hderiv_u s)).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) (β / 2) := interior_subset hs
      exact ((hderiv_Φ s hs').mul (hderiv_u s)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) (β / 2) := interior_subset hs
      have h1as_pos : 0 < 1 - a * s := by nlinarith [hs'.1, hs'.2]
      have hderiv_val : deriv (fun t => Φ t * u t) s =
          (-(2 * C_R * J * (1 - a * s) ^ (-3 : ℤ)) * Φ s) * u s +
            Φ s * (2 * (star (E s |>.mulVec x) ⬝ᵥ ((W s * E s).mulVec x)).re) :=
        ((hderiv_Φ s hs').mul (hderiv_u s)).deriv
      rw [hderiv_val]
      -- Cauchy–Schwarz + `hW_bd s hs'`!
      set v : Fin D → ℂ := E s |>.mulVec x
      have hWv : (W s * E s).mulVec x = (W s).mulVec v := by
        simp only [v, Matrix.mulVec_mulVec]
      rw [hWv]
      set M : ℝ := C_R * J * (1 - a * s) ^ (-3 : ℤ)
      have hM_nn : 0 ≤ M := by positivity
      have hW_quad := (opNormLe_iff_quad (W s) M).mp (hW_bd s hs') |>.2 v
      have hcs_v : ((star v ⬝ᵥ ((W s).mulVec v)).re) ^ 2 ≤
          (star v ⬝ᵥ v).re * (star ((W s).mulVec v) ⬝ᵥ ((W s).mulVec v)).re := by
        let ve : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 v
        let wv : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 ((W s).mulVec v)
        have hcs_e := abs_real_inner_le_norm ve wv
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs_e 2
        rw [sq_abs, mul_pow] at hsq
        have hre_in : @inner ℝ _ _ ve wv = (star v ⬝ᵥ ((W s).mulVec v)).re := by
          simp only [PiLp.inner_apply, ve, wv, dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (((W s).mulVec v) i * (starRingEnd ℂ) (v i)).re = (star (v i) * ((W s).mulVec v) i).re
          rw [mul_comm]; rfl
        have hnv : ‖ve‖ ^ 2 = (star v ⬝ᵥ v).re := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [ve, dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : (star (v i) * v i).re = Complex.normSq (v i) := by simp [Complex.mul_re, Complex.normSq_apply]
          rw [this, Complex.normSq_eq_norm_sq]
        have hnw : ‖wv‖ ^ 2 = (star ((W s).mulVec v) ⬝ᵥ ((W s).mulVec v)).re := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [wv, dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : (star (((W s).mulVec v) i) * ((W s).mulVec v) i).re = Complex.normSq (((W s).mulVec v) i) := by
            simp [Complex.mul_re, Complex.normSq_apply]
          rw [this, Complex.normSq_eq_norm_sq]
        rwa [hre_in, hnv, hnw] at hsq
      have hu_nn : 0 ≤ u s := by
        simp only [u, dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => by
          have : (star ((E s |>.mulVec x) i) * (E s |>.mulVec x) i).re = Complex.normSq ((E s |>.mulVec x) i) := by
            simp [Complex.mul_re, Complex.normSq_apply]
          rw [this]; exact Complex.normSq_nonneg _
      have hre_le : (star v ⬝ᵥ ((W s).mulVec v)).re ≤ M * u s := by
        have hsq : ((star v ⬝ᵥ ((W s).mulVec v)).re) ^ 2 ≤ (M * u s) ^ 2 := by
          calc ((star v ⬝ᵥ ((W s).mulVec v)).re) ^ 2
              ≤ u s * (star ((W s).mulVec v) ⬝ᵥ ((W s).mulVec v)).re := hcs_v
            _ ≤ u s * (M ^ 2 * u s) := mul_le_mul_of_nonneg_left hW_quad hu_nn
            _ = (M * u s) ^ 2 := by ring
        exact le_of_sq_le_sq hsq (mul_nonneg hM_nn hu_nn)
      have hΦ_pos : 0 < Φ s := Real.exp_pos _
      nlinarith
  have hgron : Φ (β / 2) * u (β / 2) ≤ Φ 0 * u 0 :=
    hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  have hu0 : u 0 = (star x ⬝ᵥ x).re := by
    simp [u, E, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hΦ_inv : (Φ (β / 2))⁻¹ = (K_BCH β J_tilde J C_R R) ^ 2 := by
    simp only [Φ, K_BCH, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; simp only [a]; field_simp [hJt.ne', hR1.ne']; ring
  rw [hΦ0, one_mul, hu0] at hgron
  have hΦ_pos : 0 < Φ (β / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hgron (inv_nonneg.mpr hΦ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hΦ_pos.ne', one_mul, hΦ_inv] at hmul
  exact hmul

/-! ### 5. Theorem 5, Part 3(iii): All-Temperature 1D Araki Extension -/

/-- **Theorem 5, Part 3(iii) (`thm:gibbs`):**
All-temperature 1D extension: given a uniform single-cut Araki expansional constant
`K_Araki(β, J, R) < ∞` (from Araki 1969 / Bluhm–Capel–Pérez-Hernández 2022) and the resulting
per-cut `D_max ≤ m (2 log K_Araki + β C(R) J)` bound (established in Part 3(i)), we obtain
`Δ_sep(A) ≤ 0` and exact all-rate strong converse equality `lowerExp s r = upperExp s r = H(r)`
for every `β > 0` and `r ∈ ℝ`! -/
theorem theorem5_part3_iii_araki_extension {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hA_ts : ∀ m n : ℕ, ∀ ρ₁ ∈ (H m).A, ∀ ρ₂ ∈ (H n).A,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ρ₁ ρ₂) ∈ (H (m + n + 1)).A)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (R : ℕ) (β J C_R K_Araki : ℝ) (hβ : 0 < β) (hJ : 0 ≤ J) (hCR : 0 ≤ C_R) (hK : 1 ≤ K_Araki)
    (haraki_cut : ∀ n₀ ≥ R, ∀ N : ℕ, ∀ ρ ∈ (H N).A,
      ∃ τ ∈ convexHull ℝ (⋃ j : Fin 1,
        blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1)) (div_mul_add_mod_eq (N + 1) (n₀ + 1))
          ((selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
            (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N).K_blk j)
          ((selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
            (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N).K_rem j)),
        dMax τ ρ ≤ (((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * (2 * Real.log K_Araki + β * C_R * J) : ℝ) : EReal)) :
    deltaSep (fun N => (H N).A) (fun N => (H N).hA_ne) (fun N => (H N).hA_sub)
      (fun N => (H N).hA_conv) (fun N => (H N).hA_comp) ≤ 0 ∧
    ∀ r : ℝ,
      lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
      upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r :=
  deltaSep_zero_of_per_cut_bound H hA_ts hB_primal hB_polar d_fn hd R
    (2 * Real.log K_Araki + β * C_R * J)
    (add_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hK)) (by positivity)) haraki_cut

/-! ### 6. End-to-End Convex-Hull Lifting, 1D Local Hamiltonians, and Full Theorem 5 Closures -/

/-- Equivalence between `opNormLe M K` and the L2 operator norm bound `‖M‖ ≤ K` for `0 ≤ K`. -/
lemma opNormLe_iff_norm_le {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) {K : ℝ} (hK : 0 ≤ K) :
    opNormLe M K ↔ ‖M‖ ≤ K := by
  have hnorm_sq_dot : ∀ v : EuclideanSpace ℂ (Fin D),
      ‖v‖ ^ 2 = (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v).re := fun v => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (star (WithLp.ofLp v i) * WithLp.ofLp v i).re = Complex.normSq (WithLp.ofLp v i) := by
      simp [Complex.mul_re, Complex.normSq_apply]
    rw [this, Complex.normSq_eq_norm_sq]
  constructor
  · intro hM
    obtain ⟨_, hq⟩ := (opNormLe_iff_quad M K).mp hM
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
    have hsq : ‖(Matrix.toEuclideanLin M) v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
      rw [hnorm_sq_dot, mul_pow, hnorm_sq_dot]
      exact hq (WithLp.ofLp v)
    exact le_of_sq_le_sq hsq (mul_nonneg hK (norm_nonneg v))
  · intro hle
    rw [opNormLe_iff_quad]
    refine ⟨hK, fun y => ?_⟩
    let v : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 y
    have h1 : ‖(Matrix.toEuclideanLin M) v‖ ≤ ‖M‖ * ‖v‖ := by
      rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.le_opNorm _ v
    have h2 : ‖(Matrix.toEuclideanLin M) v‖ ≤ K * ‖v‖ :=
      le_trans h1 (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
    have hsq : ‖(Matrix.toEuclideanLin M) v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [hnorm_sq_dot, mul_pow, hnorm_sq_dot] at hsq
    exact hsq

/-- Closedness of the PSD cone for PSD `ρ` and Hermitian `τ`: if `dMax τ ρ ≤ c`, then `τ ≤ e^c • ρ`. -/
lemma le_exp_of_dMax_le_of_posSemidef {D : ℕ} {τ ρ : Matrix (Fin D) (Fin D) ℂ}
    (hτ : τ.IsHermitian) (hρ : ρ.PosSemidef) {c : ℝ} (h : dMax τ ρ ≤ (c : EReal)) :
    τ ≤ ((Real.exp c : ℝ) : ℂ) • ρ := by
  have hH : (((Real.exp c : ℝ) : ℂ) • ρ - τ).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hτ
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hρ.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have him_zero : ∀ M : Matrix (Fin D) (Fin D) ℂ, M.IsHermitian → (star v ⬝ᵥ M.mulVec v).im = 0 := fun M hM => by
    have hconj : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
      have h1 : (star v ⬝ᵥ M.mulVec v) = (M * Matrix.vecMulVec v (star v)).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq,
        (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.eq, Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  rw [Complex.nonneg_iff]
  refine ⟨?_, (him_zero _ hH).symm⟩
  have hρv : 0 ≤ (star v ⬝ᵥ ρ.mulVec v).re := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).1
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      (star v ⬝ᵥ τ.mulVec v).re ≤ Real.exp (c + ε) * (star v ⬝ᵥ ρ.mulVec v).re := fun ε hε => by
    have hlt : dMax τ ρ < ((c + ε : ℝ) : EReal) :=
      lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by linarith))
    unfold dMax at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨lam, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨hle, hlam_lt⟩ := hlt
    have hlam : lam < c + ε := EReal.coe_lt_coe_iff.mp hlam_lt
    have hq := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlam.le) hρv)
  have hlim : Filter.Tendsto (fun ε : ℝ => Real.exp (c + ε) * (star v ⬝ᵥ ρ.mulVec v).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp c * (star v ⬝ᵥ ρ.mulVec v).re)) := by
    have h1 : Filter.Tendsto (fun ε : ℝ => Real.exp (c + ε) * (star v ⬝ᵥ ρ.mulVec v).re)
        (nhds 0) (nhds (Real.exp (c + 0) * (star v ⬝ᵥ ρ.mulVec v).re)) :=
      ((Real.continuous_exp.comp (continuous_const.add continuous_id)).mul continuous_const).continuousAt.tendsto
    rw [add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hle_lim : (star v ⬝ᵥ τ.mulVec v).re ≤ Real.exp c * (star v ⬝ᵥ ρ.mulVec v).re :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hfor_eps ε hε)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith

/-- **Convex-hull lifting lemma for `D_max`:**
If `K` is a convex set of Hermitian matrices, `G` is a set of PSD matrices, and every generator `ρ ∈ G`
admits `τ ∈ K` with `dMax τ ρ ≤ c`, then every `ρ ∈ convexHull ℝ G` admits `τ ∈ K` with `dMax τ ρ ≤ c`. -/
lemma dMax_convexHull_of_generators {D : ℕ} {G K : Set (Matrix (Fin D) (Fin D) ℂ)}
    (hG_psd : ∀ ρ ∈ G, ρ.PosSemidef) (hK_herm : ∀ τ ∈ K, τ.IsHermitian) (hK_conv : Convex ℝ K)
    {c : ℝ} (hgen : ∀ ρ ∈ G, ∃ τ ∈ K, dMax τ ρ ≤ (c : EReal)) :
    ∀ ρ ∈ convexHull ℝ G, ∃ τ ∈ K, dMax τ ρ ≤ (c : EReal) := by
  have hsub : convexHull ℝ G ⊆ {ρ | ∃ τ ∈ K, τ ≤ ((Real.exp c : ℝ) : ℂ) • ρ} := by
    refine convexHull_min (fun ρ hρ => ?_) ?_
    · obtain ⟨τ, hτ, hd⟩ := hgen ρ hρ
      exact ⟨τ, hτ, le_exp_of_dMax_le_of_posSemidef (hK_herm τ hτ) (hG_psd ρ hρ) hd⟩
    · rintro ρ₁ ⟨τ₁, hτ₁, hle₁⟩ ρ₂ ⟨τ₂, hτ₂, hle₂⟩ a b ha hb hab
      refine ⟨a • τ₁ + b • τ₂, hK_conv hτ₁ hτ₂ ha hb hab, ?_⟩
      rw [Matrix.le_iff]
      have hdiff : ((Real.exp c : ℝ) : ℂ) • (a • ρ₁ + b • ρ₂) - (a • τ₁ + b • τ₂) =
          ((a : ℝ) : ℂ) • (((Real.exp c : ℝ) : ℂ) • ρ₁ - τ₁) +
          ((b : ℝ) : ℂ) • (((Real.exp c : ℝ) : ℂ) • ρ₂ - τ₂) := by
        ext i j; simp [Complex.real_smul]; ring
      rw [hdiff]
      exact (posSemidef_smul_real (Matrix.le_iff.mp hle₁) ha).add
        (posSemidef_smul_real (Matrix.le_iff.mp hle₂) hb)
  intro ρ hρ
  obtain ⟨τ, hτ, hle⟩ := hsub hρ
  exact ⟨τ, hτ, dMax_le_of_le hle⟩

private lemma reindexMat_sub {m n : ℕ} (e : Fin m ≃ Fin n)
    (A B : Matrix (Fin m) (Fin m) ℂ) :
    reindexMat e (A - B) = reindexMat e A - reindexMat e B := by
  ext i j; simp [reindexMat]

private lemma reindexMat_finCongr_markovMat {d L₁ L₂ : ℕ} (h : L₁ = L₂)
    (π : Fin d → ℝ) (P : Fin d → Fin d → ℝ) :
    reindexMat (finCongr (congrArg (d ^ ·) h)) (markovMat d L₁ π P) = markovMat d L₂ π P := by
  subst h; ext i j; simp [reindexMat, finCongr]

private lemma kronListMat_trace_one {D : ℕ} : ∀ (m : ℕ) (f : Fin m → Matrix (Fin D) (Fin D) ℂ),
    (∀ i, (f i).trace = 1) → (kronListMat m f).trace = 1
  | 0, _, _ => by
      simp only [kronListMat, Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, pow_zero, one_smul]
  | m + 1, f, hf => by
      simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0,
        kronListMat_trace_one m (fun i => f i.succ) (fun i => hf i.succ), mul_one]

private lemma convex_densitySet_local (D : ℕ) : Convex ℝ (DensitySet D) := by
  rintro ρ₁ ⟨h1, ht1⟩ ρ₂ ⟨h2, ht2⟩ a b ha hb hab
  refine ⟨(posSemidef_smul_real h1 ha).add (posSemidef_smul_real h2 hb), ?_⟩
  simp only [Matrix.trace_add, Matrix.trace_smul, ht1, ht2, Complex.real_smul, mul_one,
    ← Complex.ofReal_add, hab, Complex.ofReal_one]

private lemma reindexMat_kronMat_kronListMat_zero {D M_dim N_dim : ℕ}
    (h : D ^ 0 * M_dim = N_dim) (h' : M_dim = N_dim)
    (f : Fin 0 → Matrix (Fin D) (Fin D) ℂ) (M : Matrix (Fin M_dim) (Fin M_dim) ℂ) :
    reindexMat (finCongr h) (kronMat (kronListMat 0 f) M) = reindexMat (finCongr h') M := by
  subst h'; ext i j
  simp only [kronListMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
    Matrix.of_apply, Matrix.one_apply, finCongr, Equiv.coe_fn_symm_mk, finProdFinEquiv_symm_apply,
    Fin.divNat, Fin.modNat, pow_zero]
  split_ifs with hcond
  · rw [one_mul]; congr 1 <;> (apply Fin.ext; simp only [Fin.val_cast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt])
  · exfalso; apply hcond; apply Fin.ext
    change (Fin.cast h.symm i).val / M_dim = (Fin.cast h.symm j).val / M_dim
    simp only [Fin.val_cast, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt]

private lemma reindexMat_kronMat_kronListMat_zero_eq {D m M_dim N_dim : ℕ} (hm0 : m = 0)
    (h : D ^ m * M_dim = N_dim) (h' : M_dim = N_dim)
    (f : Fin m → Matrix (Fin D) (Fin D) ℂ) (M : Matrix (Fin M_dim) (Fin M_dim) ℂ) :
    reindexMat (finCongr h) (kronMat (kronListMat m f) M) = reindexMat (finCongr h') M := by
  subst hm0; exact reindexMat_kronMat_kronListMat_zero h h' f M

/-- **Multi-block Markov cut bound:**
For any `n₀, N : ℕ`, `m = (N + 1) / (n₀ + 1)`, `r₀ = (N + 1) % (n₀ + 1)`, any probability vector `π`
(`0 ≤ π y ≤ 1`), and any stochastic kernel `P` with `∀ x y, κ ≤ P x y` (`0 < κ ≤ 1`), the block-product
Markov matrix `τ = (M^{(n₀+1)})^{⊗ m} ⊗ M^{(r₀)}` satisfies `dMax τ (markovMat d (N + 1) π P) ≤ m * log κ⁻¹`. -/
lemma markovMat_multicut_bound {d n₀ N : ℕ}
    {π : Fin d → ℝ} (hπ_nn : ∀ y, 0 ≤ π y) (hπ_le1 : ∀ y, π y ≤ 1)
    {P : Fin d → Fin d → ℝ} {κ : ℝ} (hP_lb : ∀ x y, κ ≤ P x y) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    dMax
      (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) ((N + 1) / (n₀ + 1)), ← pow_add,
          div_mul_add_mod_eq (N + 1) (n₀ + 1)]))
        (kronMat (kronListMat ((N + 1) / (n₀ + 1)) (fun _ => markovMat d (n₀ + 1) π P))
          (markovMat d ((N + 1) % (n₀ + 1)) π P)))
      (markovMat d (N + 1) π P) ≤
    ((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * Real.log κ⁻¹ : ℝ) := by
  have hP_nn : ∀ x y, 0 ≤ P x y := fun x y => le_trans hκ.le (hP_lb x y)
  have hmarkov_psd : ∀ L : ℕ, (markovMat d L π P).PosSemidef := fun L => by
    cases L with
    | zero => exact Matrix.PosSemidef.one
    | succ L =>
        rw [markovMat, Matrix.posSemidef_diagonal_iff]
        intro x; rw [Complex.nonneg_iff]
        exact ⟨mul_nonneg (hπ_nn _) (Finset.prod_nonneg fun _ _ => hP_nn _ _), rfl⟩
  have hκ_inv_ge1 : 1 ≤ κ⁻¹ := one_le_inv₀ hκ |>.mpr hκ1
  -- Tight induction for `k + 1` blocks (`k` cuts): `reindex (kronListMat (k+1) M^{(n₀+1)}) ≤ (κ⁻¹)^k • M^{((k+1)*(n₀+1))}`!
  have hblk_tight : ∀ k : ℕ,
      reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
        (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P)) ≤
      (((κ⁻¹) ^ k : ℝ) : ℂ) • markovMat d ((k + 1) * (n₀ + 1)) π P := by
    intro k; induction k with
    | zero =>
        have h1 : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) 1]))
            (kronListMat 1 (fun _ => markovMat d (n₀ + 1) π P)) =
            reindexMat (finCongr (congrArg (d ^ ·) (one_mul (n₀ + 1)).symm)) (markovMat d (n₀ + 1) π P) := by
          ext i j
          simp only [kronListMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
            kronMat, Matrix.of_apply, Matrix.one_apply, finPowSuccEquiv, finCongr,
            finProdFinEquiv_symm_apply, Equiv.coe_fn_symm_mk,
            Fin.divNat, Fin.modNat, pow_zero, Nat.div_one, Nat.mod_one, ↓reduceIte, mul_one]
          congr 1 <;> (apply Fin.ext; simp)
        rw [h1, reindexMat_finCongr_markovMat (one_mul (n₀ + 1)).symm, pow_zero, Complex.ofReal_one, one_smul]
        exact le_rfl
    | succ k ih =>
        have hk_pos : 0 < (k + 1) * (n₀ + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n₀)
        have hstep_eq : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 2)]))
            (kronListMat (k + 2) (fun _ => markovMat d (n₀ + 1) π P)) =
            reindexMat (finCongr (congrArg (d ^ ·) (show n₀ + 1 + (k + 1) * (n₀ + 1) = (k + 2) * (n₀ + 1) by ring)))
              (reindexMat (finPowAddEquiv d (n₀ + 1) ((k + 1) * (n₀ + 1)))
                (kronMat (markovMat d (n₀ + 1) π P)
                  (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
                    (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))))) := by
          ext i j
          conv_lhs => rw [kronListMat]
          simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
            kronMat, Matrix.of_apply, finPowAddEquiv, finPowSuccEquiv, finCongr,
            finProdFinEquiv_symm_apply, Equiv.coe_fn_symm_mk, Fin.divNat, Fin.modNat]
          have hpow : (d ^ (n₀ + 1)) ^ (k + 1) = d ^ ((k + 1) * (n₀ + 1)) := by rw [← pow_mul, mul_comm]
          congr 1
          · congr 1 <;> (apply Fin.ext; simp [hpow])
          · congr 1 <;> (apply Fin.ext; simp [hpow])
        rw [hstep_eq]
        have hkron_le : kronMat (markovMat d (n₀ + 1) π P)
            (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
              (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) ≤
            (((κ⁻¹) ^ k : ℝ) : ℂ) • kronMat (markovMat d (n₀ + 1) π P) (markovMat d ((k + 1) * (n₀ + 1)) π P) := by
          rw [Matrix.le_iff]
          have hdiff : (((κ⁻¹) ^ k : ℝ) : ℂ) • kronMat (markovMat d (n₀ + 1) π P) (markovMat d ((k + 1) * (n₀ + 1)) π P) -
              kronMat (markovMat d (n₀ + 1) π P)
                (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
                  (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) =
              kronMat (markovMat d (n₀ + 1) π P)
                ((((κ⁻¹) ^ k : ℝ) : ℂ) • markovMat d ((k + 1) * (n₀ + 1)) π P -
                  reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
                    (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) := by
            ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, kronMat, Matrix.of_apply, smul_eq_mul]; ring
          rw [hdiff]
          exact kronMat_posSemidef (hmarkov_psd _) (Matrix.le_iff.mp ih)
        have hre1 : reindexMat (finPowAddEquiv d (n₀ + 1) ((k + 1) * (n₀ + 1)))
            (kronMat (markovMat d (n₀ + 1) π P)
              (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
                (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P)))) ≤
            (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) • markovMat d (n₀ + 1 + (k + 1) * (n₀ + 1)) π P := by
          calc _ ≤ (((κ⁻¹) ^ k : ℝ) : ℂ) • reindexMat (finPowAddEquiv d (n₀ + 1) ((k + 1) * (n₀ + 1)))
                  (kronMat (markovMat d (n₀ + 1) π P) (markovMat d ((k + 1) * (n₀ + 1)) π P)) := by
                    rw [Matrix.le_iff, ← reindexMat_smul, ← reindexMat_sub]
                    exact reindexMat_posSemidef _ (Matrix.le_iff.mp hkron_le)
            _ ≤ (((κ⁻¹) ^ k : ℝ) : ℂ) • (((κ⁻¹ : ℝ) : ℂ) • markovMat d (n₀ + 1 + (k + 1) * (n₀ + 1)) π P) := by
                    rw [Matrix.le_iff, ← smul_sub]
                    exact posSemidef_smul_real (Matrix.le_iff.mp
                      (markovMat_cut_bound (Nat.succ_pos n₀) hk_pos hπ_nn hπ_le1 hP_lb hκ))
                      (pow_nonneg (inv_nonneg.mpr hκ.le) k)
            _ = (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) • markovMat d (n₀ + 1 + (k + 1) * (n₀ + 1)) π P := by
                    rw [smul_smul, ← Complex.ofReal_mul, ← pow_succ]
        calc _ ≤ (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) •
                reindexMat (finCongr (congrArg (d ^ ·) (show n₀ + 1 + (k + 1) * (n₀ + 1) = (k + 2) * (n₀ + 1) by ring)))
                  (markovMat d (n₀ + 1 + (k + 1) * (n₀ + 1)) π P) := by
              rw [Matrix.le_iff, ← reindexMat_smul, ← reindexMat_sub]
              exact reindexMat_posSemidef _ (Matrix.le_iff.mp hre1)
          _ = (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) • markovMat d ((k + 2) * (n₀ + 1)) π P := by
              rw [reindexMat_finCongr_markovMat (show n₀ + 1 + (k + 1) * (n₀ + 1) = (k + 2) * (n₀ + 1) by ring)]
  -- Now combine `m = (N + 1) / (n₀ + 1)` blocks with remainder `r₀ = (N + 1) % (n₀ + 1)`!
  refine dMax_le_of_le ?_
  have hexp_eq : Real.exp ((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * Real.log κ⁻¹) = (κ⁻¹) ^ ((N + 1) / (n₀ + 1)) := by
    rw [mul_comm, ← Real.rpow_def_of_pos (inv_pos.mpr hκ), Real.rpow_natCast]
  rw [hexp_eq]
  have hmain : ∀ (m r₀ : ℕ) (hmr : m * (n₀ + 1) + r₀ = N + 1),
      reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) m, ← pow_add, hmr]))
        (kronMat (kronListMat m (fun _ => markovMat d (n₀ + 1) π P)) (markovMat d r₀ π P)) ≤
      (((κ⁻¹) ^ m : ℝ) : ℂ) • markovMat d (N + 1) π P := by
    intro m r₀ hmr
    by_cases hm0 : m = 0
    · have hr_eq : r₀ = N + 1 := by rw [hm0, zero_mul, zero_add] at hmr; exact hmr
      have hL_eq : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) m, ← pow_add, hmr]))
          (kronMat (kronListMat m (fun _ => markovMat d (n₀ + 1) π P)) (markovMat d r₀ π P)) =
          reindexMat (finCongr (congrArg (d ^ ·) hr_eq)) (markovMat d r₀ π P) :=
        reindexMat_kronMat_kronListMat_zero_eq hm0 _ (congrArg (d ^ ·) hr_eq) _ _
      rw [hL_eq, reindexMat_finCongr_markovMat hr_eq, hm0, pow_zero, Complex.ofReal_one, one_smul]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have htight := hblk_tight k
      by_cases hr0 : r₀ = 0
      · have hm_eq : (k + 1) * (n₀ + 1) = N + 1 := by rw [hr0, add_zero] at hmr; exact hmr
        have hL_eq : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1), ← pow_add, hmr]))
            (kronMat (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P)) (markovMat d r₀ π P)) =
            reindexMat (finCongr (congrArg (d ^ ·) hm_eq))
              (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
                (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) := by
          have hr0_1 : markovMat d r₀ π P = reindexMat (finCongr (congrArg (d ^ ·) hr0.symm)) (markovMat d 0 π P) :=
            (reindexMat_finCongr_markovMat hr0.symm π P).symm
          rw [hr0_1]
          ext i j
          simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
            finCongr, Equiv.coe_fn_symm_mk, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
            markovMat, Matrix.one_apply]
          split_ifs with hcond
          · rw [mul_one]; congr 1 <;> (apply Fin.ext; simp [hr0, pow_zero])
          · exfalso; apply hcond; apply Fin.ext; simp [hr0, pow_zero]
        rw [hL_eq]
        have hpow_le : (κ⁻¹) ^ k ≤ (κ⁻¹) ^ (k + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (inv_nonneg.mpr hκ.le) k) hκ_inv_ge1
        calc _ ≤ (((κ⁻¹) ^ k : ℝ) : ℂ) • reindexMat (finCongr (congrArg (d ^ ·) hm_eq))
                (markovMat d ((k + 1) * (n₀ + 1)) π P) := by
              rw [Matrix.le_iff, ← reindexMat_smul, ← reindexMat_sub]
              exact reindexMat_posSemidef _ (Matrix.le_iff.mp htight)
          _ = (((κ⁻¹) ^ k : ℝ) : ℂ) • markovMat d (N + 1) π P := by
              rw [reindexMat_finCongr_markovMat hm_eq]
          _ ≤ (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) • markovMat d (N + 1) π P := by
              rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
              exact posSemidef_smul_real (hmarkov_psd (N + 1)) (sub_nonneg.mpr hpow_le)
      · have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero hr0
        have hm_pos : 0 < (k + 1) * (n₀ + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n₀)
        have hstep_eq : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1), ← pow_add, hmr]))
            (kronMat (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P)) (markovMat d r₀ π P)) =
            reindexMat (finCongr (congrArg (d ^ ·) hmr))
              (reindexMat (finPowAddEquiv d ((k + 1) * (n₀ + 1)) r₀)
                (kronMat (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
                  (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) (markovMat d r₀ π P))) := by
          ext i j
          simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
            finPowAddEquiv, finCongr, finProdFinEquiv_symm_apply, Equiv.coe_fn_symm_mk,
            Fin.divNat, Fin.modNat]
          congr 1 <;> congr 1 <;> (apply Fin.ext; simp)
        rw [hstep_eq]
        have hkron_le : kronMat (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
            (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) (markovMat d r₀ π P) ≤
            (((κ⁻¹) ^ k : ℝ) : ℂ) • kronMat (markovMat d ((k + 1) * (n₀ + 1)) π P) (markovMat d r₀ π P) := by
          rw [Matrix.le_iff]
          have hdiff : (((κ⁻¹) ^ k : ℝ) : ℂ) • kronMat (markovMat d ((k + 1) * (n₀ + 1)) π P) (markovMat d r₀ π P) -
              kronMat (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
                (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) (markovMat d r₀ π P) =
              kronMat ((((κ⁻¹) ^ k : ℝ) : ℂ) • markovMat d ((k + 1) * (n₀ + 1)) π P -
                reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
                  (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) (markovMat d r₀ π P) := by
            ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, kronMat, Matrix.of_apply, smul_eq_mul]; ring
          rw [hdiff]
          exact kronMat_posSemidef (Matrix.le_iff.mp htight) (hmarkov_psd r₀)
        have hre1 : reindexMat (finPowAddEquiv d ((k + 1) * (n₀ + 1)) r₀)
            (kronMat (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) (k + 1)]))
              (kronListMat (k + 1) (fun _ => markovMat d (n₀ + 1) π P))) (markovMat d r₀ π P)) ≤
            (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) • markovMat d ((k + 1) * (n₀ + 1) + r₀) π P := by
          calc _ ≤ (((κ⁻¹) ^ k : ℝ) : ℂ) • reindexMat (finPowAddEquiv d ((k + 1) * (n₀ + 1)) r₀)
                  (kronMat (markovMat d ((k + 1) * (n₀ + 1)) π P) (markovMat d r₀ π P)) := by
                    rw [Matrix.le_iff, ← reindexMat_smul, ← reindexMat_sub]
                    exact reindexMat_posSemidef _ (Matrix.le_iff.mp hkron_le)
            _ ≤ (((κ⁻¹) ^ k : ℝ) : ℂ) • (((κ⁻¹ : ℝ) : ℂ) • markovMat d ((k + 1) * (n₀ + 1) + r₀) π P) := by
                    rw [Matrix.le_iff, ← smul_sub]
                    exact posSemidef_smul_real (Matrix.le_iff.mp
                      (markovMat_cut_bound hm_pos hr0_pos hπ_nn hπ_le1 hP_lb hκ))
                      (pow_nonneg (inv_nonneg.mpr hκ.le) k)
            _ = (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) • markovMat d ((k + 1) * (n₀ + 1) + r₀) π P := by
                    rw [smul_smul, ← Complex.ofReal_mul, ← pow_succ]
        calc _ ≤ (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) • reindexMat (finCongr (congrArg (d ^ ·) hmr)) (markovMat d ((k + 1) * (n₀ + 1) + r₀) π P) := by
              rw [Matrix.le_iff, ← reindexMat_smul, ← reindexMat_sub]
              exact reindexMat_posSemidef _ (Matrix.le_iff.mp hre1)
          _ = (((κ⁻¹) ^ (k + 1) : ℝ) : ℂ) • markovMat d (N + 1) π P := by rw [reindexMat_finCongr_markovMat hmr]
  exact hmain ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1)) (div_mul_add_mod_eq (N + 1) (n₀ + 1))

/-- **Theorem 5, Part 1 (end-to-end Markov convex hull):**
For any tensor-stable composite Markov null `A_N = convexHull ℝ { markovMat d (N + 1) π P | (π, P) ∈ Θ }`
whose transition kernels satisfy `∀ x y, κ ≤ P x y` (`0 < κ ≤ 1`), we have `Δ_sep(A) ≤ 0` and exact
all-rate strong converse equality `lowerExp s r = upperExp s r = hoeffdingAntiDiv d_fn r` for all `r ∈ ℝ`. -/
theorem theorem5_part1_markov_end_to_end {d : ℕ} {c₀ κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (Θ : Set ((Fin d → ℝ) × (Fin d → Fin d → ℝ)))
    (hΘ : ∀ p ∈ Θ, (∀ y, 0 ≤ p.1 y) ∧ (∀ y, p.1 y ≤ 1) ∧ (∀ x y, κ ≤ p.2 x y))
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hA_eq : ∀ N : ℕ, (H N).A = convexHull ℝ { markovMat d (N + 1) p.1 p.2 | p ∈ Θ })
    (hA_ts : ∀ m n : ℕ, ∀ ρ₁ ∈ (H m).A, ∀ ρ₂ ∈ (H n).A,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ρ₁ ρ₂) ∈ (H (m + n + 1)).A)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α))) :
    deltaSep (fun N => (H N).A) (fun N => (H N).hA_ne) (fun N => (H N).hA_sub)
      (fun N => (H N).hA_conv) (fun N => (H N).hA_comp) ≤ 0 ∧
    ∀ r : ℝ,
      lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
      upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r := by
  refine deltaSep_zero_of_per_cut_bound H hA_ts hB_primal hB_polar d_fn hd 0 (Real.log κ⁻¹)
    (Real.log_nonneg (one_le_inv₀ hκ |>.mpr hκ1)) ?_
  intro n₀ _ N ρ hρ
  rw [hA_eq N] at hρ
  let C := selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
    (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N
  let K := convexHull ℝ (⋃ j : Fin 1,
    blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1)) (div_mul_add_mod_eq (N + 1) (n₀ + 1))
      (C.K_blk j) (C.K_rem j))
  have hK_herm : ∀ τ ∈ K, τ.IsHermitian := fun τ hτ => by
    have hsub : K ⊆ DensitySet (d ^ (N + 1)) := by
      refine convexHull_min ?_ (convex_densitySet_local _)
      rintro M ⟨_, ⟨j, rfl⟩, τ_seq, τ_rem, hseq, hrem, rfl⟩
      refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef
        (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hseq i)).1) (C.hrem_sub j hrem).1), ?_⟩
      rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j hrem).2, mul_one]
      exact kronListMat_trace_one _ _ fun i => (C.hblk_sub j (hseq i)).2
    exact (hsub hτ).1.isHermitian
  refine dMax_convexHull_of_generators ?_ hK_herm (convex_convexHull ℝ _) ?_ ρ hρ
  · rintro _ ⟨p, hp, rfl⟩
    exact ((H N).hA_sub (by rw [hA_eq N]; exact subset_convexHull ℝ _ ⟨p, hp, rfl⟩)).1
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hπ_nn, hπ_le1, hP_lb⟩ := hΘ p hp
    let τ := reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1) ((N + 1) / (n₀ + 1)), ← pow_add,
      div_mul_add_mod_eq (N + 1) (n₀ + 1)]))
      (kronMat (kronListMat ((N + 1) / (n₀ + 1)) (fun _ => markovMat d (n₀ + 1) p.1 p.2))
        (markovMat d ((N + 1) % (n₀ + 1)) p.1 p.2))
    refine ⟨τ, subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨0, ?_⟩),
      markovMat_multicut_bound hπ_nn hπ_le1 hP_lb hκ hκ1⟩
    refine ⟨fun _ => markovMat d (n₀ + 1) p.1 p.2, markovMat d ((N + 1) % (n₀ + 1)) p.1 p.2, ?_, ?_, rfl⟩
    · intro _; dsimp only [C, selfBlockCover]; rw [hA_eq n₀]; exact subset_convexHull ℝ _ ⟨p, hp, rfl⟩
    · dsimp only [C, selfBlockCover]
      split_ifs with h0
      · rw [Set.mem_singleton_iff]
        exact (reindexMat_finCongr_markovMat h0.symm p.1 p.2).symm
      · refine ⟨markovMat d ((N + 1) % (n₀ + 1) - 1 + 1) p.1 p.2, ?_, ?_⟩
        · rw [hA_eq _]; exact subset_convexHull ℝ _ ⟨p, hp, rfl⟩
        · exact reindexMat_finCongr_markovMat (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)) p.1 p.2

/-- **Theorem 5, Part 2 (end-to-end commuting 1D Gibbs convex hull):**
For any tensor-stable convex hull `A_N = convexHull ℝ { gibbsState β (H_fam N θ) | θ ∈ Θ }` of
commuting 1D Gibbs states where each generator `H_fam N θ` decomposes at block size `n₀ ≥ R` into a
commuting block-decoupled Hamiltonian `H_dec` (whose Gibbs state lies in `blockProdSet`) plus a
commuting boundary perturbation `V` with `opNormLe V (m * v_cut)`, we have `Δ_sep(A) ≤ 0` and exact
all-rate strong converse equality `lowerExp s r = upperExp s r = hoeffdingAntiDiv d_fn r` for all `r ∈ ℝ`. -/
theorem theorem5_part2_commuting_gibbs_end_to_end {d R : ℕ} (hd_pos : 0 < d) {c₀ β v_cut : ℝ}
    (hβ : 0 ≤ β) (hv : 0 ≤ v_cut)
    {Θ : Type*} (H_fam : (N : ℕ) → Θ → Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ)
    (hH_herm : ∀ N θ, (H_fam N θ).IsHermitian)
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hA_eq : ∀ N : ℕ, (H N).A = convexHull ℝ { gibbsState β (H_fam N θ) | θ : Θ })
    (hA_ts : ∀ m n : ℕ, ∀ ρ₁ ∈ (H m).A, ∀ ρ₂ ∈ (H n).A,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ρ₁ ρ₂) ∈ (H (m + n + 1)).A)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (hdec : ∀ n₀ ≥ R, ∀ N : ℕ, ∀ θ : Θ,
      ∃ H_dec : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ,
        H_dec.IsHermitian ∧
        Commute H_dec (H_fam N θ - H_dec) ∧
        opNormLe (H_fam N θ - H_dec) ((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * v_cut) ∧
        gibbsState β H_dec ∈ blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1))
          (div_mul_add_mod_eq (N + 1) (n₀ + 1))
          ((selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
            (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N).K_blk 0)
          ((selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
            (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N).K_rem 0)) :
    deltaSep (fun N => (H N).A) (fun N => (H N).hA_ne) (fun N => (H N).hA_sub)
      (fun N => (H N).hA_conv) (fun N => (H N).hA_comp) ≤ 0 ∧
    ∀ r : ℝ,
      lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
      upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r := by
  refine deltaSep_zero_of_per_cut_bound H hA_ts hB_primal hB_polar d_fn hd R (2 * β * v_cut) (by positivity) ?_
  intro n₀ hn₀ N ρ hρ
  rw [hA_eq N] at hρ
  let C := selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
    (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N
  let K := convexHull ℝ (⋃ j : Fin 1,
    blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1)) (div_mul_add_mod_eq (N + 1) (n₀ + 1))
      (C.K_blk j) (C.K_rem j))
  have hK_herm : ∀ τ ∈ K, τ.IsHermitian := fun τ hτ => by
    have hsub : K ⊆ DensitySet (d ^ (N + 1)) := by
      refine convexHull_min ?_ (convex_densitySet_local _)
      rintro M ⟨_, ⟨j, rfl⟩, τ_seq, τ_rem, hseq, hrem, rfl⟩
      refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef
        (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hseq i)).1) (C.hrem_sub j hrem).1), ?_⟩
      rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j hrem).2, mul_one]
      exact kronListMat_trace_one _ _ fun i => (C.hblk_sub j (hseq i)).2
    exact (hsub hτ).1.isHermitian
  refine dMax_convexHull_of_generators ?_ hK_herm (convex_convexHull ℝ _) ?_ ρ hρ
  · rintro _ ⟨θ, rfl⟩
    exact (gibbsState_mem_densitySet (pow_pos hd_pos _) β (hH_herm N θ)).1
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨H_dec, hHdec_herm, hcomm, hv_bd, hmem⟩ := hdec n₀ hn₀ N θ
    refine ⟨gibbsState β H_dec, subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨0, hmem⟩), ?_⟩
    have hcut := theorem5_part2_commuting_gibbs_cut (pow_pos hd_pos _) hβ hHdec_herm
      ((hH_herm N θ).sub hHdec_herm) hcomm hv_bd
    have hsum : H_dec + (H_fam N θ - H_dec) = H_fam N θ := add_sub_cancel _ _
    rw [hsum] at hcut
    exact le_trans hcut (EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl))

/-- **1D Finite-Range Local Hamiltonian Structure (`H = ∑_{diam(e) < R} h_e`):**
Encodes a 1D chain of `n` sites with interaction range `R ≥ 2`, Hermitian local terms `term e`
supported on nonempty sets `supp e ⊆ Fin n` of diameter `< R`, disjoint-support commutation,
and uniform site-degree norm bound `∑_{e ∋ i} ‖term e‖ ≤ J_tilde`. -/
structure LocalHamiltonian1D (D n R : ℕ) (J_tilde : ℝ) where
  Idx : Type
  [fintypeIdx : Fintype Idx]
  [decEqIdx : DecidableEq Idx]
  supp : Idx → Finset (Fin n)
  term : Idx → Matrix (Fin D) (Fin D) ℂ
  hsupp_ne : ∀ e, (supp e).Nonempty
  hdiam : ∀ e, ∀ i ∈ supp e, ∀ j ∈ supp e, i.val ≤ j.val + (R - 1)
  hterm_herm : ∀ e, (term e).IsHermitian
  hcomm_disj : ∀ e₁ e₂, Disjoint (supp e₁) (supp e₂) → Commute (term e₁) (term e₂)
  hsite_bound : ∀ i : Fin n, ∑ e ∈ Finset.univ.filter (fun e => i ∈ supp e), ‖term e‖ ≤ J_tilde

attribute [instance] LocalHamiltonian1D.fintypeIdx LocalHamiltonian1D.decEqIdx

/-- Partial Hamiltonian restricted to a subset `E` of interaction terms. -/
def LocalHamiltonian1D.sumTerms {D n R : ℕ} {J_tilde : ℝ} (H : LocalHamiltonian1D D n R J_tilde)
    (E : Finset H.Idx) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ e ∈ E, H.term e

lemma LocalHamiltonian1D.sumTerms_isHermitian {D n R : ℕ} {J_tilde : ℝ}
    (H : LocalHamiltonian1D D n R J_tilde) (E : Finset H.Idx) :
    (H.sumTerms E).IsHermitian := by
  unfold LocalHamiltonian1D.sumTerms
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ => (H.hterm_herm e).eq

lemma LocalHamiltonian1D.card_supp_le {D n R : ℕ} {J_tilde : ℝ}
    (H : LocalHamiltonian1D D n R J_tilde) (hR : 1 ≤ R) (e : H.Idx) :
    (H.supp e).card ≤ R := by
  let i₀ : Fin n := (H.supp e).min' (H.hsupp_ne e)
  have hi₀_mem : i₀ ∈ H.supp e := Finset.min'_mem _ _
  have hsub : (H.supp e).image Fin.val ⊆ Finset.Icc i₀.val (i₀.val + (R - 1)) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ j hj, H.hdiam e j hj i₀ hi₀_mem⟩
  calc (H.supp e).card = ((H.supp e).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Icc i₀.val (i₀.val + (R - 1))).card := Finset.card_le_card hsub
    _ = R := by rw [Nat.card_Icc]; omega

/-- **Derivation of `had_bd` from 1D finite-range local support growth (`Theorem 5, Part 3(ii)`):**
For any 1D finite-range local Hamiltonian `H` of range `R ≥ 2` and site-degree bound `J_tilde ≥ 0`,
any uncoupled subset `E₀` and cut subset `E_cut` with `∑_{e ∈ E_cut} ‖H.term e‖ ≤ C_R * J`,
the iterated commutators `adPow (H.sumTerms E₀) k (H.sumTerms E_cut)` satisfy the exact factorial
growth bound required by `theorem5_part3_ii_bch_bound`! -/
theorem localHamiltonian1D_adPow_bound {D n R : ℕ} (hR : 2 ≤ R) {J_tilde J C_R : ℝ}
    (hJt : 0 ≤ J_tilde) (hJ : 0 ≤ J) (hCR : 0 ≤ C_R)
    (H : LocalHamiltonian1D D n R J_tilde) (E₀ E_cut : Finset H.Idx)
    (hcut_norm : ∑ e ∈ E_cut, ‖H.term e‖ ≤ C_R * J) (k : ℕ) :
    opNormLe (adPow (H.sumTerms E₀) k (H.sumTerms E_cut))
      (C_R * J * (k.factorial : ℝ) * (((k + 2).choose k : ℕ) : ℝ) * (2 * J_tilde * ((R : ℝ) - 1)) ^ k) := by
  have hR1_pos : (0 : ℝ) ≤ (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  rw [opNormLe_iff_norm_le _ (by positivity)]
  -- Maintain a finite decomposition `adPow H₀ k V = ∑ l ∈ I, X l` indexed by `List H.Idx`
  -- with `|(S l)| ≤ R + k * (R - 1)` and `∑ l ∈ I, ‖X l‖ ≤ C_R * J * (2 J_tilde)^k * ∏_{j<k} (R + j (R - 1))`!
  have hind : ∀ m : ℕ, ∃ (I : Finset (List H.Idx)) (X : List H.Idx → Matrix (Fin D) (Fin D) ℂ)
      (S : List H.Idx → Finset (Fin n)),
      adPow (H.sumTerms E₀) m (H.sumTerms E_cut) = ∑ l ∈ I, X l ∧
      (∀ l ∈ I, (S l).card ≤ R + m * (R - 1)) ∧
      (∀ l ∈ I, ∀ e : H.Idx, Disjoint (H.supp e) (S l) → Commute (H.term e) (X l)) ∧
      ∑ l ∈ I, ‖X l‖ ≤ C_R * J * (2 * J_tilde) ^ m * ∏ j ∈ Finset.range m, ((R + j * (R - 1) : ℕ) : ℝ) := by
    intro m; induction m with
    | zero =>
        refine ⟨E_cut.image (fun e => [e]),
          fun l => match l with | [e] => H.term e | _ => 0,
          fun l => match l with | [e] => H.supp e | _ => ∅,
          ?_, ?_, ?_, ?_⟩
        · simp only [adPow, LocalHamiltonian1D.sumTerms]
          rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
        · intro l hl
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl
          simpa using H.card_supp_le (by omega) e
        · intro l hl e hdisj
          obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hl
          exact H.hcomm_disj e e' hdisj
        · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
          simpa using hcut_norm
    | succ m ih =>
        obtain ⟨I, X, S, hsum, hcard, hcomm, hnorm⟩ := ih
        let act : List H.Idx → Finset H.Idx := fun l => E₀.filter (fun e => ¬ Disjoint (H.supp e) (S l))
        let I' : Finset (List H.Idx) := I.biUnion (fun l => (act l).image (fun e => e :: l))
        let X' : List H.Idx → Matrix (Fin D) (Fin D) ℂ := fun l =>
          match l with
          | e :: t => H.term e * X t - X t * H.term e
          | [] => 0
        let S' : List H.Idx → Finset (Fin n) := fun l =>
          match l with
          | e :: t => H.supp e ∪ S t
          | [] => ∅
        have hdisj_bi : Set.PairwiseDisjoint (I : Set (List H.Idx)) (fun l => (act l).image (fun e => e :: l)) := by
          intro l₁ _ l₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp hx₂
          exact hne (List.cons.inj heq).2.symm
        have hinj_cons : ∀ l : List H.Idx, Set.InjOn (fun e : H.Idx => e :: l) (act l) :=
          fun _ _ _ _ _ h => (List.cons.inj h).1
        refine ⟨I', X', S', ?_, ?_, ?_, ?_⟩
        · rw [adPow, hsum]
          simp only [LocalHamiltonian1D.sumTerms, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm (s := E₀) (t := I), ← Finset.sum_sub_distrib, Finset.sum_biUnion hdisj_bi]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.sum_image (hinj_cons l), ← Finset.sum_sub_distrib]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not E₀ (fun e => ¬ Disjoint (H.supp e) (S l))]
          have hzero : ∑ e ∈ E₀.filter (fun e => ¬ ¬ Disjoint (H.supp e) (S l)), (H.term e * X l - X l * H.term e) = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            have hd : Disjoint (H.supp e) (S l) := not_not.mp (Finset.mem_filter.mp he).2
            exact sub_eq_zero.mpr (hcomm l hl e hd).eq
          rw [hzero, add_zero]
        · intro l' hl'
          obtain ⟨l, hl, hl_img⟩ := Finset.mem_biUnion.mp hl'
          obtain ⟨e, he_act, rfl⟩ := Finset.mem_image.mp hl_img
          have hndisj : ¬ Disjoint (H.supp e) (S l) := (Finset.mem_filter.mp he_act).2
          have hinter_pos : 1 ≤ (H.supp e ∩ S l).card := by
            rw [Finset.not_disjoint_iff] at hndisj
            obtain ⟨i, hi1, hi2⟩ := hndisj
            exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hi1, hi2⟩⟩
          have hunion := Finset.card_union_add_card_inter (H.supp e) (S l)
          have hce := H.card_supp_le (by omega) e
          have hcl := hcard l hl
          dsimp only [S']
          rw [add_mul, one_mul]; omega
        · intro l' hl' e' hdisj'
          obtain ⟨l, hl, hl_img⟩ := Finset.mem_biUnion.mp hl'
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hl_img
          dsimp only [S'] at hdisj'
          have hd1 : Disjoint (H.supp e') (H.supp e) := Finset.disjoint_of_subset_right Finset.subset_union_left hdisj'
          have hd2 : Disjoint (H.supp e') (S l) := Finset.disjoint_of_subset_right Finset.subset_union_right hdisj'
          have hc1 := H.hcomm_disj e' e hd1
          have hc2 := hcomm l hl e' hd2
          dsimp only [X']
          exact (hc1.mul_right hc2).sub_right (hc2.mul_right hc1)
        · rw [Finset.sum_biUnion hdisj_bi]
          have hstep_l : ∀ l ∈ I, ∑ x ∈ (act l).image (fun e => e :: l), ‖X' x‖ ≤
              (2 * J_tilde * ((R + m * (R - 1) : ℕ) : ℝ)) * ‖X l‖ := fun l hl => by
            rw [Finset.sum_image (hinj_cons l)]
            have htri : ∑ e ∈ act l, ‖H.term e * X l - X l * H.term e‖ ≤
                (∑ e ∈ act l, ‖H.term e‖) * (2 * ‖X l‖) := by
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun e _ => ?_
              have h1 := norm_sub_le (H.term e * X l) (X l * H.term e)
              have h2 := norm_mul_le (H.term e) (X l)
              have h3 := norm_mul_le (X l) (H.term e)
              linarith
            have hsub_bi : act l ⊆ (S l).biUnion (fun i => Finset.univ.filter (fun e => i ∈ H.supp e)) := by
              intro e he
              have hndisj : ¬ Disjoint (H.supp e) (S l) := (Finset.mem_filter.mp he).2
              rw [Finset.not_disjoint_iff] at hndisj
              obtain ⟨i, hi1, hi2⟩ := hndisj
              exact Finset.mem_biUnion.mpr ⟨i, hi2, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hi1⟩⟩
            have hbi_le : ∀ T : Finset (Fin n),
                ∑ e ∈ T.biUnion (fun i => Finset.univ.filter (fun e => i ∈ H.supp e)), ‖H.term e‖ ≤
                ∑ i ∈ T, ∑ e ∈ Finset.univ.filter (fun e => i ∈ H.supp e), ‖H.term e‖ := fun T => by
              classical
              refine Finset.induction_on T (by simp) fun a s ha ih => ?_
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu : ∑ e ∈ (Finset.univ.filter fun e => a ∈ H.supp e) ∪
                  s.biUnion (fun i => Finset.univ.filter fun e => i ∈ H.supp e), ‖H.term e‖ ≤
                  ∑ e ∈ Finset.univ.filter (fun e => a ∈ H.supp e), ‖H.term e‖ +
                  ∑ e ∈ s.biUnion (fun i => Finset.univ.filter fun e => i ∈ H.supp e), ‖H.term e‖ := by
                have h := Finset.sum_union_inter (s₁ := Finset.univ.filter fun e => a ∈ H.supp e)
                  (s₂ := s.biUnion (fun i => Finset.univ.filter fun e => i ∈ H.supp e)) (f := fun e => ‖H.term e‖)
                have hnn : 0 ≤ ∑ e ∈ (Finset.univ.filter fun e => a ∈ H.supp e) ∩
                    s.biUnion (fun i => Finset.univ.filter fun e => i ∈ H.supp e), ‖H.term e‖ :=
                  Finset.sum_nonneg fun _ _ => norm_nonneg _
                linarith
              exact le_trans hu (add_le_add le_rfl ih)
            have hsum_e : ∑ e ∈ act l, ‖H.term e‖ ≤ ((R + m * (R - 1) : ℕ) : ℝ) * J_tilde := by
              calc ∑ e ∈ act l, ‖H.term e‖
                  ≤ ∑ e ∈ (S l).biUnion (fun i => Finset.univ.filter (fun e => i ∈ H.supp e)), ‖H.term e‖ :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub_bi (fun _ _ _ => norm_nonneg _)
                _ ≤ ∑ i ∈ S l, ∑ e ∈ Finset.univ.filter (fun e => i ∈ H.supp e), ‖H.term e‖ := hbi_le (S l)
                _ ≤ ∑ _i ∈ S l, J_tilde := Finset.sum_le_sum fun i _ => H.hsite_bound i
                _ = ((S l).card : ℝ) * J_tilde := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((R + m * (R - 1) : ℕ) : ℝ) * J_tilde :=
                      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard l hl)) hJt
            calc ∑ e ∈ act l, ‖X' (e :: l)‖
                ≤ (∑ e ∈ act l, ‖H.term e‖) * (2 * ‖X l‖) := htri
              _ ≤ (((R + m * (R - 1) : ℕ) : ℝ) * J_tilde) * (2 * ‖X l‖) :=
                    mul_le_mul_of_nonneg_right hsum_e (by positivity)
              _ = (2 * J_tilde * ((R + m * (R - 1) : ℕ) : ℝ)) * ‖X l‖ := by ring
          calc ∑ l ∈ I, ∑ x ∈ (act l).image (fun e => e :: l), ‖X' x‖
              ≤ ∑ l ∈ I, (2 * J_tilde * ((R + m * (R - 1) : ℕ) : ℝ)) * ‖X l‖ :=
                  Finset.sum_le_sum hstep_l
            _ = (2 * J_tilde * ((R + m * (R - 1) : ℕ) : ℝ)) * ∑ l ∈ I, ‖X l‖ := (Finset.mul_sum _ _ _).symm
            _ ≤ (2 * J_tilde * ((R + m * (R - 1) : ℕ) : ℝ)) *
                  (C_R * J * (2 * J_tilde) ^ m * ∏ j ∈ Finset.range m, ((R + j * (R - 1) : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hnorm (by positivity)
            _ = C_R * J * (2 * J_tilde) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), ((R + j * (R - 1) : ℕ) : ℝ) := by
                  rw [pow_succ, Finset.prod_range_succ]; ring
  obtain ⟨I, X, _, hsum, _, _, hnorm⟩ := hind k
  have hnorm_le : ‖adPow (H.sumTerms E₀) k (H.sumTerms E_cut)‖ ≤
      C_R * J * (2 * J_tilde) ^ k * ∏ j ∈ Finset.range k, ((R + (j + 1) * (R - 1) : ℕ) : ℝ) := by
    rw [hsum]
    calc ‖∑ l ∈ I, X l‖ ≤ ∑ l ∈ I, ‖X l‖ := norm_sum_le I X
      _ ≤ C_R * J * (2 * J_tilde) ^ k * ∏ j ∈ Finset.range k, ((R + j * (R - 1) : ℕ) : ℝ) := hnorm
      _ ≤ C_R * J * (2 * J_tilde) ^ k * ∏ j ∈ Finset.range k, ((R + (j + 1) * (R - 1) : ℕ) : ℝ) := by
            gcongr with j _
            exact Nat.le_succ j
  exact le_trans hnorm_le (bch_combinatorial_bound hR hJt (mul_nonneg hCR hJ) R (by omega) k)

/-- **Theorem 5, Part 3(i)–(ii) (end-to-end high-temperature non-commuting 1D Gibbs convex hull):**
Combines `LocalHamiltonian1D`, `localHamiltonian1D_adPow_bound`, `theorem5_part3_ii_bch_bound`,
`theorem5_part3_i_multicut_chaining`, `dMax_convexHull_of_generators`, and `deltaSep_zero_of_per_cut_bound`
with zero external `had_bd` or per-cut hypotheses: for `0 < β < (J_tilde * (R - 1))⁻¹`, any tensor-stable
convex hull of 1D finite-range Gibbs states satisfies `Δ_sep(A) ≤ 0` and exact all-rate strong converse
equality `lowerExp s r = upperExp s r = hoeffdingAntiDiv d_fn r` for all `r ∈ ℝ`! -/
theorem theorem5_part3_high_temp_gibbs_end_to_end {d R : ℕ} (hd_pos : 0 < d) (hR : 2 ≤ R)
    {c₀ β J_tilde J C_R : ℝ} (hβ : 0 < β) (hJt : 0 < J_tilde) (hJ : 0 < J) (hCR : 0 < C_R)
    (hhigh : β < (J_tilde * ((R : ℝ) - 1))⁻¹)
    {Θ : Type*}
    (H_loc : (N : ℕ) → Θ → LocalHamiltonian1D (d ^ (N + 1)) (N + 1) R J_tilde)
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hA_eq : ∀ N : ℕ, (H N).A = convexHull ℝ { gibbsState β ((H_loc N θ).sumTerms Finset.univ) | θ : Θ })
    (hA_ts : ∀ m n : ℕ, ∀ ρ₁ ∈ (H m).A, ∀ ρ₂ ∈ (H n).A,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ρ₁ ρ₂) ∈ (H (m + n + 1)).A)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (hcuts : ∀ n₀ ≥ R, ∀ N : ℕ, ∀ θ : Θ,
      ∃ (m' : ℕ) (_ : m' ≤ (N + 1) / (n₀ + 1)) (E_step : Fin (m' + 1) → Finset (H_loc N θ).Idx),
        E_step ⟨0, Nat.succ_pos m'⟩ = Finset.univ ∧
        (∀ j : Fin m', E_step ⟨j.val + 1, by omega⟩ ⊆ E_step ⟨j.val, by omega⟩) ∧
        (∀ j : Fin m', ∑ e ∈ E_step ⟨j.val, by omega⟩ \ E_step ⟨j.val + 1, by omega⟩,
          ‖(H_loc N θ).term e‖ ≤ C_R * J) ∧
        gibbsState β ((H_loc N θ).sumTerms (E_step ⟨m', Nat.lt_succ_self m'⟩)) ∈
          blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1))
            (div_mul_add_mod_eq (N + 1) (n₀ + 1))
            ((selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
              (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N).K_blk 0)
            ((selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
              (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N).K_rem 0)) :
    deltaSep (fun N => (H N).A) (fun N => (H N).hA_ne) (fun N => (H N).hA_sub)
      (fun N => (H N).hA_conv) (fun N => (H N).hA_comp) ≤ 0 ∧
    ∀ r : ℝ,
      lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
      upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r := by
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hK1 : 1 ≤ K_BCH β J_tilde J C_R R := by
    unfold K_BCH
    rw [Real.one_le_exp_iff]
    have hprod_pos : 0 < J_tilde * ((R : ℝ) - 1) := mul_pos hJt hR1_pos
    have hlt1 : J_tilde * ((R : ℝ) - 1) * β < 1 := by
      have hmul := mul_lt_mul_of_pos_left hhigh hprod_pos
      rwa [mul_inv_cancel₀ hprod_pos.ne'] at hmul
    have hsq_pos : 0 < (1 - J_tilde * ((R : ℝ) - 1) * β) ^ 2 := sq_pos_of_pos (by linarith)
    have hsq_le1 : (1 - J_tilde * ((R : ℝ) - 1) * β) ^ 2 ≤ 1 := by
      nlinarith [mul_pos hprod_pos hβ]
    have hinv_ge1 : 1 ≤ 1 / (1 - J_tilde * ((R : ℝ) - 1) * β) ^ 2 :=
      (le_div_iff₀ hsq_pos).mpr (by linarith)
    exact mul_nonneg (div_nonneg (mul_nonneg hCR.le hJ.le) (by positivity)) (sub_nonneg.mpr hinv_ge1)
  refine deltaSep_zero_of_per_cut_bound H hA_ts hB_primal hB_polar d_fn hd R
    (2 * Real.log (K_BCH β J_tilde J C_R R) + β * (C_R * J))
    (add_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hK1)) (by positivity)) ?_
  intro n₀ hn₀ N ρ hρ
  rw [hA_eq N] at hρ
  let C := selfBlockCover (fun k => (H k).A) (fun k => (H k).hA_ne) (fun k => (H k).hA_sub)
    (fun k => (H k).hA_conv) (fun k => (H k).hA_comp) n₀ N
  let K := convexHull ℝ (⋃ j : Fin 1,
    blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1)) (div_mul_add_mod_eq (N + 1) (n₀ + 1))
      (C.K_blk j) (C.K_rem j))
  have hK_herm : ∀ τ ∈ K, τ.IsHermitian := fun τ hτ => by
    have hsub : K ⊆ DensitySet (d ^ (N + 1)) := by
      refine convexHull_min ?_ (convex_densitySet_local _)
      rintro M ⟨_, ⟨j, rfl⟩, τ_seq, τ_rem, hseq, hrem, rfl⟩
      refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef
        (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hseq i)).1) (C.hrem_sub j hrem).1), ?_⟩
      rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j hrem).2, mul_one]
      exact kronListMat_trace_one _ _ fun i => (C.hblk_sub j (hseq i)).2
    exact (hsub hτ).1.isHermitian
  refine dMax_convexHull_of_generators ?_ hK_herm (convex_convexHull ℝ _) ?_ ρ hρ
  · rintro _ ⟨θ, rfl⟩
    exact (gibbsState_mem_densitySet (pow_pos hd_pos _) β ((H_loc N θ).sumTerms_isHermitian Finset.univ)).1
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨m', hm', E_step, hE0, hEsub, hEnorm, hmem⟩ := hcuts n₀ hn₀ N θ
    refine ⟨gibbsState β ((H_loc N θ).sumTerms (E_step ⟨m', Nat.lt_succ_self m'⟩)),
      subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨0, hmem⟩), ?_⟩
    have hchain := theorem5_part3_i_multicut_chaining (D := d ^ (N + 1)) (m := (N + 1) / (n₀ + 1))
      (m' := m') (pow_pos hd_pos _) hm' hβ.le hK1 (mul_nonneg hCR.le hJ.le)
      (fun j => (H_loc N θ).sumTerms (E_step j))
      (fun j => (H_loc N θ).sumTerms_isHermitian (E_step j))
      (fun j => by
        have hdiff_eq : (H_loc N θ).sumTerms (E_step ⟨j.val, by omega⟩) -
            (H_loc N θ).sumTerms (E_step ⟨j.val + 1, by omega⟩) =
            (H_loc N θ).sumTerms (E_step ⟨j.val, by omega⟩ \ E_step ⟨j.val + 1, by omega⟩) := by
          unfold LocalHamiltonian1D.sumTerms
          exact eq_sub_of_add_eq (Finset.sum_sdiff (hEsub j)) |>.symm
        rw [hdiff_eq, opNormLe_iff_norm_le _ (mul_nonneg hCR.le hJ.le)]
        exact le_trans (norm_sum_le _ _) (hEnorm j))
      (fun j => by
        have hadd_eq : (H_loc N θ).sumTerms (E_step ⟨j.val + 1, by omega⟩) +
            (H_loc N θ).sumTerms (E_step ⟨j.val, by omega⟩ \ E_step ⟨j.val + 1, by omega⟩) =
            (H_loc N θ).sumTerms (E_step ⟨j.val, by omega⟩) := by
          unfold LocalHamiltonian1D.sumTerms
          exact (add_comm _ _).trans (Finset.sum_sdiff (hEsub j))
        rw [← hadd_eq]
        exact theorem5_part3_ii_bch_bound hR hβ hJt hJ hCR hhigh
          ((H_loc N θ).sumTerms_isHermitian _) ((H_loc N θ).sumTerms_isHermitian _)
          (localHamiltonian1D_adPow_bound hR hJt.le hJ.le hCR.le (H_loc N θ) _ _ (hEnorm j)))
    rwa [hE0] at hchain

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
