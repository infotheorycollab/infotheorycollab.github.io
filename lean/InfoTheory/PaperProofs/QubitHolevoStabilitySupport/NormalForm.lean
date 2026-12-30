import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lemma 1: Rank-One Off-Diagonal Normal Form with Depolarizing Reserve

Formalizes Lemma 1 of the manuscript unconditionally:
For every qubit CPTP channel `N : QuantumChannel 2 2` with `λ = choiMinEig N ∈ [0, 1/2]`,
there exist an orthonormal basis `{ψ₀, ψ₁}` of `ℂ²`, a matrix `K : Matrix (Fin 2) (Fin 2) ℂ`,
and PSD matrices `E₀, E₁` satisfying `E₀ - λ • 1 ≥ 0`, `E₁ - λ • 1 ≥ 0`,
`Kᴴ * K + E₀ + E₁ = 1`, and
`N.applyMat X = K * X * Kᴴ + (E₀ * X).trace • |ψ₀⟩⟨ψ₀| + (E₁ * X).trace • |ψ₁⟩⟨ψ₁|`
for all `X : Matrix (Fin 2) (Fin 2) ℂ`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge Polynomial

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-- Orthonormality predicate for a pair of vectors in `ℂ²`. -/
def IsOrthonormalPair (ψ₀ ψ₁ : Fin 2 → ℂ) : Prop :=
  (∑ i, star (ψ₀ i) * ψ₀ i = 1) ∧
  (∑ i, star (ψ₁ i) * ψ₁ i = 1) ∧
  (∑ i, star (ψ₀ i) * ψ₁ i = 0)

lemma isOrthonormalPair_completeness {ψ₀ ψ₁ : Fin 2 → ℂ} (h : IsOrthonormalPair ψ₀ ψ₁) :
    ketBra ψ₀ ψ₀ + ketBra ψ₁ ψ₁ = 1 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then ψ₀ i else ψ₁ i
  have hU_left : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · exact h.1
    · exact h.2.2
    · have h0 := congrArg star h.2.2
      simp only [star_sum, star_mul', star_star, star_zero] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    · exact h.2.1
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_left
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hU_right
  simpa [U, ketBra, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using hij

private def M2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def M1 : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, 1]
private def M0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; -1, 0]

private def quadMat (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(z * w), z ^ 2; -(w ^ 2), z * w]

private lemma quadMat_eq (z w : ℂ) :
    quadMat z w = (z ^ 2) • M2 + (z * w) • M1 + (w ^ 2) • M0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadMat, M2, M1, M0]

private lemma exists_nontrivial_det_zero (N : QuantumChannel 2 2) :
    ∃ z w : ℂ, (z ≠ 0 ∨ w ≠ 0) ∧ (channelAdjoint N (quadMat z w)).det = 0 := by
  let Q2 := channelAdjoint N M2
  let Q1 := channelAdjoint N M1
  let Q0 := channelAdjoint N M0
  have hadj : ∀ z w : ℂ,
      channelAdjoint N (quadMat z w) = (z ^ 2) • Q2 + (z * w) • Q1 + (w ^ 2) • Q0 := by
    intro z w
    rw [quadMat_eq, channelAdjoint_add, channelAdjoint_add,
      channelAdjoint_smul, channelAdjoint_smul, channelAdjoint_smul]
  by_cases hQ2 : Q2.det = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    rw [hadj 1 0]
    simpa using hQ2
  · let e00 : Polynomial ℂ := C (Q2 0 0) * X ^ 2 + C (Q1 0 0) * X + C (Q0 0 0)
    let e11 : Polynomial ℂ := C (Q2 1 1) * X ^ 2 + C (Q1 1 1) * X + C (Q0 1 1)
    let e01 : Polynomial ℂ := C (Q2 0 1) * X ^ 2 + C (Q1 0 1) * X + C (Q0 0 1)
    let e10 : Polynomial ℂ := C (Q2 1 0) * X ^ 2 + C (Q1 1 0) * X + C (Q0 1 0)
    let P : Polynomial ℂ := e00 * e11 - e01 * e10
    have hcoeff4 : P.coeff 4 = Q2.det := by
      rw [Matrix.det_fin_two]
      dsimp only [P, e00, e11, e01, e10]
      simp only [coeff_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        coeff_add, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hdeg_pos : 0 < P.degree := by
      by_contra hle
      push Not at hle
      have h0 : P.coeff 4 = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hle (by decide))
      exact hQ2 (hcoeff4.symm.trans h0)
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg_pos
    refine ⟨z₀, 1, Or.inr one_ne_zero, ?_⟩
    rw [hadj z₀ 1, Matrix.det_fin_two]
    have heval : P.eval z₀ =
        (z₀ ^ 2 * Q2 0 0 + z₀ * Q1 0 0 + Q0 0 0) * (z₀ ^ 2 * Q2 1 1 + z₀ * Q1 1 1 + Q0 1 1) -
        (z₀ ^ 2 * Q2 0 1 + z₀ * Q1 0 1 + Q0 0 1) * (z₀ ^ 2 * Q2 1 0 + z₀ * Q1 1 0 + Q0 1 0) := by
      simp only [P, e00, e11, e01, e10, eval_sub, eval_mul, eval_add, eval_C, eval_pow, eval_X]
      ring
    have hzero : P.eval z₀ = 0 := hz₀
    rw [heval] at hzero
    simpa [mul_one, one_pow, one_smul] using hzero

private lemma rank_one_of_det_zero {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : B.det = 0) (hne : B ≠ 0) :
    ∃ x y : Fin 2 → ℂ, y ≠ 0 ∧ B = ketBra x y := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h00 : B 0 0 ≠ 0
  · refine ⟨fun i => B i 0, ![1, star (B 0 1 / B 0 0)], ?_, ?_⟩
    · intro hy; have := congrFun hy 0; simp at this
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [ketBra]
      · field_simp [h00]
      · have h11 : B 1 1 = B 1 0 * (B 0 1 / B 0 0) := by
          field_simp [h00]; linear_combination hdet
        rw [h11]
  · push Not at h00
    by_cases h10 : B 1 0 ≠ 0
    · refine ⟨fun i => B i 0, ![1, star (B 1 1 / B 1 0)], ?_, ?_⟩
      · intro hy; have := congrFun hy 0; simp at this
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [ketBra, h00]
        · have h01 : B 0 1 = 0 := by
            have : B 0 1 * B 1 0 = 0 := by linear_combination -hdet + h00 * B 1 1
            exact (mul_eq_zero.mp this).resolve_right h10
          exact h01
        · field_simp [h10]
    · push Not at h10
      refine ⟨fun i => B i 1, ![0, 1], ?_, ?_⟩
      · intro hy; have := congrFun hy 1; simp at this
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [ketBra, h00, h10]

private lemma block_psd_form (N : QuantumChannel 2 2) (ψ₀ ψ₁ : Fin 2 → ℂ)
    (x y : Fin 2 → ℂ) :
    0 ≤ star x ⬝ᵥ (channelAdjoint N (ketBra ψ₀ ψ₀)).mulVec x +
        star x ⬝ᵥ (channelAdjoint N (ketBra ψ₀ ψ₁)).mulVec y +
        star y ⬝ᵥ (channelAdjoint N (ketBra ψ₀ ψ₁))ᴴ.mulVec x +
        star y ⬝ᵥ (channelAdjoint N (ketBra ψ₁ ψ₁)).mulVec y := by
  let A := channelAdjoint N (ketBra ψ₀ ψ₀)
  let B := channelAdjoint N (ketBra ψ₀ ψ₁)
  let C := channelAdjoint N (ketBra ψ₁ ψ₁)
  change 0 ≤ star x ⬝ᵥ A.mulVec x + star x ⬝ᵥ B.mulVec y +
      star y ⬝ᵥ Bᴴ.mulVec x + star y ⬝ᵥ C.mulVec y
  have hB : Bᴴ = channelAdjoint N (ketBra ψ₁ ψ₀) := by
    simp only [B, channelAdjoint_conjTranspose, ketBra_conjTranspose]
  have hsum : star x ⬝ᵥ A.mulVec x + star x ⬝ᵥ B.mulVec y +
      star y ⬝ᵥ Bᴴ.mulVec x + star y ⬝ᵥ C.mulVec y =
      ∑ a : Fin N.numKraus,
        star (∑ i, star (ψ₀ i) * (N.kraus a).mulVec x i +
              ∑ i, star (ψ₁ i) * (N.kraus a).mulVec y i) *
             (∑ i, star (ψ₀ i) * (N.kraus a).mulVec x i +
              ∑ i, star (ψ₁ i) * (N.kraus a).mulVec y i) := by
    have hquad : ∀ (u v : Fin 2 → ℂ) (p q : Fin 2 → ℂ),
        star p ⬝ᵥ (channelAdjoint N (ketBra u v)).mulVec q =
        ∑ a : Fin N.numKraus,
          star (∑ i, star (u i) * (N.kraus a).mulVec p i) *
          (∑ j, star (v j) * (N.kraus a).mulVec q j) := by
      intro u v p q
      simp only [channelAdjoint, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Pi.star_apply, Fin.sum_univ_two,
        Complex.star_def, map_add, map_mul, Complex.conj_conj]
      ring
    rw [hB, hquad ψ₀ ψ₀ x x, hquad ψ₀ ψ₁ x y, hquad ψ₁ ψ₀ y x, hquad ψ₁ ψ₁ y y]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_add_distrib]
    simp only [Complex.star_def, map_add]
    ring
  rw [hsum]
  exact Finset.sum_nonneg fun a _ => star_mul_self_nonneg _

/-- Unstripped rank-one off-diagonal normal form (with `E₀, E₁ ≥ 0`). -/
private lemma normal_form_unstripped (N : QuantumChannel 2 2) :
    ∃ (ψ₀ ψ₁ : Fin 2 → ℂ) (K E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ),
      IsOrthonormalPair ψ₀ ψ₁ ∧
      E₀.PosSemidef ∧ E₁.PosSemidef ∧
      Kᴴ * K + E₀ + E₁ = 1 ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        N.applyMat X = K * X * Kᴴ +
          (E₀ * X).trace • ketBra ψ₀ ψ₀ + (E₁ * X).trace • ketBra ψ₁ ψ₁ := by
  obtain ⟨z, w, hzw, hdet_q⟩ := exists_nontrivial_det_zero N
  set rsq : ℝ := ‖z‖ ^ 2 + ‖w‖ ^ 2
  have hrsq_pos : 0 < rsq := by
    rcases hzw with hz | hw
    · have : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      linarith [sq_nonneg ‖w‖]
    · have : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      linarith [sq_nonneg ‖z‖]
  set r : ℝ := Real.sqrt rsq
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrsq_pos
  have hr_sq : r ^ 2 = rsq := Real.sq_sqrt (le_of_lt hrsq_pos)
  let ψ₀ : Fin 2 → ℂ := ![z / (r : ℂ), w / (r : ℂ)]
  let ψ₁ : Fin 2 → ℂ := ![-(star w) / (r : ℂ), (star z) / (r : ℂ)]
  have hnorm_mul : ∀ c : ℂ, star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    intro c
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hON : IsOrthonormalPair ψ₀ ψ₁ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [ψ₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_div₀, Complex.conj_ofReal]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have h1 : (starRingEnd ℂ z / (r : ℂ)) * (z / (r : ℂ)) +
          (starRingEnd ℂ w / (r : ℂ)) * (w / (r : ℂ)) =
          (star z * z + star w * w) / ((r : ℂ) ^ 2) := by
        simp only [Complex.star_def]; field_simp [hr_ne]
      rw [h1, hnorm_mul z, hnorm_mul w, ← Complex.ofReal_add, ← Complex.ofReal_pow, hr_sq]
      exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hrsq_pos))
    · simp only [ψ₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_div₀, map_neg, Complex.conj_conj, Complex.conj_ofReal]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have h1 : (-(w) / (r : ℂ)) * (-(starRingEnd ℂ w) / (r : ℂ)) +
          (z / (r : ℂ)) * (starRingEnd ℂ z / (r : ℂ)) =
          (star z * z + star w * w) / ((r : ℂ) ^ 2) := by
        simp only [Complex.star_def]; field_simp [hr_ne]; ring
      rw [h1, hnorm_mul z, hnorm_mul w, ← Complex.ofReal_add, ← Complex.ofReal_pow, hr_sq]
      exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hrsq_pos))
    · simp only [ψ₀, ψ₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_div₀, Complex.conj_ofReal]
      ring
  have hket01 : ketBra ψ₀ ψ₁ = ((1 / rsq : ℝ) : ℂ) • quadMat z w := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hrsq_c : (rsq : ℂ) = (r : ℂ) ^ 2 := by rw [← hr_sq, Complex.ofReal_pow]
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [ketBra, ψ₀, ψ₁, quadMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.star_def, map_div₀, map_neg, Complex.conj_conj, Complex.conj_ofReal,
        Complex.ofReal_div, Complex.ofReal_one, hrsq_c, Fin.isValue]
      field_simp [hr_ne]
  let A := channelAdjoint N (ketBra ψ₀ ψ₀)
  let B := channelAdjoint N (ketBra ψ₀ ψ₁)
  let C := channelAdjoint N (ketBra ψ₁ ψ₁)
  have hA_psd : A.PosSemidef := channelAdjoint_posSemidef N (ketBra_posSemidef ψ₀)
  have hC_psd : C.PosSemidef := channelAdjoint_posSemidef N (ketBra_posSemidef ψ₁)
  have hB_det : B.det = 0 := by
    simp only [B, hket01, channelAdjoint_smul, Matrix.det_smul, Fintype.card_fin, hdet_q, mul_zero]
  have hfactor : ∃ u₀ u₁ : Fin 2 → ℂ,
      ketBra u₀ u₁ = B ∧ (A - ketBra u₀ u₀).PosSemidef ∧ (C - ketBra u₁ u₁).PosSemidef := by
    by_cases hB0 : B = 0
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · ext i j; simp [ketBra, hB0]
      · have : ketBra (0 : Fin 2 → ℂ) 0 = 0 := by ext i j; simp [ketBra]
        rw [this, sub_zero]; exact hA_psd
      · have : ketBra (0 : Fin 2 → ℂ) 0 = 0 := by ext i j; simp [ketBra]
        rw [this, sub_zero]; exact hC_psd
    · obtain ⟨x, y, hy_ne, hB_eq⟩ := rank_one_of_det_zero hB_det hB0
      have hy_sq_pos : 0 < (star y ⬝ᵥ y).re := by
        have hsum : (star y ⬝ᵥ y).re = ∑ i : Fin 2, ‖y i‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, hnorm_mul, Complex.ofReal_re]
        rw [hsum]
        have hex : ∃ i : Fin 2, y i ≠ 0 := by
          by_contra hall; push Not at hall; exact hy_ne (funext hall)
        obtain ⟨i, hi⟩ := hex
        have hpos : 0 < ‖y i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
        have hle := Finset.single_le_sum (fun k _ => sq_nonneg ‖y k‖) (Finset.mem_univ i)
        linarith
      have hA_H := hA_psd.isHermitian
      let U : Matrix (Fin 2) (Fin 2) ℂ := hA_H.eigenvectorUnitary
      have hU_l : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA_H.eigenvectorUnitary
      have hU_r : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA_H.eigenvectorUnitary
      let μ : Fin 2 → ℝ := hA_H.eigenvalues
      have hμ_nn : ∀ i, 0 ≤ μ i := fun i => hA_psd.eigenvalues_nonneg i
      have hA_spec : A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
        have h := hA_H.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h
        simpa [U, μ, Matrix.star_eq_conjTranspose, Function.comp_def] using h
      let xtilde : Fin 2 → ℂ := Uᴴ.mulVec x
      have hx_eq : x = U.mulVec xtilde := by
        simp [xtilde, Matrix.mulVec_mulVec, hU_r]
      have hker : ∀ i : Fin 2, μ i = 0 → xtilde i = 0 := by
        intro i hμ0
        by_contra hxi
        have hxi_pos : 0 < ‖xtilde i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxi)
        let ei : Fin 2 → ℂ := fun k => if k = i then 1 else 0
        let v_i : Fin 2 → ℂ := U.mulVec ei
        have hAv : A.mulVec v_i = 0 := by
          rw [hA_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have h1 : Uᴴ.mulVec v_i = ei := by simp [v_i, Matrix.mulVec_mulVec, hU_l]
          rw [h1]
          have h2 : (Matrix.diagonal (fun k => (μ k : ℂ))).mulVec ei = 0 := by
            ext k
            by_cases hk : k = i
            · subst hk; simp [Matrix.mulVec_diagonal, ei, hμ0]
            · simp [Matrix.mulVec_diagonal, ei, hk]
          rw [h2, Matrix.mulVec_zero]
        have hdot_x : star v_i ⬝ᵥ x = xtilde i := by
          have h1 : star v_i ⬝ᵥ x = star ei ⬝ᵥ (Uᴴ.mulVec x) := by
            simp only [v_i, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
              Fin.sum_univ_two, Complex.star_def, map_add, map_mul]
            ring
          rw [h1]
          fin_cases i <;> simp [ei, xtilde, dotProduct, Fin.sum_univ_two]
        have hpsd_t : ∀ t : ℝ, 0 ≤ -2 * t * ‖xtilde i‖ ^ 2 * (star y ⬝ᵥ y).re +
            (star y ⬝ᵥ C.mulVec y).re := by
          intro t
          let x₀ : Fin 2 → ℂ := (-(t : ℂ) * xtilde i) • v_i
          have hq := block_psd_form N ψ₀ ψ₁ x₀ y
          have hre := (Complex.nonneg_iff.mp hq).1
          have hAx₀ : A.mulVec x₀ = 0 := by
            dsimp only [x₀]; rw [Matrix.mulVec_smul, hAv, smul_zero]
          have hBx₀ : star x₀ ⬝ᵥ B.mulVec y =
              (-(t : ℂ) * star (xtilde i)) * (xtilde i * (star y ⬝ᵥ y)) := by
            rw [hB_eq]
            have hBy : (ketBra x y).mulVec y = (star y ⬝ᵥ y) • x := by
              ext k
              simp only [ketBra, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply,
                Pi.star_apply, smul_eq_mul, Fin.sum_univ_two]
              ring
            rw [hBy]
            simp only [x₀, dotProduct_smul, smul_dotProduct, star_smul, smul_eq_mul,
              Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
            rw [hdot_x]
            ring
          have hB'x₀ : star y ⬝ᵥ Bᴴ.mulVec x₀ = star (star x₀ ⬝ᵥ B.mulVec y) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
              Fin.sum_univ_two, Complex.star_def, map_add, map_mul, Complex.conj_conj]
            ring
          rw [hAx₀, dotProduct_zero, zero_add, hB'x₀, hBx₀] at hre
          have hsum_re : (-(t : ℂ) * star (xtilde i) * (xtilde i * (star y ⬝ᵥ y)) +
              star (-(t : ℂ) * star (xtilde i) * (xtilde i * (star y ⬝ᵥ y)))).re =
              -2 * t * ‖xtilde i‖ ^ 2 * (star y ⬝ᵥ y).re := by
            have hstar_eq : -(t : ℂ) * star (xtilde i) * (xtilde i * (star y ⬝ᵥ y)) =
                ((-(t * ‖xtilde i‖ ^ 2) : ℝ) : ℂ) * (star y ⬝ᵥ y) := by
              have hxx := hnorm_mul (xtilde i)
              calc -(t : ℂ) * star (xtilde i) * (xtilde i * (star y ⬝ᵥ y))
                  = -(t : ℂ) * (star (xtilde i) * xtilde i) * (star y ⬝ᵥ y) := by ring
                _ = -(t : ℂ) * ((‖xtilde i‖ ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ y) := by rw [hxx]
                _ = ((-(t * ‖xtilde i‖ ^ 2) : ℝ) : ℂ) * (star y ⬝ᵥ y) := by push_cast; ring
            rw [hstar_eq, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.re_ofReal_mul]
            ring
          have hre2 : (-(t : ℂ) * star (xtilde i) * (xtilde i * (star y ⬝ᵥ y)) +
              star (-(t : ℂ) * star (xtilde i) * (xtilde i * (star y ⬝ᵥ y))) +
              star y ⬝ᵥ C.mulVec y).re =
              -2 * t * ‖xtilde i‖ ^ 2 * (star y ⬝ᵥ y).re + (star y ⬝ᵥ C.mulVec y).re := by
            rw [Complex.add_re, hsum_re]
          linarith
        have hlarge := hpsd_t (((star y ⬝ᵥ C.mulVec y).re + 1) /
          (2 * ‖xtilde i‖ ^ 2 * (star y ⬝ᵥ y).re))
        have hden : 0 < 2 * ‖xtilde i‖ ^ 2 * (star y ⬝ᵥ y).re := by positivity
        have hne : 2 * ‖xtilde i‖ ^ 2 * (star y ⬝ᵥ y).re ≠ 0 := ne_of_gt hden
        have hsimp : -2 * (((star y ⬝ᵥ C.mulVec y).re + 1) /
            (2 * ‖xtilde i‖ ^ 2 * (star y ⬝ᵥ y).re)) * ‖xtilde i‖ ^ 2 * (star y ⬝ᵥ y).re =
            -((star y ⬝ᵥ C.mulVec y).re + 1) := by
          field_simp [hne]
        linarith
      let wvec : Fin 2 → ℂ := fun i => if μ i = 0 then 0 else xtilde i / (Real.sqrt (μ i) : ℂ)
      have hsqrt_w : ∀ i : Fin 2, (Real.sqrt (μ i) : ℂ) * wvec i = xtilde i := by
        intro i
        by_cases h0 : μ i = 0
        · simp [wvec, h0, hker i h0]
        · have hpos : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hμ_nn i) (Ne.symm h0))
          have hne : (Real.sqrt (μ i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
          simp only [wvec, h0, ↓reduceIte]
          field_simp [hne]
      set wnormSq : ℝ := ∑ i : Fin 2, ‖wvec i‖ ^ 2
      have hwnormSq_pos : 0 < wnormSq := by
        have hx_ne : x ≠ 0 := by
          intro hx0; apply hB0; rw [hB_eq]; ext i j; simp [ketBra, hx0]
        have hxt_ne : xtilde ≠ 0 := by
          intro h0; apply hx_ne; rw [hx_eq, h0, Matrix.mulVec_zero]
        have hex : ∃ i : Fin 2, xtilde i ≠ 0 := by
          by_contra hall; push Not at hall; exact hxt_ne (funext hall)
        obtain ⟨i, hi⟩ := hex
        have hwi : wvec i ≠ 0 := by
          intro h0; apply hi; rw [← hsqrt_w i, h0, mul_zero]
        have hpos : 0 < ‖wvec i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwi)
        have hle := Finset.single_le_sum (fun k _ => sq_nonneg ‖wvec k‖) (Finset.mem_univ i)
        linarith
      set wnorm : ℝ := Real.sqrt wnormSq
      have hwnorm_pos : 0 < wnorm := Real.sqrt_pos.mpr hwnormSq_pos
      have hwnorm_ne : (wnorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwnorm_pos)
      let u₀ : Fin 2 → ℂ := (1 / (wnorm : ℂ)) • x
      let u₁ : Fin 2 → ℂ := (wnorm : ℂ) • y
      refine ⟨u₀, u₁, ?_, ?_, ?_⟩
      · rw [hB_eq]
        ext i j
        simp only [ketBra, u₀, u₁, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Complex.star_def, map_mul, Complex.conj_ofReal]
        field_simp [hwnorm_ne]
      · -- A - |u₀⟩⟨u₀| ≥ 0
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hA_psd.isHermitian.sub (ketBra_posSemidef u₀).isHermitian, fun v => ?_⟩
        let vt : Fin 2 → ℂ := Uᴴ.mulVec v
        have hv_eq : v = U.mulVec vt := by simp [vt, Matrix.mulVec_mulVec, hU_r]
        have hvAv : star v ⬝ᵥ A.mulVec v = ∑ i : Fin 2, (μ i : ℂ) * (star (vt i) * vt i) := by
          rw [hA_spec]
          have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ).mulVec v =
              star vt ⬝ᵥ (Matrix.diagonal (fun i => (μ i : ℂ))).mulVec vt := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            change star v ⬝ᵥ U.mulVec ((Matrix.diagonal (fun i => (μ i : ℂ))).mulVec vt) = _
            have hadj : ∀ (w : Fin 2 → ℂ), star v ⬝ᵥ U.mulVec w = star vt ⬝ᵥ w := by
              intro w
              simp only [vt, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
                Fin.sum_univ_two, Complex.star_def, map_add, map_mul, Complex.conj_conj]
              ring
            exact hadj _
          rw [h1]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hvu₀ : star v ⬝ᵥ (ketBra u₀ u₀).mulVec v =
            (1 / (wnormSq : ℂ)) * (star (∑ i, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)) *
              (∑ i, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i))) := by
          have hdot : star v ⬝ᵥ x = ∑ i : Fin 2, star (vt i) * xtilde i := by
            rw [hv_eq, hx_eq]
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul]
            have h1 : ∑ k, (∑ i, (starRingEnd ℂ) (U k i) * (starRingEnd ℂ) (vt i)) * (∑ j, U k j * xtilde j) =
                ∑ i, ∑ j, (starRingEnd ℂ) (vt i) * ((Uᴴ * U) i j) * xtilde j := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]
              ring
            rw [h1, hU_l]
            simp [Fin.sum_univ_two]
          have hdot2 : star v ⬝ᵥ (ketBra u₀ u₀).mulVec v =
              (1 / (wnormSq : ℂ)) * (star (star v ⬝ᵥ x) * (star v ⬝ᵥ x)) := by
            have hsq_c : (wnorm : ℂ) ^ 2 = (wnormSq : ℂ) := by
              rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hwnormSq_pos)]
            simp only [u₀, ketBra, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.smul_apply,
              Pi.star_apply, smul_eq_mul, Fin.sum_univ_two, Complex.star_def, map_add, map_mul,
              map_div₀, map_one, Complex.conj_conj, Complex.conj_ofReal]
            rw [← hsq_c]
            field_simp [hwnorm_ne]
          rw [hdot2, hdot]
          simp_rw [hsqrt_w]
        rw [Matrix.sub_mulVec, dotProduct_sub, hvAv, hvu₀]
        have hcs_real : (∑ i : Fin 2, ‖vt i‖ * Real.sqrt (μ i) * ‖wvec i‖) ^ 2 ≤
            (∑ i : Fin 2, μ i * ‖vt i‖ ^ 2) * wnormSq := by
          dsimp only [wnormSq]
          simp only [Fin.sum_univ_two]
          have h0 : Real.sqrt (μ 0) ^ 2 = μ 0 := Real.sq_sqrt (hμ_nn 0)
          have h1 : Real.sqrt (μ 1) ^ 2 = μ 1 := Real.sq_sqrt (hμ_nn 1)
          have hsq0 : (‖vt 0‖ * Real.sqrt (μ 0) * ‖wvec 0‖ + ‖vt 1‖ * Real.sqrt (μ 1) * ‖wvec 1‖) ^ 2 +
              (‖vt 0‖ * Real.sqrt (μ 0) * ‖wvec 1‖ - ‖vt 1‖ * Real.sqrt (μ 1) * ‖wvec 0‖) ^ 2 =
              (Real.sqrt (μ 0) ^ 2 * ‖vt 0‖ ^ 2 + Real.sqrt (μ 1) ^ 2 * ‖vt 1‖ ^ 2) *
                (‖wvec 0‖ ^ 2 + ‖wvec 1‖ ^ 2) := by ring
          rw [h0, h1] at hsq0
          linarith [sq_nonneg (‖vt 0‖ * Real.sqrt (μ 0) * ‖wvec 1‖ -
            ‖vt 1‖ * Real.sqrt (μ 1) * ‖wvec 0‖)]
        have hnorm_tri : ‖∑ i : Fin 2, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)‖ ≤
            ∑ i : Fin 2, ‖vt i‖ * Real.sqrt (μ i) * ‖wvec i‖ := by
          calc ‖∑ i : Fin 2, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)‖
              ≤ ∑ i : Fin 2, ‖star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)‖ := norm_sum_le _ _
            _ = ∑ i : Fin 2, ‖vt i‖ * Real.sqrt (μ i) * ‖wvec i‖ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
                  Real.norm_of_nonneg (Real.sqrt_nonneg _)]
                ring
        have hreal_rhs : (∑ i : Fin 2, (μ i : ℂ) * (star (vt i) * vt i)) -
            (1 / (wnormSq : ℂ)) * (star (∑ i, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)) *
              (∑ i, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i))) =
            (((∑ i : Fin 2, μ i * ‖vt i‖ ^ 2) -
              (1 / wnormSq) * ‖∑ i : Fin 2, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)‖ ^ 2 : ℝ) : ℂ) := by
          simp_rw [hnorm_mul]
          push_cast
          rfl
        rw [hreal_rhs]
        refine Complex.zero_le_real.mpr ?_
        have hsum_nn : 0 ≤ ∑ i : Fin 2, ‖vt i‖ * Real.sqrt (μ i) * ‖wvec i‖ :=
          Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
        have hsq_le : ‖∑ i : Fin 2, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)‖ ^ 2 ≤
            (∑ i : Fin 2, μ i * ‖vt i‖ ^ 2) * wnormSq :=
          (sq_le_sq' (by linarith [norm_nonneg (∑ i : Fin 2, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)), hsum_nn])
            hnorm_tri).trans hcs_real
        have hdiv_le : (1 / wnormSq) * ‖∑ i : Fin 2, star (vt i) * ((Real.sqrt (μ i) : ℂ) * wvec i)‖ ^ 2 ≤
            ∑ i : Fin 2, μ i * ‖vt i‖ ^ 2 := by
          rw [one_div, inv_mul_le_iff₀ hwnormSq_pos]
          nlinarith [hsq_le]
        linarith
      · -- C - |u₁⟩⟨u₁| ≥ 0
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hC_psd.isHermitian.sub (ketBra_posSemidef u₁).isHermitian, fun z => ?_⟩
        let a_inv : Fin 2 → ℂ := fun i => if μ i = 0 then 0 else xtilde i / (μ i : ℂ)
        let α : ℂ := star y ⬝ᵥ z
        let x₀ : Fin 2 → ℂ := (-α) • U.mulVec a_inv
        have hq := block_psd_form N ψ₀ ψ₁ x₀ z
        have hA_ainv : A.mulVec (U.mulVec a_inv) = x := by
          rw [hA_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have h1 : Uᴴ.mulVec (U.mulVec a_inv) = a_inv := by
            rw [Matrix.mulVec_mulVec, hU_l, Matrix.one_mulVec]
          rw [h1, hx_eq]
          congr 1
          ext i
          by_cases h0 : μ i = 0
          · simp [Matrix.mulVec_diagonal, a_inv, h0, hker i h0]
          · have hne : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
            simp only [Matrix.mulVec_diagonal, a_inv, h0, ↓reduceIte]
            field_simp [hne]
        have hainv_x : star (U.mulVec a_inv) ⬝ᵥ x = (wnormSq : ℂ) := by
          rw [hx_eq]
          have h1 : star (U.mulVec a_inv) ⬝ᵥ U.mulVec xtilde = star a_inv ⬝ᵥ xtilde := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul]
            have h2 : ∑ k, (∑ i, (starRingEnd ℂ) (U k i) * (starRingEnd ℂ) (a_inv i)) * (∑ j, U k j * xtilde j) =
                ∑ i, ∑ j, (starRingEnd ℂ) (a_inv i) * ((Uᴴ * U) i j) * xtilde j := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]
              ring
            rw [h2, hU_l]
            simp [Fin.sum_univ_two]
          rw [h1]
          simp only [dotProduct, Pi.star_apply, wnormSq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h0 : μ i = 0
          · simp [a_inv, wvec, h0]
          · have hpos : 0 < μ i := lt_of_le_of_ne (hμ_nn i) (Ne.symm h0)
            have hsq : (Real.sqrt (μ i) : ℂ) ^ 2 = (μ i : ℂ) := by
              rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hpos)]
            have hsqrt_ne : (Real.sqrt (μ i) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
            simp only [a_inv, wvec, h0, ↓reduceIte]
            rw [← hnorm_mul (xtilde i / (Real.sqrt (μ i) : ℂ))]
            simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
            rw [← hsq]
            field_simp [hsqrt_ne]
        have hAx₀ : star x₀ ⬝ᵥ A.mulVec x₀ = star α * α * (wnormSq : ℂ) := by
          simp only [x₀, Matrix.mulVec_smul, hA_ainv, dotProduct_smul, smul_dotProduct,
            star_smul, smul_eq_mul, Complex.star_def, map_neg, hainv_x]
          ring
        have hBx₀ : star x₀ ⬝ᵥ B.mulVec z = -(star α * α * (wnormSq : ℂ)) := by
          rw [hB_eq]
          have hBz : (ketBra x y).mulVec z = α • x := by
            ext k
            simp only [ketBra, α, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply,
              Pi.star_apply, smul_eq_mul, Fin.sum_univ_two]
            ring
          rw [hBz]
          simp only [x₀, dotProduct_smul, smul_dotProduct, star_smul, smul_eq_mul,
            Complex.star_def, map_neg, hainv_x]
          ring
        have hB'x₀ : star z ⬝ᵥ Bᴴ.mulVec x₀ = -(star α * α * (wnormSq : ℂ)) := by
          have hsym : star z ⬝ᵥ Bᴴ.mulVec x₀ = star (star x₀ ⬝ᵥ B.mulVec z) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
              Fin.sum_univ_two, Complex.star_def, map_add, map_mul, Complex.conj_conj]
            ring
          rw [hsym, hBx₀]
          simp only [Complex.star_def, map_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal]
          ring
        have hu₁z : star z ⬝ᵥ (ketBra u₁ u₁).mulVec z = star α * α * (wnormSq : ℂ) := by
          have hsq : (wnorm : ℂ) ^ 2 = (wnormSq : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hwnormSq_pos)]
          simp only [u₁, ketBra, α, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.smul_apply,
            Pi.star_apply, smul_eq_mul, Fin.sum_univ_two, Complex.star_def, map_add, map_mul,
            Complex.conj_conj, Complex.conj_ofReal]
          rw [← hsq]
          ring
        rw [Matrix.sub_mulVec, dotProduct_sub, hu₁z]
        rw [hAx₀, hBx₀, hB'x₀] at hq
        have heq : star z ⬝ᵥ C.mulVec z - star α * α * (wnormSq : ℂ) =
            star α * α * (wnormSq : ℂ) + -(star α * α * (wnormSq : ℂ)) +
            -(star α * α * (wnormSq : ℂ)) + star z ⬝ᵥ C.mulVec z := by ring
        rw [heq]
        exact hq
  obtain ⟨u₀, u₁, hu_B, hE₀_psd, hE₁_psd⟩ := hfactor
  let K : Matrix (Fin 2) (Fin 2) ℂ := ketBra ψ₀ u₀ + ketBra ψ₁ u₁
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ := A - ketBra u₀ u₀
  let E₁ : Matrix (Fin 2) (Fin 2) ℂ := C - ketBra u₁ u₁
  have hK_adj : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ,
      Kᴴ * Y * K + (star ψ₀ ⬝ᵥ Y.mulVec ψ₀) • E₀ + (star ψ₁ ⬝ᵥ Y.mulVec ψ₁) • E₁ =
      channelAdjoint N Y := by
    have hbasis : ∀ (i j : Fin 2),
        let φi := if i = 0 then ψ₀ else ψ₁
        let φj := if j = 0 then ψ₀ else ψ₁
        let Y := ketBra φi φj
        Kᴴ * Y * K + (star ψ₀ ⬝ᵥ Y.mulVec ψ₀) • E₀ + (star ψ₁ ⬝ᵥ Y.mulVec ψ₁) • E₁ =
        channelAdjoint N Y := by
      have hket_mul : ∀ (a b c d : Fin 2 → ℂ),
          ketBra a b * ketBra c d = (star b ⬝ᵥ c) • ketBra a d := by
        intro a b c d; ext r s
        simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct, Pi.star_apply, Fin.sum_univ_two]
        ring
      have hdot00 : star ψ₀ ⬝ᵥ ψ₀ = 1 := hON.1
      have hdot11 : star ψ₁ ⬝ᵥ ψ₁ = 1 := hON.2.1
      have hdot01 : star ψ₀ ⬝ᵥ ψ₁ = 0 := hON.2.2
      have hdot10 : star ψ₁ ⬝ᵥ ψ₀ = 0 := by
        have h0 := congrArg star hON.2.2
        simp only [star_sum, star_mul', star_star, star_zero] at h0
        simpa [dotProduct, Pi.star_apply, mul_comm] using h0
      have hket_vec : ∀ (a b c : Fin 2 → ℂ),
          star c ⬝ᵥ (ketBra a b).mulVec c = (star c ⬝ᵥ a) * (star b ⬝ᵥ c) := by
        intro a b c
        simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two]
        ring
      intro i j
      fin_cases i <;> fin_cases j <;>
      · simp only [K, E₀, E₁, Matrix.conjTranspose_add, ketBra_conjTranspose,
          Matrix.add_mul, Matrix.mul_add, hket_mul, Matrix.smul_mul, Matrix.mul_smul,
          hket_vec, hdot00, hdot11, hdot01, hdot10, zero_mul, mul_zero, one_mul, mul_one,
          zero_smul, one_smul, add_zero, zero_add, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq]
        first
        | (dsimp only [A, B, C]; abel)
        | exact hu_B
        | (rw [← ketBra_conjTranspose, hu_B, channelAdjoint_conjTranspose, ketBra_conjTranspose])
    intro Y
    have hcomp := isOrthonormalPair_completeness hON
    have hY : Y = (star ψ₀ ⬝ᵥ Y.mulVec ψ₀) • ketBra ψ₀ ψ₀ +
        (star ψ₀ ⬝ᵥ Y.mulVec ψ₁) • ketBra ψ₀ ψ₁ +
        (star ψ₁ ⬝ᵥ Y.mulVec ψ₀) • ketBra ψ₁ ψ₀ +
        (star ψ₁ ⬝ᵥ Y.mulVec ψ₁) • ketBra ψ₁ ψ₁ := by
      have h1 : Y = (ketBra ψ₀ ψ₀ + ketBra ψ₁ ψ₁) * Y * (ketBra ψ₀ ψ₀ + ketBra ψ₁ ψ₁) := by
        rw [hcomp, Matrix.one_mul, Matrix.mul_one]
      have hsand : ∀ (a b : Fin 2 → ℂ),
          ketBra a a * Y * ketBra b b = (star a ⬝ᵥ Y.mulVec b) • ketBra a b := by
        intro a b; ext r s
        simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]
        ring
      conv_lhs => rw [h1]
      simp only [Matrix.add_mul, Matrix.mul_add, hsand]
      abel
    conv_rhs => rw [hY]
    simp only [channelAdjoint_add, channelAdjoint_smul]
    have hb00 := hbasis 0 0
    have hb01 := hbasis 0 1
    have hb10 := hbasis 1 0
    have hb11 := hbasis 1 1
    simp only [↓reduceIte, Fin.reduceEq] at hb00 hb01 hb10 hb11
    rw [← hb00, ← hb01, ← hb10, ← hb11]
    have hY00 : Kᴴ * Y * K =
        (star ψ₀ ⬝ᵥ Y.mulVec ψ₀) • (Kᴴ * ketBra ψ₀ ψ₀ * K) +
        (star ψ₀ ⬝ᵥ Y.mulVec ψ₁) • (Kᴴ * ketBra ψ₀ ψ₁ * K) +
        (star ψ₁ ⬝ᵥ Y.mulVec ψ₀) • (Kᴴ * ketBra ψ₁ ψ₀ * K) +
        (star ψ₁ ⬝ᵥ Y.mulVec ψ₁) • (Kᴴ * ketBra ψ₁ ψ₁ * K) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hY00]
    have hdot00 : star ψ₀ ⬝ᵥ (ketBra ψ₀ ψ₀).mulVec ψ₀ = 1 := by
      have h1 : star ψ₀ ⬝ᵥ (ketBra ψ₀ ψ₀).mulVec ψ₀ = (star ψ₀ ⬝ᵥ ψ₀) * (star ψ₀ ⬝ᵥ ψ₀) := by
        simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two]
        ring
      rw [h1, show star ψ₀ ⬝ᵥ ψ₀ = 1 from hON.1, one_mul]
    have hdot11 : star ψ₁ ⬝ᵥ (ketBra ψ₁ ψ₁).mulVec ψ₁ = 1 := by
      have h1 : star ψ₁ ⬝ᵥ (ketBra ψ₁ ψ₁).mulVec ψ₁ = (star ψ₁ ⬝ᵥ ψ₁) * (star ψ₁ ⬝ᵥ ψ₁) := by
        simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two]
        ring
      rw [h1, show star ψ₁ ⬝ᵥ ψ₁ = 1 from hON.2.1, one_mul]
    have hdot_zero : ∀ (a b c : Fin 2 → ℂ),
        (star c ⬝ᵥ a = 0 ∨ star b ⬝ᵥ c = 0) → star c ⬝ᵥ (ketBra a b).mulVec c = 0 := by
      intro a b c h
      have h1 : star c ⬝ᵥ (ketBra a b).mulVec c = (star c ⬝ᵥ a) * (star b ⬝ᵥ c) := by
        simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two]
        ring
      rw [h1]; rcases h with h | h <;> simp [h]
    have h10 : star ψ₁ ⬝ᵥ ψ₀ = 0 := by
      have h0 := congrArg star hON.2.2
      simp only [star_sum, star_mul', star_star, star_zero] at h0
      simpa [dotProduct, Pi.star_apply, mul_comm] using h0
    have h01 : star ψ₀ ⬝ᵥ ψ₁ = 0 := hON.2.2
    simp only [hdot00, hdot11,
      hdot_zero ψ₀ ψ₀ ψ₁ (Or.inl h10), hdot_zero ψ₀ ψ₁ ψ₀ (Or.inr h10),
      hdot_zero ψ₀ ψ₁ ψ₁ (Or.inl h10), hdot_zero ψ₁ ψ₀ ψ₀ (Or.inl h01),
      hdot_zero ψ₁ ψ₀ ψ₁ (Or.inr h01), hdot_zero ψ₁ ψ₁ ψ₀ (Or.inl h01),
      zero_smul, one_smul, add_zero, zero_add, smul_add]
    abel
  refine ⟨ψ₀, ψ₁, K, E₀, E₁, hON, hE₀_psd, hE₁_psd, ?_, ?_⟩
  · have h1 := hK_adj 1
    rw [channelAdjoint_one, Matrix.mul_one, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    have hd0 : star ψ₀ ⬝ᵥ ψ₀ = 1 := hON.1
    have hd1 : star ψ₁ ⬝ᵥ ψ₁ = 1 := hON.2.1
    simpa [hd0, hd1] using h1
  · intro X
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      K * X * Kᴴ + (E₀ * X).trace • ketBra ψ₀ ψ₀ + (E₁ * X).trace • ketBra ψ₁ ψ₁
    have htr_eq : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, (Y * N.applyMat X).trace = (Y * R).trace := by
      intro Y
      rw [channelAdjoint_trace, ← hK_adj Y]
      simp only [R, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have h1 : (Kᴴ * Y * K * X).trace = (Y * (K * X * Kᴴ)).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      have h2 : ∀ (ψ : Fin 2 → ℂ), (Y * ketBra ψ ψ).trace = star ψ ⬝ᵥ Y.mulVec ψ := by
        intro ψ
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketBra, Matrix.of_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]
        ring
      rw [h1, h2 ψ₀, h2 ψ₁]
      ring
    ext i j
    have h := htr_eq (Matrix.single j i 1)
    have hsingle : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
      intro M
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Matrix.of_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp
    have h' := h
    rw [hsingle, hsingle] at h'
    exact h'

/-- Construct a `QuantumChannel 2 2` from any `4 × 4` PSD Choi matrix `J` with `Tr₂(J) = I₂`. -/
private def channelOfChoi (J : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)
    (hJ : J.PosSemidef)
    (htr2 : ∀ i j : Fin 2,
      ∑ k : Fin 2, J ⟨i.1 * 2 + k.1, by omega⟩ ⟨j.1 * 2 + k.1, by omega⟩ =
        if i = j then 1 else 0) :
    QuantumChannel 2 2 where
  numKraus := 4
  kraus a :=
    let μ := hJ.isHermitian.eigenvalues a
    let U : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := hJ.isHermitian.eigenvectorUnitary
    Matrix.of fun r c => (Real.sqrt μ : ℂ) * U ⟨c.1 * 2 + r.1, by omega⟩ a
  tracePreserving := by
    let U : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := hJ.isHermitian.eigenvectorUnitary
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have hspec := hJ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hentry : ∀ r s : Fin (2 * 2),
        J r s = ∑ a : Fin (2 * 2),
          ((hJ.isHermitian.eigenvalues a : ℂ)) * U r a * star (U s a) := by
      intro r s
      have := congrArg (fun M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ => M r s) hspec
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Function.comp_def] at this
      rw [this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        change U r a * (hJ.isHermitian.eigenvalues a : ℂ) * star (U s a) =
          (hJ.isHermitian.eigenvalues a : ℂ) * U r a * star (U s a)
        ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hswap : (∑ a : Fin 4, ∑ k : Fin 2,
        star ((Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) * U ⟨i.1 * 2 + k.1, by omega⟩ a) *
        ((Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) * U ⟨j.1 * 2 + k.1, by omega⟩ a)) =
        ∑ k : Fin 2, J ⟨j.1 * 2 + k.1, by omega⟩ ⟨i.1 * 2 + k.1, by omega⟩ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hentry]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : (Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) *
          (Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) = (hJ.isHermitian.eigenvalues a : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ.eigenvalues_nonneg a)]
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      calc _ = ((Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) *
            (Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ)) *
            U ⟨j.1 * 2 + k.1, by omega⟩ a *
            (starRingEnd ℂ) (U ⟨i.1 * 2 + k.1, by omega⟩ a) := by ring
        _ = _ := by rw [hsq]
    change (∑ a : Fin 4, ∑ k : Fin 2,
        star ((Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) * U ⟨i.1 * 2 + k.1, by omega⟩ a) *
        ((Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) * U ⟨j.1 * 2 + k.1, by omega⟩ a)) = _
    rw [hswap, htr2 j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma channelOfChoi_applyMat (J : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)
    (hJ : J.PosSemidef)
    (htr2 : ∀ i j : Fin 2,
      ∑ k : Fin 2, J ⟨i.1 * 2 + k.1, by omega⟩ ⟨j.1 * 2 + k.1, by omega⟩ =
        if i = j then 1 else 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (channelOfChoi J hJ htr2).applyMat X =
      Matrix.of fun r s =>
        ∑ i : Fin 2, ∑ j : Fin 2,
          X i j * J ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩ := by
  let U : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := hJ.isHermitian.eigenvectorUnitary
  have hspec := hJ.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hentry : ∀ p q : Fin (2 * 2),
      J p q = ∑ a : Fin (2 * 2),
        ((hJ.isHermitian.eigenvalues a : ℂ)) * U p a * star (U q a) := by
    intro p q
    have := congrArg (fun M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ => M p q) hspec
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Function.comp_def] at this
    rw [this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      change U p a * (hJ.isHermitian.eigenvalues a : ℂ) * star (U q a) =
        (hJ.isHermitian.eigenvalues a : ℂ) * U p a * star (U q a)
      ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext r s
  simp only [QuantumChannel.applyMat, channelOfChoi, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  have h1 : ∀ a : Fin (2 * 2),
      ∑ j : Fin 2,
        (∑ i : Fin 2,
          (Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) *
            U ⟨i.1 * 2 + r.1, by omega⟩ a * X i j) *
        star ((Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) *
          U ⟨j.1 * 2 + s.1, by omega⟩ a) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        X i j * (((hJ.isHermitian.eigenvalues a : ℂ)) *
          U ⟨i.1 * 2 + r.1, by omega⟩ a * star (U ⟨j.1 * 2 + s.1, by omega⟩ a)) := by
    intro a
    have hsq : (Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) *
        (Real.sqrt (hJ.isHermitian.eigenvalues a) : ℂ) = (hJ.isHermitian.eigenvalues a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ.eigenvalues_nonneg a)]
    simp only [Fin.sum_univ_two, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [← hsq]
    ring
  rw [Finset.sum_congr rfl fun a _ => h1 a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact (hentry ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩).symm

private lemma applyMat_eq_choi (N : QuantumChannel 2 2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    N.applyMat X =
      Matrix.of fun r s =>
        ∑ i : Fin 2, ∑ j : Fin 2,
          X i j * choiMatrix N ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩ := by
  ext r s
  simp only [QuantumChannel.applyMat, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, choiMatrix_apply]
  have hrew : ∀ i j : Fin 2,
      X i j * (∑ a : Fin N.numKraus,
        N.kraus a ⟨(i.1 * 2 + r.1) % 2, Nat.mod_lt _ (by omega)⟩ ⟨(i.1 * 2 + r.1) / 2, by omega⟩ *
        star (N.kraus a ⟨(j.1 * 2 + s.1) % 2, Nat.mod_lt _ (by omega)⟩ ⟨(j.1 * 2 + s.1) / 2, by omega⟩)) =
      ∑ a : Fin N.numKraus, X i j * (N.kraus a r i * star (N.kraus a s j)) := by
    intro i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hr1 : (⟨(i.1 * 2 + r.1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = r := by
      ext; dsimp; have := r.2; omega
    have hi1 : (⟨(i.1 * 2 + r.1) / 2, by omega⟩ : Fin 2) = i := by
      ext; dsimp; have := r.2; omega
    have hs1 : (⟨(j.1 * 2 + s.1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = s := by
      ext; dsimp; have := s.2; omega
    have hj1 : (⟨(j.1 * 2 + s.1) / 2, by omega⟩ : Fin 2) = j := by
      ext; dsimp; have := s.2; omega
    rw [hr1, hi1, hs1, hj1]
  simp_rw [hrew]
  simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Lemma 1 (Rank-One Off-Diagonal Decomposition with Reserve; Unconditional):**
For every qubit CPTP channel `N` with `λ = choiMinEig N ∈ [0, 1/2]`, there exist an orthonormal
output basis `{ψ₀, ψ₁}`, a matrix `K`, and PSD matrices `E₀, E₁` satisfying `E₀ ≥ λ I₂`,
`E₁ ≥ λ I₂`, `Kᴴ K + E₀ + E₁ = I₂`, and
`N(X) = K X Kᴴ + Tr(E₀ X) |ψ₀⟩⟨ψ₀| + Tr(E₁ X) |ψ₁⟩⟨ψ₁|` for all `X`. -/
theorem qubit_rank1_normal_form (N : QuantumChannel 2 2) :
    let lam := choiMinEig N
    ∃ (ψ₀ ψ₁ : Fin 2 → ℂ) (K E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ),
      IsOrthonormalPair ψ₀ ψ₁ ∧
      E₀.PosSemidef ∧ E₁.PosSemidef ∧
      (E₀ - (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      (E₁ - (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      Kᴴ * K + E₀ + E₁ = 1 ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        N.applyMat X = K * X * Kᴴ +
          (E₀ * X).trace • ketBra ψ₀ ψ₀ + (E₁ * X).trace • ketBra ψ₁ ψ₁ := by
  intro lam
  have hlam0 : 0 ≤ lam := choiMinEig_nonneg N
  have hlam_le : lam ≤ 1 / 2 := choiMinEig_le_half N
  by_cases hhalf : lam = 1 / 2
  · -- Completely depolarizing case: J_N = (1/2) I_4
    have hsub : (choiMatrix N - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)).PosSemidef := by
      rw [← hhalf]; exact choiMatrix_sub_smul_posSemidef N le_rfl
    have htr0 : (choiMatrix N - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, choiMatrix_trace, smul_eq_mul]
      have h1 : (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ).trace = 4 := by
        change (1 : Matrix (Fin 4) (Fin 4) ℂ).trace = 4
        simp [Matrix.trace]
      rw [h1]; norm_num
    have hJ_eq : choiMatrix N = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) := by
      have hD0 : ∀ i : Fin (2 * 2), hsub.isHermitian.eigenvalues i = 0 := by
        have hsum := congrArg Complex.re hsub.isHermitian.trace_eq_sum_eigenvalues
        rw [htr0, Complex.zero_re] at hsum
        simp only [Complex.re_sum, Complex.ofReal_re] at hsum
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hsub.eigenvalues_nonneg k)).mp
          hsum.symm i (Finset.mem_univ i)
      have hzero : choiMatrix N - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) = 0 := by
        have hspec := hsub.isHermitian.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hspec
        have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hsub.isHermitian.eigenvalues) =
            (0 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.zero_apply]
            rw [hD0 i]
            simp
          · simp [hij]
        rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul] at hspec
        exact hspec
      exact sub_eq_zero.mp hzero
    let e₀ : Fin 2 → ℂ := ![1, 0]
    let e₁ : Fin 2 → ℂ := ![0, 1]
    refine ⟨e₀, e₁, 0, ((1 / 2 : ℝ) : ℂ) • 1, ((1 / 2 : ℝ) : ℂ) • 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [e₀, Fin.sum_univ_two], by simp [e₁, Fin.sum_univ_two],
        by simp [e₀, e₁, Fin.sum_univ_two]⟩
    · exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by norm_num))
    · exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by norm_num))
    · rw [hhalf, sub_self]; exact Matrix.PosSemidef.zero
    · rw [hhalf, sub_self]; exact Matrix.PosSemidef.zero
    · ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    · intro X
      rw [applyMat_eq_choi, hJ_eq]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [e₀, e₁, ketBra, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · -- 0 ≤ lam < 1/2: strip λ I₄ first
    have hlam_lt : lam < 1 / 2 := lt_of_le_of_ne hlam_le hhalf
    have hc_pos : 0 < 1 - 2 * lam := by linarith
    let J' : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
      ((1 / (1 - 2 * lam) : ℝ) : ℂ) •
        (choiMatrix N - (lam : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ))
    have hJ'_psd : J'.PosSemidef :=
      (choiMatrix_sub_smul_posSemidef N le_rfl).smul
        (Complex.zero_le_real.mpr (div_nonneg zero_le_one (le_of_lt hc_pos)))
    have htr2 : ∀ i j : Fin 2,
        ∑ k : Fin 2, J' ⟨i.1 * 2 + k.1, by omega⟩ ⟨j.1 * 2 + k.1, by omega⟩ =
          if i = j then 1 else 0 := by
      have hJ_tr2 : ∀ i j : Fin 2,
          ∑ k : Fin 2, choiMatrix N ⟨i.1 * 2 + k.1, by omega⟩ ⟨j.1 * 2 + k.1, by omega⟩ =
            if i = j then 1 else 0 := by
        intro i j
        have htp := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M j i) N.tracePreserving
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply] at htp
        simp only [choiMatrix_apply]
        rw [Finset.sum_comm]
        have hrew : ∀ a : Fin N.numKraus, ∀ k : Fin 2,
            N.kraus a ⟨(i.1 * 2 + k.1) % 2, Nat.mod_lt _ (by omega)⟩ ⟨(i.1 * 2 + k.1) / 2, by omega⟩ *
            star (N.kraus a ⟨(j.1 * 2 + k.1) % 2, Nat.mod_lt _ (by omega)⟩ ⟨(j.1 * 2 + k.1) / 2, by omega⟩) =
            star (N.kraus a k j) * N.kraus a k i := by
          intro a k
          have hk : k.1 < 2 := k.2
          have h1 : (⟨(i.1 * 2 + k.1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = k := by ext; dsimp; omega
          have h2 : (⟨(i.1 * 2 + k.1) / 2, by omega⟩ : Fin 2) = i := by ext; dsimp; omega
          have h3 : (⟨(j.1 * 2 + k.1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = k := by ext; dsimp; omega
          have h4 : (⟨(j.1 * 2 + k.1) / 2, by omega⟩ : Fin 2) = j := by ext; dsimp; omega
          rw [h1, h2, h3, h4, mul_comm]
        simp_rw [hrew]
        rw [htp]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      intro i j
      simp only [J', Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hJ_tr2]
      have h1 : (∑ k : Fin 2,
          (if (⟨i.1 * 2 + k.1, by omega⟩ : Fin (2 * 2)) = ⟨j.1 * 2 + k.1, by omega⟩
           then (1 : ℂ) else 0)) = if i = j then 2 else 0 := by
        fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [h1]
      have hne : (1 - (2 : ℂ) * (lam : ℂ)) ≠ 0 := by
        have h : ((1 - 2 * lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
        simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hne]
      · simp [hij]
    let N' : QuantumChannel 2 2 := channelOfChoi J' hJ'_psd htr2
    obtain ⟨ψ₀, ψ₁, K', E₀', E₁', hON, hE₀'_psd, hE₁'_psd, htp', happly'⟩ :=
      normal_form_unstripped N'
    let K : Matrix (Fin 2) (Fin 2) ℂ := (Real.sqrt (1 - 2 * lam) : ℂ) • K'
    let E₀ : Matrix (Fin 2) (Fin 2) ℂ := ((1 - 2 * lam : ℝ) : ℂ) • E₀' + (lam : ℂ) • 1
    let E₁ : Matrix (Fin 2) (Fin 2) ℂ := ((1 - 2 * lam : ℝ) : ℂ) • E₁' + (lam : ℂ) • 1
    refine ⟨ψ₀, ψ₁, K, E₀, E₁, hON, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hE₀'_psd.smul (Complex.zero_le_real.mpr (le_of_lt hc_pos))).add
        (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hlam0))
    · exact (hE₁'_psd.smul (Complex.zero_le_real.mpr (le_of_lt hc_pos))).add
        (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hlam0))
    · have : E₀ - (lam : ℂ) • 1 = ((1 - 2 * lam : ℝ) : ℂ) • E₀' := by simp [E₀]
      rw [this]; exact hE₀'_psd.smul (Complex.zero_le_real.mpr (le_of_lt hc_pos))
    · have : E₁ - (lam : ℂ) • 1 = ((1 - 2 * lam : ℝ) : ℂ) • E₁' := by simp [E₁]
      rw [this]; exact hE₁'_psd.smul (Complex.zero_le_real.mpr (le_of_lt hc_pos))
    · have hKsq : Kᴴ * K = ((1 - 2 * lam : ℝ) : ℂ) • (K'ᴴ * K') := by
        simp only [K, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (le_of_lt hc_pos)]
      rw [hKsq]
      simp only [E₀, E₁]
      have hcomb : ((1 - 2 * lam : ℝ) : ℂ) • (K'ᴴ * K') +
          (((1 - 2 * lam : ℝ) : ℂ) • E₀' + (lam : ℂ) • 1) +
          (((1 - 2 * lam : ℝ) : ℂ) • E₁' + (lam : ℂ) • 1) =
          ((1 - 2 * lam : ℝ) : ℂ) • (K'ᴴ * K' + E₀' + E₁') + ((2 * lam : ℝ) : ℂ) • 1 := by
        ext i j; simp [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      rw [hcomb, htp']
      ext i j; simp [Complex.ofReal_sub, Complex.ofReal_mul]; ring
    · intro X
      have hN'_eq : N.applyMat X = ((1 - 2 * lam : ℝ) : ℂ) • N'.applyMat X +
          (lam : ℂ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [applyMat_eq_choi, channelOfChoi_applyMat]
        ext r s
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, J', Matrix.sub_apply]
        have hne : ((1 - 2 * lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
        have hsimp : ((1 - 2 * lam : ℝ) : ℂ) *
            ∑ i : Fin 2, ∑ j : Fin 2,
              X i j * (((1 / (1 - 2 * lam) : ℝ) : ℂ) *
                (choiMatrix N ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩ -
                  (lam : ℂ) * (if (⟨i.1 * 2 + r.1, by omega⟩ : Fin (2 * 2)) =
                    ⟨j.1 * 2 + s.1, by omega⟩ then 1 else 0))) =
            (∑ i : Fin 2, ∑ j : Fin 2,
              X i j * choiMatrix N ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩) -
            (lam : ℂ) * (X.trace * if r = s then 1 else 0) := by
          rw [Finset.mul_sum]
          have hterm : ∀ i : Fin 2,
              ((1 - 2 * lam : ℝ) : ℂ) *
                ∑ j : Fin 2,
                  X i j * (((1 / (1 - 2 * lam) : ℝ) : ℂ) *
                    (choiMatrix N ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩ -
                      (lam : ℂ) * (if (⟨i.1 * 2 + r.1, by omega⟩ : Fin (2 * 2)) =
                        ⟨j.1 * 2 + s.1, by omega⟩ then 1 else 0))) =
              (∑ j : Fin 2, X i j * choiMatrix N ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩) -
              (lam : ℂ) * (X i i * if r = s then 1 else 0) := by
            intro i
            rw [Finset.mul_sum]
            have hcancel : ∀ j : Fin 2,
                ((1 - 2 * lam : ℝ) : ℂ) * (X i j * (((1 / (1 - 2 * lam) : ℝ) : ℂ) *
                  (choiMatrix N ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩ -
                    (lam : ℂ) * (if (⟨i.1 * 2 + r.1, by omega⟩ : Fin (2 * 2)) =
                      ⟨j.1 * 2 + s.1, by omega⟩ then 1 else 0)))) =
                X i j * choiMatrix N ⟨i.1 * 2 + r.1, by omega⟩ ⟨j.1 * 2 + s.1, by omega⟩ -
                (lam : ℂ) * (X i j * if (⟨i.1 * 2 + r.1, by omega⟩ : Fin (2 * 2)) =
                  ⟨j.1 * 2 + s.1, by omega⟩ then 1 else 0) := by
              intro j
              rw [Complex.ofReal_div, Complex.ofReal_one]
              field_simp [hne]
            simp_rw [hcancel, Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 2
            fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_two]
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          rfl
        rw [hsimp]; ring
      rw [hN'_eq, happly' X]
      have hK_act : K * X * Kᴴ = ((1 - 2 * lam : ℝ) : ℂ) • (K' * X * K'ᴴ) := by
        simp only [K, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
          smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (le_of_lt hc_pos)]
      rw [hK_act, ← isOrthonormalPair_completeness hON]
      simp only [E₀, E₁, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, smul_add, add_smul, smul_smul]
      abel

end

end InfoTheory.PaperProofs.QubitHolevoStability
