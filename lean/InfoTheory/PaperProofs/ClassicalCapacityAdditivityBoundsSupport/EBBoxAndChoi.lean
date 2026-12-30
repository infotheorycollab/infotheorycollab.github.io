import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs

/-!
# Theorem 1: Universal Choi Bounds and Off-Center Entanglement-Breaking Box Criterion

Formalizes every part of Theorem 1 (`thm:eb-box`) in `paper/classical-capacity-additivity-bounds/main.tex`:
1. `thm_eb_box_choi_bounds`: sharp dimension-free Choi-spectrum bounds
   `(1 - 3R)/2 ≤ ⟨Ψ | d J_N | Ψ⟩ ≤ (1 + 3R)/2` for all `d ≥ 1` and unit `Ψ ∈ ℂ^d ⊗ ℂ^2`.
2. `thm_eb_box_choi_ppt_of_third`: `R ≤ 1/3 → (transposeOutput (choiMat N)).PosSemidef`.
3. `thm_eb_box_choi_sharpness`: sharpness of both outer bounds on the depolarizing channel `D_t`
   (`t = -R` for `R ∈ [0, 1/3]` and `t = R` for `R ∈ [0, 1]`), and NPT for `t ∈ (1/3, 1]`.
4. `thm_eb_box_off_center`: general off-center 7-outcome Pauli box criterion (`IsMeasureAndPrepare N`),
   including degenerate `w_j = 0` axes.
5. `thm_eb_box_ball_and_third`: Euclidean ball `‖c‖ + 3r ≤ 1` (including `‖c‖ = 1`),
   sharp radius `1/3`, and strong additivity of `S_min` and `χ` via `ShorEBAdditivity`.
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Helper: Adjoint Pauli expectation bounds -/

/-- If `(R I + A)` and `(R I - A)` are PSD, then `-R ‖v‖² ≤ Re ⟨v | A | v⟩ ≤ R ‖v‖²`. -/
theorem quadForm_abs_le_of_psd {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {R : ℝ}
    (hplus : ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A).PosSemidef)
    (hminus : ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosSemidef)
    (v : Fin d → ℂ) :
    |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ R * ∑ i : Fin d, Complex.normSq (v i) := by
  have hnorm : (star v ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v)).re =
      ∑ i : Fin d, Complex.normSq (v i) := by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.normSq_apply, Complex.mul_re]
  have hp : 0 ≤ (star v ⬝ᵥ (((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + A) *ᵥ v)).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hplus).2 v
    exact (Complex.le_def.mp h).1
  have hm : 0 ≤ (star v ⬝ᵥ (((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) *ᵥ v)).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hminus).2 v
    exact (Complex.le_def.mp h).1
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hnorm] at hp hm
  rw [abs_le]
  constructor <;> linarith

/-- Key algebraic identity expressing the Choi quadratic form `⟨Ψ | d J_N | Ψ⟩` in terms of
    adjoint Pauli observables `A_0, A_1, A_2` on `v_0 = conj(Ψ(·,0))`, `v_1 = conj(Ψ(·,1))`. -/
theorem unnormChoiMat_quadForm_eq {d : ℕ} (N : QuantumChannel d 2)
    (Ψ : Fin d × Fin 2 → ℂ) :
    let v₀ : Fin d → ℂ := fun i => star (Ψ (i, 0))
    let v₁ : Fin d → ℂ := fun i => star (Ψ (i, 1))
    (star Ψ ⬝ᵥ (unnormChoiMat N *ᵥ Ψ)).re =
      (1 / 2 : ℝ) * (∑ i : Fin d, (Complex.normSq (v₀ i) + Complex.normSq (v₁ i))) +
      (1 / 2 : ℝ) * ((star v₀ ⬝ᵥ (adjPauli N 2 *ᵥ v₀)).re -
        (star v₁ ⬝ᵥ (adjPauli N 2 *ᵥ v₁)).re) +
      (star v₁ ⬝ᵥ (adjPauli N 0 *ᵥ v₀)).re +
      (star v₁ ⬝ᵥ (adjPauli N 1 *ᵥ v₀)).im := by
  intro v₀ v₁
  -- Express `⟨Ψ | d J_N | Ψ⟩` directly in Kraus form:
  --   ∑_a ( |⟨0|K_a v₀⟩ + ⟨1|K_a v₁⟩|² )? Wait: let's expand via `N.applyMat (single i j 1)`.
  have hsingle : ∀ (i j : Fin d) (b c : Fin 2),
      (N.applyMat (Matrix.single i j (1 : ℂ))) b c =
        ∑ a : Fin N.numKraus, N.kraus a b i * star (N.kraus a c j) := by
    intro i j b c
    unfold QuantumChannel.applyMat
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Expand LHS in Kraus operators
  have hlhs : star Ψ ⬝ᵥ (unnormChoiMat N *ᵥ Ψ) =
      ∑ a : Fin N.numKraus,
        let w₀ := ∑ i : Fin d, N.kraus a 0 i * v₀ i
        let w₁ := ∑ i : Fin d, N.kraus a 1 i * v₁ i
        (star w₀ * w₀ + star w₁ * w₁ + star w₁ * w₀ + star w₀ * w₁) := by
    simp only [dotProduct, Matrix.mulVec, unnormChoiMat, Matrix.of_apply, Fintype.sum_prod_type,
      Pi.star_apply, hsingle]
    have hstep1 : ∑ x : Fin d, ∑ b : Fin 2, star (Ψ (x, b)) *
        ∑ y : Fin d, ∑ c : Fin 2, (∑ a : Fin N.numKraus, N.kraus a b x * star (N.kraus a c y)) * Ψ (y, c) =
        ∑ a : Fin N.numKraus, ∑ x : Fin d, ∑ b : Fin 2, ∑ y : Fin d, ∑ c : Fin 2,
          star (Ψ (x, b)) * (N.kraus a b x * star (N.kraus a c y) * Ψ (y, c)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext x; arg 2; ext b; arg 2; ext y
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext x; arg 2; ext b
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hstep1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hprod : ∀ (p q : Fin 2),
        (∑ x : Fin d, ∑ y : Fin d,
          star (Ψ (x, p)) * (N.kraus a p x * star (N.kraus a q y) * Ψ (y, q))) =
        star (∑ y : Fin d, N.kraus a q y * star (Ψ (y, q))) *
          (∑ x : Fin d, N.kraus a p x * star (Ψ (x, p))) := by
      intro p q
      simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
    dsimp only [v₀, v₁]
    rw [hprod 0 0, hprod 0 1, hprod 1 0, hprod 1 1]
    ring
  -- Expand RHS terms in Kraus operators
  have htp_aux : ∀ (v : Fin d → ℂ),
      ∑ a : Fin N.numKraus,
        (star (∑ i, N.kraus a 0 i * v i) * (∑ i, N.kraus a 0 i * v i) +
         star (∑ i, N.kraus a 1 i * v i) * (∑ i, N.kraus a 1 i * v i)) =
      ∑ i : Fin d, (Complex.normSq (v i) : ℂ) := by
    intro v
    have hquad : star v ⬝ᵥ ((∑ a : Fin N.numKraus, (N.kraus a)ᴴ * N.kraus a) *ᵥ v) =
        star v ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) := by rw [N.tracePreserving]
    rw [Matrix.one_mulVec] at hquad
    have hrhs : star v ⬝ᵥ v = ∑ i : Fin d, (Complex.normSq (v i) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]
    rw [hrhs] at hquad
    rw [← hquad]
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmul : ∀ b : Fin 2,
        star (∑ i : Fin d, N.kraus a b i * v i) * (∑ i : Fin d, N.kraus a b i * v i) =
        ∑ i : Fin d, ∑ j : Fin d, star (v i) * (star (N.kraus a b i) * N.kraus a b j * v j) := by
      intro b
      simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hmul 0, hmul 1]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Pi.star_apply, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have htp := htp_aux v₀
  have htp1 := htp_aux v₁
  have hadj : ∀ (j : Fin 3) (x y : Fin d → ℂ),
      star x ⬝ᵥ (adjPauli N j *ᵥ y) =
      ∑ a : Fin N.numKraus,
        star (N.kraus a *ᵥ x) ⬝ᵥ (pauli j *ᵥ (N.kraus a *ᵥ y)) := by
    intro j x y
    unfold adjPauli QubitOutputEntanglementBreaking.adjPauli
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc star x ⬝ᵥ (((N.kraus a)ᴴ * pauli j * N.kraus a) *ᵥ y)
        = star x ⬝ᵥ ((N.kraus a)ᴴ *ᵥ (pauli j *ᵥ (N.kraus a *ᵥ y))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star x ᵥ* (N.kraus a)ᴴ) ⬝ᵥ (pauli j *ᵥ (N.kraus a *ᵥ y)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = star (N.kraus a *ᵥ x) ⬝ᵥ (pauli j *ᵥ (N.kraus a *ᵥ y)) := by
          rw [Matrix.star_mulVec]
  rw [hlhs, hadj 2 v₀ v₀, hadj 2 v₁ v₁, hadj 0 v₁ v₀, hadj 1 v₁ v₀]
  have hre_tp0 := congr_arg Complex.re htp
  have hre_tp1 := congr_arg Complex.re htp1
  simp only [Complex.re_sum, Complex.ofReal_re] at hre_tp0 hre_tp1
  rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, Complex.re_sum, Complex.im_sum,
    Finset.sum_add_distrib, ← hre_tp0, ← hre_tp1]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pauli_0, pauli_1, pauli_2,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const, Pi.star_apply,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.sub_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im,
    Complex.one_re, Complex.one_im]
  ring

/-- **Theorem 1(1) (Sharp universal Choi-spectrum bounds):**
    For any qubit-output channel `N : M_d → M_2` (`d ≥ 1`) whose adjoint Pauli observables satisfy
    `-R I ≤ A_j ≤ R I` (`j = 1, 2, 3`), every unit vector `Ψ ∈ ℂ^d ⊗ ℂ^2` satisfies
    `(1 - 3R)/2 ≤ ⟨Ψ | d J_N | Ψ⟩ ≤ (1 + 3R)/2`. -/
theorem thm_eb_box_choi_bounds {d : ℕ} (N : QuantumChannel d 2) {R : ℝ}
    (hplus : ∀ j : Fin 3, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + adjPauli N j).PosSemidef)
    (hminus : ∀ j : Fin 3, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - adjPauli N j).PosSemidef)
    (Ψ : Fin d × Fin 2 → ℂ)
    (hΨ : ∑ p : Fin d × Fin 2, Complex.normSq (Ψ p) = 1) :
    (1 - 3 * R) / 2 ≤ (star Ψ ⬝ᵥ (unnormChoiMat N *ᵥ Ψ)).re ∧
    (star Ψ ⬝ᵥ (unnormChoiMat N *ᵥ Ψ)).re ≤ (1 + 3 * R) / 2 := by
  let v₀ : Fin d → ℂ := fun i => star (Ψ (i, 0))
  let v₁ : Fin d → ℂ := fun i => star (Ψ (i, 1))
  have hsum : ∑ i : Fin d, (Complex.normSq (v₀ i) + Complex.normSq (v₁ i)) = 1 := by
    rw [Fintype.sum_prod_type] at hΨ
    simpa [Fin.sum_univ_two, v₀, v₁, Complex.normSq_conj] using hΨ
  have hsum_split : (∑ i : Fin d, Complex.normSq (v₀ i)) + (∑ i : Fin d, Complex.normSq (v₁ i)) = 1 := by
    rw [← Finset.sum_add_distrib]; exact hsum
  have hA2_0 := quadForm_abs_le_of_psd (hplus 2) (hminus 2) v₀
  have hA2_1 := quadForm_abs_le_of_psd (hplus 2) (hminus 2) v₁
  -- Polarization for `Re ⟨v₁ | A₀ | v₀⟩ = (1/4)(⟨v₀+v₁|A₀|v₀+v₁⟩ - ⟨v₀-v₁|A₀|v₀-v₁⟩)`
  have hA0_H : (adjPauli N 0).IsHermitian := by
    have h1 := (hplus 0).isHermitian
    have h2 := (hminus 0).isHermitian
    rw [Matrix.IsHermitian] at h1 h2 ⊢
    ext i j
    have e1 := congr_fun (congr_fun h1 i) j
    have e2 := congr_fun (congr_fun h2 i) j
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_apply,
      Matrix.sub_apply] at e1 e2
    linear_combination (e1 - e2) / 2
  have hA1_H : (adjPauli N 1).IsHermitian := by
    have h1 := (hplus 1).isHermitian
    have h2 := (hminus 1).isHermitian
    rw [Matrix.IsHermitian] at h1 h2 ⊢
    ext i j
    have e1 := congr_fun (congr_fun h1 i) j
    have e2 := congr_fun (congr_fun h2 i) j
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_apply,
      Matrix.sub_apply] at e1 e2
    linear_combination (e1 - e2) / 2
  have hpol0 : (star v₁ ⬝ᵥ (adjPauli N 0 *ᵥ v₀)).re =
      (1 / 4 : ℝ) * ((star (v₀ + v₁) ⬝ᵥ (adjPauli N 0 *ᵥ (v₀ + v₁))).re -
        (star (v₀ - v₁) ⬝ᵥ (adjPauli N 0 *ᵥ (v₀ - v₁))).re) := by
    have hsym : (star v₀ ⬝ᵥ (adjPauli N 0 *ᵥ v₁)).re = (star v₁ ⬝ᵥ (adjPauli N 0 *ᵥ v₀)).re := by
      have hre := congr_arg Complex.re (hermitian_quadForm_star hA0_H v₁ v₀)
      simpa using hre.symm
    simp only [star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      Complex.add_re, Complex.sub_re, hsym]
    ring
  have hpol1 : (star v₁ ⬝ᵥ (adjPauli N 1 *ᵥ v₀)).im =
      (1 / 4 : ℝ) * ((star (v₁ - Complex.I • v₀) ⬝ᵥ (adjPauli N 1 *ᵥ (v₁ - Complex.I • v₀))).re -
        (star (v₁ + Complex.I • v₀) ⬝ᵥ (adjPauli N 1 *ᵥ (v₁ + Complex.I • v₀))).re) := by
    have hsym := hermitian_quadForm_star hA1_H v₁ v₀
    have hre_eq : (star v₀ ⬝ᵥ (adjPauli N 1 *ᵥ v₁)).re = (star v₁ ⬝ᵥ (adjPauli N 1 *ᵥ v₀)).re := by
      simpa using (congr_arg Complex.re hsym).symm
    have him_eq : (star v₀ ⬝ᵥ (adjPauli N 1 *ᵥ v₁)).im = -(star v₁ ⬝ᵥ (adjPauli N 1 *ᵥ v₀)).im := by
      simpa using (congr_arg Complex.im hsym).symm
    simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.neg_re, Complex.I_re, Complex.I_im, Complex.neg_im, hre_eq, him_eq]
    ring
  have hA0_bd : |(star v₁ ⬝ᵥ (adjPauli N 0 *ᵥ v₀)).re| ≤ R / 2 := by
    have hp := quadForm_abs_le_of_psd (hplus 0) (hminus 0) (v₀ + v₁)
    have hm := quadForm_abs_le_of_psd (hplus 0) (hminus 0) (v₀ - v₁)
    have hpar : (∑ i : Fin d, Complex.normSq ((v₀ + v₁) i)) +
        (∑ i : Fin d, Complex.normSq ((v₀ - v₁) i)) =
        2 * ∑ i : Fin d, (Complex.normSq (v₀ i) + Complex.normSq (v₁ i)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.normSq_apply]; ring
    rw [hsum, mul_one] at hpar
    rw [hpol0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have htri := abs_sub (star (v₀ + v₁) ⬝ᵥ (adjPauli N 0 *ᵥ (v₀ + v₁))).re
      (star (v₀ - v₁) ⬝ᵥ (adjPauli N 0 *ᵥ (v₀ - v₁))).re
    have hR0 : 0 ≤ R := by
      have h0 := quadForm_abs_le_of_psd (hplus 0) (hminus 0) (fun _ => 0)
      have h1 := hp
      have h2 := hm
      nlinarith [abs_nonneg (star (v₀ + v₁) ⬝ᵥ (adjPauli N 0 *ᵥ (v₀ + v₁))).re,
        abs_nonneg (star (v₀ - v₁) ⬝ᵥ (adjPauli N 0 *ᵥ (v₀ - v₁))).re]
    nlinarith
  have hA1_bd : |(star v₁ ⬝ᵥ (adjPauli N 1 *ᵥ v₀)).im| ≤ R / 2 := by
    have hp := quadForm_abs_le_of_psd (hplus 1) (hminus 1) (v₁ - Complex.I • v₀)
    have hm := quadForm_abs_le_of_psd (hplus 1) (hminus 1) (v₁ + Complex.I • v₀)
    have hpar : (∑ i : Fin d, Complex.normSq ((v₁ - Complex.I • v₀) i)) +
        (∑ i : Fin d, Complex.normSq ((v₁ + Complex.I • v₀) i)) =
        2 * ∑ i : Fin d, (Complex.normSq (v₀ i) + Complex.normSq (v₁ i)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
    rw [hsum, mul_one] at hpar
    rw [hpol1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have htri := abs_sub
      (star (v₁ - Complex.I • v₀) ⬝ᵥ (adjPauli N 1 *ᵥ (v₁ - Complex.I • v₀))).re
      (star (v₁ + Complex.I • v₀) ⬝ᵥ (adjPauli N 1 *ᵥ (v₁ + Complex.I • v₀))).re
    nlinarith [abs_nonneg (star (v₁ - Complex.I • v₀) ⬝ᵥ (adjPauli N 1 *ᵥ (v₁ - Complex.I • v₀))).re,
      abs_nonneg (star (v₁ + Complex.I • v₀) ⬝ᵥ (adjPauli N 1 *ᵥ (v₁ + Complex.I • v₀))).re]
  rw [unnormChoiMat_quadForm_eq N Ψ]
  dsimp only [v₀, v₁] at hsum hsum_split hA2_0 hA2_1 hA0_bd hA1_bd ⊢
  rw [hsum]
  rw [abs_le] at hA2_0 hA2_1 hA0_bd hA1_bd
  constructor <;> nlinarith

/-- **Theorem 1(1, PPT corollary):** If `R ≤ 1/3` and `-R I ≤ A_j ≤ R I`, then `d J_N` is PPT
    (and hence `J_N` is PPT for `d ≥ 1`). -/
theorem thm_eb_box_choi_ppt_of_third {d : ℕ} (N : QuantumChannel d 2) {R : ℝ}
    (hR3 : 3 * R ≤ 1)
    (hplus : ∀ j : Fin 3, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + adjPauli N j).PosSemidef)
    (hminus : ∀ j : Fin 3, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - adjPauli N j).PosSemidef)
    (hH : (unnormChoiMat N).IsHermitian) :
    (transposeOutput (unnormChoiMat N)).PosSemidef := by
  have htr : ∀ a c : Fin d, ∑ j : Fin 2, unnormChoiMat N (a, j) (c, j) = if a = c then 1 else 0 := by
    intro a c
    have h := QubitOutputEntanglementBreaking.trace_applyMat N (Matrix.single a c (1 : ℂ))
    have hLHS : ∑ j : Fin 2, unnormChoiMat N (a, j) (c, j) =
        (N.applyMat (Matrix.single a c (1 : ℂ))).trace := rfl
    rw [hLHS, h]
    simp [Matrix.trace, Matrix.single_apply, ite_and, eq_comm]
  rw [qubit_ppt_iff_choi_upper (unnormChoiMat N) 1 htr, one_smul]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub hH, fun Ψ => ?_⟩
  by_cases h0 : ∑ p : Fin d × Fin 2, Complex.normSq (Ψ p) = 0
  · have hΨ0 : Ψ = 0 := by
      ext p
      have hle := Finset.single_le_sum (f := fun q => Complex.normSq (Ψ q))
        (fun q _ => Complex.normSq_nonneg _) (Finset.mem_univ p)
      exact Complex.normSq_eq_zero.mp (le_antisymm (le_trans hle (le_of_eq h0)) (Complex.normSq_nonneg _))
    subst hΨ0; simp
  · have hpos : 0 < ∑ p : Fin d × Fin 2, Complex.normSq (Ψ p) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm h0)
    let nΨ := Real.sqrt (∑ p : Fin d × Fin 2, Complex.normSq (Ψ p))
    have hnΨ : 0 < nΨ := Real.sqrt_pos.mpr hpos
    let Φ : Fin d × Fin 2 → ℂ := fun p => ((1 / nΨ : ℝ) : ℂ) * Ψ p
    have hΦ : ∑ p : Fin d × Fin 2, Complex.normSq (Φ p) = 1 := by
      simp only [Φ, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
      have hsq : nΨ ^ 2 = ∑ p, Complex.normSq (Ψ p) := Real.sq_sqrt hpos.le
      have hne : nΨ ≠ 0 := hnΨ.ne'
      field_simp; nlinarith
    have hbd := (thm_eb_box_choi_bounds N hplus hminus Φ hΦ).2
    have hle1 : (star Φ ⬝ᵥ (unnormChoiMat N *ᵥ Φ)).re ≤ 1 := by linarith
    have hscale : Ψ = (nΨ : ℂ) • Φ := by
      ext p
      have hne : (nΨ : ℂ) ≠ 0 := by exact_mod_cast hnΨ.ne'
      simp only [Pi.smul_apply, smul_eq_mul, Φ]; push_cast; field_simp
    have hreal : (star Φ ⬝ᵥ ((1 - unnormChoiMat N) *ᵥ Φ)).im = 0 :=
      hermitian_quadForm_im_zero (Matrix.isHermitian_one.sub hH) Φ
    have hreΦ : 0 ≤ (star Φ ⬝ᵥ ((1 - unnormChoiMat N) *ᵥ Φ)).re := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
      have h1 : (star Φ ⬝ᵥ Φ).re = 1 := by
        rw [← hΦ]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => by simp [Complex.normSq_apply, Complex.mul_re]
      linarith
    rw [hscale, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have hΦ_eq : star Φ ⬝ᵥ ((1 - unnormChoiMat N) *ᵥ Φ) =
        ((star Φ ⬝ᵥ ((1 - unnormChoiMat N) *ᵥ Φ)).re : ℂ) := Complex.ext rfl (by simp [hreal])
    rw [hΦ_eq]
    have hnn : (0 : ℝ) ≤ nΨ * (nΨ * (star Φ ⬝ᵥ ((1 - unnormChoiMat N) *ᵥ Φ)).re) := by
      positivity
    exact_mod_cast hnn

/-! ### Theorem 1(2): General Off-Center 7-Outcome Pauli Box Criterion -/

/-- Directional adjoint Pauli observable `u · A = ∑_k u_k A_k`. -/
def dirAdjPauli {d : ℕ} (N : QuantumChannel d 2) (u : Fin 3 → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ k : Fin 3, (u k : ℂ) • adjPauli N k

/-- Box width denominator `t_j(c, u_j) = √(1 - ‖c‖² + (u_j·c)²) - |u_j·c|`. -/
def boxRadius (c u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (1 - normSq3 c + (dot3 u c) ^ 2) - |dot3 u c|

/-- For `‖c‖² < 1`, `boxRadius c u > 0`. -/
theorem boxRadius_pos {c u : Fin 3 → ℝ} (hc : normSq3 c < 1) : 0 < boxRadius c u := by
  unfold boxRadius
  have h1 : |dot3 u c| ^ 2 < 1 - normSq3 c + (dot3 u c) ^ 2 := by
    rw [sq_abs]; linarith
  have h2 : |dot3 u c| < Real.sqrt (1 - normSq3 c + (dot3 u c) ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg (dot3 u c))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  linarith

/-- Helper: `x ↦ √(1 - ‖c‖² + x²) - x` is decreasing on `[0, ‖c‖]`, so `boxRadius c u ≥ 1 - ‖c‖`
    when `‖u‖ = 1` and `‖c‖ < 1`. -/
theorem boxRadius_ge_one_sub_norm {c u : Fin 3 → ℝ} (hc : normSq3 c < 1) (hu : normSq3 u = 1) :
    1 - norm3 c ≤ boxRadius c u := by
  unfold boxRadius
  have hcs : (dot3 u c) ^ 2 ≤ normSq3 c := by
    have h : (dot3 u c) ^ 2 ≤ normSq3 u * normSq3 c := by
      unfold normSq3 dot3
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (u 0 * c 1 - u 1 * c 0),
        sq_nonneg (u 0 * c 2 - u 2 * c 0), sq_nonneg (u 1 * c 2 - u 2 * c 1)]
    rwa [hu, one_mul] at h
  have habs : |dot3 u c| ≤ norm3 c := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt hcs
  -- Equivalent to `1 - ‖c‖ + |u·c| ≤ √(1 - ‖c‖² + (u·c)²)`
  have hc1 : norm3 c < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (normSq3_nonneg c) hc
  have hnn : 0 ≤ 1 - norm3 c + |dot3 u c| := by linarith [abs_nonneg (dot3 u c)]
  have hsq : (1 - norm3 c + |dot3 u c|) ^ 2 ≤ 1 - normSq3 c + (dot3 u c) ^ 2 := by
    rw [← norm3_sq c, ← sq_abs (dot3 u c)]
    nlinarith [norm3_nonneg c, abs_nonneg (dot3 u c), habs, hc1]
  have hle : 1 - norm3 c + |dot3 u c| ≤ Real.sqrt (1 - normSq3 c + (dot3 u c) ^ 2) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-- **Theorem 1(2) (Off-center 7-outcome Pauli box criterion):**
    If `‖c‖² < 1`, `{u₁, u₂, u₃}` is an orthonormal frame in `ℝ³`, `w_j ≥ 0` satisfy
    `-w_j I ≤ u_j · A - (u_j · c) I ≤ w_j I`, and `∑_j w_j / t_j ≤ 1`, then `N` is a
    measure-and-prepare channel with at most 7 outcomes (`IsMeasureAndPrepare N`). -/
theorem thm_eb_box_off_center {d : ℕ} (N : QuantumChannel d 2)
    (c : Fin 3 → ℝ) (hc : normSq3 c < 1)
    (u : Fin 3 → Fin 3 → ℝ)
    (hu_ortho : ∀ i j : Fin 3, dot3 (u i) (u j) = if i = j then 1 else 0)
    (w : Fin 3 → ℝ) (hw : ∀ j : Fin 3, 0 ≤ w j)
    (hplus : ∀ j : Fin 3,
      ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).PosSemidef)
    (hminus : ∀ j : Fin 3,
      ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).PosSemidef)
    (hbox : ∑ j : Fin 3, w j / boxRadius c (u j) ≤ 1) :
    IsMeasureAndPrepare N := by
  -- Define the 7 outcomes indexed by `Fin 7`:
  -- 0, 1: j = 0 (+, -); 2, 3: j = 1 (+, -); 4, 5: j = 2 (+, -); 6: center outcome E₀.
  let t : Fin 3 → ℝ := fun j => boxRadius c (u j)
  have ht_pos : ∀ j, 0 < t j := fun j => boxRadius_pos hc
  let p : Fin 3 → ℝ := fun j => w j / t j
  have hp_nn : ∀ j, 0 ≤ p j := fun j => div_nonneg (hw j) (ht_pos j).le
  let s : ℝ := ∑ j : Fin 3, p j
  have hs_le : s ≤ 1 := hbox
  -- Effects for each axis `j` and sign `±1`:
  let effAxis (j : Fin 3) (sgn : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
    if w j = 0 then 0
    else ((1 / (2 * t j) : ℝ) : ℂ) •
      ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (sgn : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1))
  let eff0 : Matrix (Fin d) (Fin d) ℂ := ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  -- Prepared Bloch vectors: `c ± t_j u_j` (and `c` for outcome 6)
  let vAxis (j : Fin 3) (sgn : ℝ) : Fin 3 → ℝ := fun k => c k + sgn * t j * u j k
  have hvAxis_le : ∀ j sgn, sgn = 1 ∨ sgn = -1 → normSq3 (vAxis j sgn) ≤ 1 := by
    intro j sgn hsgn
    have hu1 : normSq3 (u j) = 1 := by simpa [normSq3] using hu_ortho j j
    have hcalc : normSq3 (vAxis j sgn) =
        normSq3 c + 2 * sgn * t j * dot3 (u j) c + (t j) ^ 2 := by
      have h1 : normSq3 (vAxis j sgn) =
          normSq3 c + 2 * sgn * t j * dot3 (u j) c + sgn ^ 2 * (t j) ^ 2 * normSq3 (u j) := by
        unfold normSq3 dot3 vAxis
        simp only [Fin.sum_univ_three]
        ring
      rw [h1, hu1, mul_one]
      rcases hsgn with rfl | rfl <;> ring
    rw [hcalc]
    have ht_eq : (t j + |dot3 (u j) c|) ^ 2 = 1 - normSq3 c + (dot3 (u j) c) ^ 2 := by
      have h : t j + |dot3 (u j) c| = Real.sqrt (1 - normSq3 c + (dot3 (u j) c) ^ 2) := by
        unfold t boxRadius; ring
      rw [h, Real.sq_sqrt (by linarith [sq_nonneg (dot3 (u j) c)])]
    have habs : sgn * dot3 (u j) c ≤ |dot3 (u j) c| := by
      rcases hsgn with rfl | rfl
      · simpa using le_abs_self (dot3 (u j) c)
      · simpa using neg_le_abs (dot3 (u j) c)
    nlinarith [ht_pos j, sq_abs (dot3 (u j) c)]
  let σAxis (j : Fin 3) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : DensityMatrix 2 :=
    ⟨qubitFromBloch (vAxis j sgn), (qubitFromBloch_posSemidef_iff _).mpr (hvAxis_le j sgn hsgn),
      qubitFromBloch_trace _⟩
  let σ0 : DensityMatrix 2 :=
    ⟨qubitFromBloch c, (qubitFromBloch_posSemidef_iff c).mpr hc.le, qubitFromBloch_trace c⟩
  let E : Fin 7 → Matrix (Fin d) (Fin d) ℂ
    | 0 => effAxis 0 1
    | 1 => effAxis 0 (-1)
    | 2 => effAxis 1 1
    | 3 => effAxis 1 (-1)
    | 4 => effAxis 2 1
    | 5 => effAxis 2 (-1)
    | 6 => eff0
  let σ : Fin 7 → DensityMatrix 2
    | 0 => σAxis 0 1 (Or.inl rfl)
    | 1 => σAxis 0 (-1) (Or.inr rfl)
    | 2 => σAxis 1 1 (Or.inl rfl)
    | 3 => σAxis 1 (-1) (Or.inr rfl)
    | 4 => σAxis 2 1 (Or.inl rfl)
    | 5 => σAxis 2 (-1) (Or.inr rfl)
    | 6 => σ0
  refine ⟨7, E, σ, ?_, ?_, ?_⟩
  · -- 1. All 7 effects are PSD
    intro i
    have heff_psd : ∀ j, (effAxis j 1).PosSemidef ∧ (effAxis j (-1)).PosSemidef := by
      intro j
      dsimp only [effAxis]
      split_ifs with hw0
      · exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
      · have hc_nn : (0 : ℂ) ≤ ((1 / (2 * t j) : ℝ) : ℂ) := by
          have hpos : (0 : ℝ) < t j := ht_pos j
          exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (2 * t j))
        refine ⟨?_, ?_⟩
        · simpa [one_smul] using (hplus j).smul hc_nn
        · have hsub : (w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
              ((-1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1) =
              (w j : ℂ) • 1 - (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1) := by
            ext a b; simp; ring
          rw [hsub]
          exact (hminus j).smul hc_nn
    fin_cases i
    · exact (heff_psd 0).1
    · exact (heff_psd 0).2
    · exact (heff_psd 1).1
    · exact (heff_psd 1).2
    · exact (heff_psd 2).1
    · exact (heff_psd 2).2
    · have h1s : (0 : ℂ) ≤ ((1 - s : ℝ) : ℂ) := by exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - s)
      exact Matrix.PosSemidef.one.smul h1s
  · -- 2. Effects sum to 1
    have hpair : ∀ j : Fin 3, effAxis j 1 + effAxis j (-1) = (p j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      intro j
      dsimp only [effAxis, p]
      split_ifs with hw0
      · simp [hw0]
      · ext a b
        have htne : (t j : ℂ) ≠ 0 := by exact_mod_cast (ht_pos j).ne'
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
        push_cast; field_simp; ring
    rw [Fin.sum_univ_seven]
    simp only [E]
    have hsum7 : effAxis 0 1 + effAxis 0 (-1) + effAxis 1 1 + effAxis 1 (-1) +
        effAxis 2 1 + effAxis 2 (-1) + eff0 =
        (effAxis 0 1 + effAxis 0 (-1)) + (effAxis 1 1 + effAxis 1 (-1)) +
        (effAxis 2 1 + effAxis 2 (-1)) + eff0 := by abel
    rw [hsum7, hpair 0, hpair 1, hpair 2]
    ext a b
    simp only [eff0, s, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  · -- 3. Exact measure-and-prepare reconstruction `N(ρ) = ∑_i Tr(ρ E_i) σ_i`
    intro ρ
    -- Orthonormal frame completeness: `∑_j (u_j · x) u_j = x` (by Gram matrix `Uᵀ U = I_3 → U Uᵀ = I_3`)
    let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => u i j
    have hUUT : U * Uᵀ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
      exact hu_ortho i j
    have hUTU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUUT
    have hframe : ∀ (x : Fin 3 → ℂ) (k : Fin 3),
        ∑ j : Fin 3, (u j k : ℂ) * (∑ l : Fin 3, (u j l : ℂ) * x l) = x k := by
      intro x k
      calc ∑ j : Fin 3, (u j k : ℂ) * (∑ l : Fin 3, (u j l : ℂ) * x l)
          = ∑ l : Fin 3, (∑ j : Fin 3, (u j k : ℂ) * (u j l : ℂ)) * x l := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ l : Fin 3, (((Uᵀ * U) k l : ℝ) : ℂ) * x l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            congr 1; simp [U, Matrix.mul_apply]
        _ = x k := by
            simp [hUTU, Matrix.one_apply, apply_ite]
    -- When `w j = 0`, `dirAdjPauli N (u j) - (u_j · c) I = 0`!
    have hw0_eq : ∀ j : Fin 3, w j = 0 →
        dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      intro j hwj
      have hp0 := hplus j
      have hm0 := hminus j
      rw [hwj] at hp0 hm0
      simp only [Complex.ofReal_zero, zero_smul, zero_add, zero_sub] at hp0 hm0
      -- Both `D` and `-D` are PSD, so `D = 0`
      set D := dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
      have hquad0 : ∀ v : Fin d → ℂ, star v ⬝ᵥ (D *ᵥ v) = 0 := by
        intro v
        have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp0).2 v
        have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm0).2 v
        simp only [Matrix.neg_mulVec, dotProduct_neg] at h2
        exact le_antisymm (neg_nonneg.mp h2) h1
      -- Polarize `⟨v | D | v⟩ = 0` for all `v` to get `D = 0`
      ext a b
      have hH := hp0.isHermitian
      have hDab : D a b = star (Pi.single a (1 : ℂ)) ⬝ᵥ (D *ᵥ Pi.single b (1 : ℂ)) := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hDab]
      -- Standard complex polarization: 4 ⟨x|D|y⟩ = ⟨x+y|D|x+y⟩ - ⟨x-y|D|x-y⟩ - i⟨x+iy|D|x+iy⟩ + i⟨x-iy|D|x-iy⟩
      let x : Fin d → ℂ := Pi.single a (1 : ℂ)
      let y : Fin d → ℂ := Pi.single b (1 : ℂ)
      have hpol : (4 : ℂ) * (star x ⬝ᵥ (D *ᵥ y)) =
          (star (x + y) ⬝ᵥ (D *ᵥ (x + y))) - (star (x - y) ⬝ᵥ (D *ᵥ (x - y))) -
          Complex.I * (star (x + Complex.I • y) ⬝ᵥ (D *ᵥ (x + Complex.I • y))) +
          Complex.I * (star (x - Complex.I • y) ⬝ᵥ (D *ᵥ (x - Complex.I • y))) := by
        simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I,
          Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
          add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        ring_nf; simp [Complex.I_sq]; ring
      rw [hquad0 (x + y), hquad0 (x - y), hquad0 (x + Complex.I • y), hquad0 (x - Complex.I • y)] at hpol
      simp only [sub_zero, mul_zero, add_zero] at hpol
      exact (mul_eq_zero.mp hpol).resolve_left (by norm_num)
    -- Compute pair contribution `(ρ * effAxis j 1).trace • σ_+ + (ρ * effAxis j (-1)).trace • σ_-`
    have hpair_out : ∀ j : Fin 3,
        (ρ * effAxis j 1).trace • (σAxis j 1 (Or.inl rfl)).mat +
        (ρ * effAxis j (-1)).trace • (σAxis j (-1) (Or.inr rfl)).mat =
        ((p j : ℂ) * ρ.trace) • qubitFromBloch c +
        (1 / 2 : ℂ) • (∑ k : Fin 3,
          ((ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace * (u j k : ℂ)) • pauli k) := by
      intro j
      dsimp only [effAxis, σAxis, p, vAxis]
      split_ifs with hw0
      · rw [hw0, hw0_eq j hw0]
        simp
      · have htne : (t j : ℂ) ≠ 0 := by exact_mod_cast (ht_pos j).ne'
        set Δ := (ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace
        have htr_p : (ρ * (((1 / (2 * t j) : ℝ) : ℂ) •
            ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
              ((1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)))).trace =
            (1 / (2 * (t j : ℂ))) * ((w j : ℂ) * ρ.trace + Δ) := by
          simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
            Matrix.trace_add, smul_eq_mul, Δ]
          push_cast; ring
        have htr_m : (ρ * (((1 / (2 * t j) : ℝ) : ℂ) •
            ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
              ((-1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)))).trace =
            (1 / (2 * (t j : ℂ))) * ((w j : ℂ) * ρ.trace - Δ) := by
          simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
            Matrix.trace_add, smul_eq_mul, Δ]
          push_cast; ring
        rw [htr_p, htr_m]
        ext a b
        simp only [qubitFromBloch, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          smul_eq_mul, Fin.sum_univ_three]
        push_cast; field_simp; ring
    -- Combine all 7 outcomes and match Pauli expansion of `N.applyMat ρ`
    conv_lhs => rw [QubitOutputEntanglementBreaking.pauli_expansion (N.applyMat ρ)]
    simp_rw [QubitOutputEntanglementBreaking.trace_applyMat,
      QubitOutputEntanglementBreaking.trace_applyMat_mul_pauli]
    rw [Fin.sum_univ_seven]
    simp only [E, σ]
    have hgrp :
        (ρ * effAxis 0 1).trace • (σAxis 0 1 (Or.inl rfl)).mat +
        (ρ * effAxis 0 (-1)).trace • (σAxis 0 (-1) (Or.inr rfl)).mat +
        (ρ * effAxis 1 1).trace • (σAxis 1 1 (Or.inl rfl)).mat +
        (ρ * effAxis 1 (-1)).trace • (σAxis 1 (-1) (Or.inr rfl)).mat +
        (ρ * effAxis 2 1).trace • (σAxis 2 1 (Or.inl rfl)).mat +
        (ρ * effAxis 2 (-1)).trace • (σAxis 2 (-1) (Or.inr rfl)).mat +
        (ρ * eff0).trace • σ0.mat =
        ((ρ * effAxis 0 1).trace • (σAxis 0 1 (Or.inl rfl)).mat +
         (ρ * effAxis 0 (-1)).trace • (σAxis 0 (-1) (Or.inr rfl)).mat) +
        ((ρ * effAxis 1 1).trace • (σAxis 1 1 (Or.inl rfl)).mat +
         (ρ * effAxis 1 (-1)).trace • (σAxis 1 (-1) (Or.inr rfl)).mat) +
        ((ρ * effAxis 2 1).trace • (σAxis 2 1 (Or.inl rfl)).mat +
         (ρ * effAxis 2 (-1)).trace • (σAxis 2 (-1) (Or.inr rfl)).mat) +
        (ρ * eff0).trace • σ0.mat := by abel
    rw [hgrp, hpair_out 0, hpair_out 1, hpair_out 2]
    have heff0_tr : (ρ * eff0).trace = ((1 - s : ℝ) : ℂ) * ρ.trace := by
      simp [eff0, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
    rw [heff0_tr]
    have hcoeff : ∀ k : Fin 3,
        ∑ j : Fin 3, (ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace * (u j k : ℂ) =
        (ρ * adjPauli N k).trace - (c k : ℂ) * ρ.trace := by
      intro k
      have hterm : ∀ j : Fin 3,
          (ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace =
          ∑ l : Fin 3, (u j l : ℂ) * ((ρ * adjPauli N l).trace - (c l : ℂ) * ρ.trace) := by
        intro j
        unfold dirAdjPauli dot3
        simp only [Fin.sum_univ_three, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
          Complex.ofReal_add, Complex.ofReal_mul]
        ring
      simp_rw [hterm]
      have hswap : ∑ j : Fin 3, (∑ l : Fin 3, (u j l : ℂ) * ((ρ * adjPauli N l).trace - (c l : ℂ) * ρ.trace)) * (u j k : ℂ) =
          ∑ j : Fin 3, (u j k : ℂ) * (∑ l : Fin 3, (u j l : ℂ) * ((ρ * adjPauli N l).trace - (c l : ℂ) * ρ.trace)) := by
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hswap]
      exact hframe (fun l => (ρ * adjPauli N l).trace - (c l : ℂ) * ρ.trace) k
    ext a b
    have hc0 := hcoeff 0
    have hc1 := hcoeff 1
    have hc2 := hcoeff 2
    simp only [Fin.sum_univ_three] at hc0 hc1 hc2
    simp only [σ0, qubitFromBloch, s, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul]
    push_cast
    linear_combination
      -(1 / 2 : ℂ) * pauli 0 a b * hc0 -
      (1 / 2 : ℂ) * pauli 1 a b * hc1 -
      (1 / 2 : ℂ) * pauli 2 a b * hc2

/-- **Theorem 1(3a) (Euclidean ball `‖c‖ + 3r ≤ 1` → EB, including `‖c‖ = 1`):**
    If every adjoint Pauli observable satisfies `-r I ≤ A_j - c_j I ≤ r I` with `‖c‖ + 3r ≤ 1`
    and `0 ≤ r`, then `N` is entanglement breaking (`IsMeasureAndPrepare N`). -/
theorem thm_eb_box_ball {d : ℕ} (N : QuantumChannel d 2)
    (c : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r) (hball : norm3 c + 3 * r ≤ 1)
    (hplus : ∀ j : Fin 3,
      ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (adjPauli N j - (c j : ℂ) • 1)).PosSemidef)
    (hminus : ∀ j : Fin 3,
      ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (adjPauli N j - (c j : ℂ) • 1)).PosSemidef) :
    IsMeasureAndPrepare N := by
  by_cases hc1 : norm3 c = 1
  · -- Constant pure-output channel: `r = 0`, `A_j = c_j I`, 1-outcome measure-and-prepare!
    have hr0 : r = 0 := by linarith
    have hc_sq : normSq3 c = 1 := by rw [← norm3_sq, hc1, one_pow]
    let σc : DensityMatrix 2 :=
      ⟨qubitFromBloch c, (qubitFromBloch_posSemidef_iff c).mpr hc_sq.le, qubitFromBloch_trace c⟩
    refine ⟨1, fun _ => 1, fun _ => σc, fun _ => Matrix.PosSemidef.one, by simp, fun ρ => ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_one, σc]
    conv_lhs => rw [QubitOutputEntanglementBreaking.pauli_expansion (N.applyMat ρ)]
    simp_rw [QubitOutputEntanglementBreaking.trace_applyMat,
      QubitOutputEntanglementBreaking.trace_applyMat_mul_pauli]
    -- Show `adjPauli N j = (c j) • 1` from `hplus`, `hminus` with `r = 0`
    have hAj : ∀ j : Fin 3, adjPauli N j = (c j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      intro j
      have hp0 := hplus j; have hm0 := hminus j
      rw [hr0] at hp0 hm0
      simp only [Complex.ofReal_zero, zero_smul, zero_add, zero_sub] at hp0 hm0
      set D := adjPauli N j - (c j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
      have hquad0 : ∀ v : Fin d → ℂ, star v ⬝ᵥ (D *ᵥ v) = 0 := fun v => by
        have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp0).2 v
        have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm0).2 v
        simp only [Matrix.neg_mulVec, dotProduct_neg] at h2
        exact le_antisymm (neg_nonneg.mp h2) h1
      have hD0 : D = 0 := by
        ext a b
        let x : Fin d → ℂ := Pi.single a (1 : ℂ)
        let y : Fin d → ℂ := Pi.single b (1 : ℂ)
        have hDab : D a b = star x ⬝ᵥ (D *ᵥ y) := by simp [dotProduct, Matrix.mulVec, x, y, Pi.single_apply]
        rw [hDab]
        have hpol : (4 : ℂ) * (star x ⬝ᵥ (D *ᵥ y)) =
            (star (x + y) ⬝ᵥ (D *ᵥ (x + y))) - (star (x - y) ⬝ᵥ (D *ᵥ (x - y))) -
            Complex.I * (star (x + Complex.I • y) ⬝ᵥ (D *ᵥ (x + Complex.I • y))) +
            Complex.I * (star (x - Complex.I • y) ⬝ᵥ (D *ᵥ (x - Complex.I • y))) := by
          simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I,
            Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
            add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
            dotProduct_smul, smul_eq_mul]
          ring_nf; simp [Complex.I_sq]; ring
        rw [hquad0 (x + y), hquad0 (x - y), hquad0 (x + Complex.I • y), hquad0 (x - Complex.I • y)] at hpol
        simp only [sub_zero, mul_zero, add_zero] at hpol
        exact (mul_eq_zero.mp hpol).resolve_left (by norm_num)
      exact sub_eq_zero.mp hD0
    simp_rw [hAj, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [qubitFromBloch, Fin.sum_univ_three] <;> ring
  · -- Standard case `‖c‖ < 1`: apply `thm_eb_box_off_center` with standard basis `e_j`
    have hc_lt : norm3 c < 1 := lt_of_le_of_ne (by linarith) hc1
    have hc_sq : normSq3 c < 1 := by
      rw [← norm3_sq]; nlinarith [norm3_nonneg c]
    let e : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0
    have he_ortho : ∀ i j : Fin 3, dot3 (e i) (e j) = if i = j then 1 else 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [dot3, e, Fin.sum_univ_three]
    have hdir : ∀ j : Fin 3, dirAdjPauli N (e j) = adjPauli N j := by
      intro j; fin_cases j <;> simp [dirAdjPauli, e, Fin.sum_univ_three]
    have hdot : ∀ j : Fin 3, dot3 (e j) c = c j := by
      intro j; fin_cases j <;> simp [dot3, e, Fin.sum_univ_three]
    refine thm_eb_box_off_center N c hc_sq e he_ortho (fun _ => r) (fun _ => hr)
      (fun j => by rw [hdir j, hdot j]; exact hplus j)
      (fun j => by rw [hdir j, hdot j]; exact hminus j) ?_
    have hrad : ∀ j : Fin 3, 1 - norm3 c ≤ boxRadius c (e j) := fun j =>
      boxRadius_ge_one_sub_norm hc_sq (by simpa [normSq3] using he_ortho j j)
    have hpos : 0 < 1 - norm3 c := by linarith
    have hterm : ∀ j : Fin 3, r / boxRadius c (e j) ≤ r / (1 - norm3 c) := fun j =>
      div_le_div_of_nonneg_left hr hpos (hrad j)
    calc ∑ j : Fin 3, r / boxRadius c (e j)
        ≤ ∑ _j : Fin 3, r / (1 - norm3 c) := Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * r / (1 - norm3 c) := by simp [Fin.sum_univ_three]; ring
      _ ≤ 1 := by rw [div_le_one hpos]; linarith

/-- **Theorem 1(3b) (Sharp radius-1/3 strong additivity via Shor 2002):**
    If `-R I ≤ A_j ≤ R I` with `0 ≤ R ≤ 1/3`, then `N` is entanglement breaking, and under
    `ShorEBAdditivity`, `δ(N, M) = 0` and `χ(N^{⊗ n}) = n χ(N)` for every finite-dimensional
    partner `M`. -/
theorem thm_eb_box_radius_third_strong_additivity {d e₁ e₂ : ℕ}
    (hShor : ShorEBAdditivity)
    (N : QuantumChannel d 2) (M : QuantumChannel e₁ e₂) {R : ℝ}
    (hR0 : 0 ≤ R) (hR3 : 3 * R ≤ 1)
    (hplus : ∀ j : Fin 3, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + adjPauli N j).PosSemidef)
    (hminus : ∀ j : Fin 3, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - adjPauli N j).PosSemidef) :
    IsMeasureAndPrepare N ∧
    additivityGap N M = 0 ∧
    (∀ n : ℕ, 0 < n → holevoInfoN N n = (n : ℝ) * holevoInfoN N 1) := by
  have hEB : IsMeasureAndPrepare N := by
    refine thm_eb_box_ball N (fun _ => 0) R hR0 ?_
      (fun j => by simpa using hplus j) (fun j => by simpa using hminus j)
    have h0 : norm3 (fun _ => 0) = 0 := by simp [norm3, normSq3, dot3]
    linarith
  exact ⟨hEB, hShor N M hEB⟩

/-- **Theorem 1(1 & 3, sharpness on depolarizing channels `D_t`):**
    The unnormalized Choi matrix `2 J_{D_t}` of `depolMap t` has:
    - Bell-state expectation `(1 + 3t)/2` (attaining the upper bound at `t = R` and lower bound at `t = -R`);
    - `|01⟩`-expectation `(1 - t)/2`;
    - Partial-transpose Bell expectation `(1 - 3t)/2 < 0` for all `t > 1/3` (proving NPT / non-EB). -/
theorem thm_eb_box_depol_sharpness (t : ℝ) :
    let J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p q => (depolMap t (Matrix.single p.1 q.1 (1 : ℂ))) p.2 q.2
    let bell : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    let singlet : Fin 2 × Fin 2 → ℂ := fun p =>
      if p = (0, 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else if p = (1, 0) then ((-1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    let e01 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else 0
    (star bell ⬝ᵥ (J *ᵥ bell)).re = (1 + 3 * t) / 2 ∧
    (star e01 ⬝ᵥ (J *ᵥ e01)).re = (1 - t) / 2 ∧
    (star singlet ⬝ᵥ (transposeOutput J *ᵥ singlet)).re = (1 - 3 * t) / 2 ∧
    (1 / 3 < t → ¬ (transposeOutput J).PosSemidef) := by
  intro J bell singlet e01
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : (star bell ⬝ᵥ (J *ᵥ bell)).re = (1 + 3 * t) / 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      bell, J, depolMap, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.single, Matrix.trace, Pi.star_apply, smul_eq_mul]
    norm_num
    field_simp
    rw [hsq2]; ring
  have h2 : (star e01 ⬝ᵥ (J *ᵥ e01)).re = (1 - t) / 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      e01, J, depolMap, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.single, Matrix.trace, Pi.star_apply, smul_eq_mul]
    norm_num
    ring
  have h3 : (star singlet ⬝ᵥ (transposeOutput J *ᵥ singlet)).re = (1 - 3 * t) / 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      singlet, transposeOutput, J, depolMap, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.single, Matrix.trace, Pi.star_apply, smul_eq_mul]
    norm_num
    field_simp
    rw [hsq2]; ring
  refine ⟨h1, h2, h3, fun ht hpsd => ?_⟩
  have hnn := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 singlet)).1
  rw [h3, Complex.zero_re] at hnn
  linarith

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
