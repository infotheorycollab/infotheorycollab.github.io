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

/-- **Theorem 1(2a) (Off-center 6-outcome Pauli box criterion, eq. (4)):**
    If `‖c‖² < 1`, `{u₁, u₂, u₃}` is an orthonormal frame in `ℝ³`, `w_j ≥ 0` satisfy
    `-w_j I ≤ u_j · A - (u_j · c) I ≤ w_j I`, and `∑_j w_j / t_j ≤ 1`, then `N` is a
    measure-and-prepare channel with at most six outcomes (`IsMeasureAndPrepareLe 6 N`). -/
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
    IsMeasureAndPrepareLe 6 N := by
  let t : Fin 3 → ℝ := fun j => boxRadius c (u j)
  have ht_pos : ∀ j, 0 < t j := fun j => boxRadius_pos hc
  -- Helper: when `w j = 0`, `dirAdjPauli N (u j) - (u_j · c) I = 0`
  have hw0_eq : ∀ j : Fin 3, w j = 0 →
      dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
    intro j hwj
    have hp0 := hplus j; have hm0 := hminus j
    rw [hwj] at hp0 hm0
    simp only [Complex.ofReal_zero, zero_smul, zero_add, zero_sub] at hp0 hm0
    set D := dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    have hquad0 : ∀ v : Fin d → ℂ, star v ⬝ᵥ (D *ᵥ v) = 0 := fun v => by
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp0).2 v
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm0).2 v
      simp only [Matrix.neg_mulVec, dotProduct_neg] at h2
      exact le_antisymm (neg_nonneg.mp h2) h1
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
  -- Orthonormal frame completeness: `∑_j (u_j · x) u_j = x`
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
      _ = x k := by simp [hUTU, Matrix.one_apply, apply_ite]
  have hcoeff : ∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (k : Fin 3),
      ∑ j : Fin 3, (ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace * (u j k : ℂ) =
      (ρ * adjPauli N k).trace - (c k : ℂ) * ρ.trace := by
    intro ρ k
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
        ∑ j : Fin 3, (u j k : ℂ) * (∑ l : Fin 3, (u j l : ℂ) * ((ρ * adjPauli N l).trace - (c l : ℂ) * ρ.trace)) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hswap]
    exact hframe (fun l => (ρ * adjPauli N l).trace - (c l : ℂ) * ρ.trace) k
  set σsum : ℝ := ∑ j : Fin 3, w j / t j
  have hσ_nn : 0 ≤ σsum := Finset.sum_nonneg fun j _ => div_nonneg (hw j) (ht_pos j).le
  by_cases hσ0 : σsum = 0
  · -- Degenerate constant channel (`w_1 = w_2 = w_3 = 0`): 1 outcome ≤ 6!
    have hw_all0 : ∀ j : Fin 3, w j = 0 := by
      intro j
      have hle := Finset.single_le_sum (f := fun k => w k / t k)
        (fun k _ => div_nonneg (hw k) (ht_pos k).le) (Finset.mem_univ j)
      have hdiv0 : w j / t j = 0 := le_antisymm (le_trans hle (le_of_eq hσ0)) (div_nonneg (hw j) (ht_pos j).le)
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (ht_pos j).ne'
    let σc : DensityMatrix 2 :=
      ⟨qubitFromBloch c, (qubitFromBloch_posSemidef_iff c).mpr hc.le, qubitFromBloch_trace c⟩
    refine ⟨1, by norm_num, fun _ => 1, fun _ => σc, fun _ => Matrix.PosSemidef.one, by simp, fun ρ => ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_one, σc]
    conv_lhs => rw [QubitOutputEntanglementBreaking.pauli_expansion (N.applyMat ρ)]
    simp_rw [QubitOutputEntanglementBreaking.trace_applyMat,
      QubitOutputEntanglementBreaking.trace_applyMat_mul_pauli]
    have htr_c : ∀ k : Fin 3, (ρ * adjPauli N k).trace = (c k : ℂ) * ρ.trace := by
      intro k
      have hk := hcoeff ρ k
      have hzero : ∑ j : Fin 3, (ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace * (u j k : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hw0_eq j (hw_all0 j), Matrix.mul_zero, Matrix.trace_zero, zero_mul]
      rw [hzero] at hk
      exact sub_eq_zero.mp hk.symm
    ext a b
    simp only [qubitFromBloch, Fin.sum_univ_three, htr_c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · -- Active-axis reallocation: `p_j = (w_j / t_j) / σsum`, `τ_j = σsum * t_j ≤ t_j`, 6 outcomes!
    have hσ_pos : 0 < σsum := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
    have hσ_le : σsum ≤ 1 := hbox
    let p : Fin 3 → ℝ := fun j => (w j / t j) / σsum
    let τ : Fin 3 → ℝ := fun j => σsum * t j
    have hτ_pos : ∀ j, 0 < τ j := fun j => mul_pos hσ_pos (ht_pos j)
    have hτ_le : ∀ j, τ j ≤ t j := fun j => by
      dsimp only [τ]; nlinarith [ht_pos j]
    let effAxis (j : Fin 3) (sgn : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
      if w j = 0 then 0
      else ((1 / (2 * τ j) : ℝ) : ℂ) •
        ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (sgn : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1))
    let vAxis (j : Fin 3) (sgn : ℝ) : Fin 3 → ℝ := fun k => c k + sgn * τ j * u j k
    have hvAxis_le : ∀ j sgn, sgn = 1 ∨ sgn = -1 → normSq3 (vAxis j sgn) ≤ 1 := by
      intro j sgn hsgn
      have hu1 : normSq3 (u j) = 1 := by simpa [normSq3] using hu_ortho j j
      have hcalc : normSq3 (vAxis j sgn) =
          normSq3 c + 2 * sgn * τ j * dot3 (u j) c + (τ j) ^ 2 := by
        have h1 : normSq3 (vAxis j sgn) =
            normSq3 c + 2 * sgn * τ j * dot3 (u j) c + sgn ^ 2 * (τ j) ^ 2 * normSq3 (u j) := by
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
      nlinarith [hτ_pos j, hτ_le j, ht_pos j, sq_abs (dot3 (u j) c), abs_nonneg (dot3 (u j) c)]
    let σAxis (j : Fin 3) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : DensityMatrix 2 :=
      ⟨qubitFromBloch (vAxis j sgn), (qubitFromBloch_posSemidef_iff _).mpr (hvAxis_le j sgn hsgn),
        qubitFromBloch_trace _⟩
    let E : Fin 6 → Matrix (Fin d) (Fin d) ℂ
      | 0 => effAxis 0 1
      | 1 => effAxis 0 (-1)
      | 2 => effAxis 1 1
      | 3 => effAxis 1 (-1)
      | 4 => effAxis 2 1
      | 5 => effAxis 2 (-1)
    let σ : Fin 6 → DensityMatrix 2
      | 0 => σAxis 0 1 (Or.inl rfl)
      | 1 => σAxis 0 (-1) (Or.inr rfl)
      | 2 => σAxis 1 1 (Or.inl rfl)
      | 3 => σAxis 1 (-1) (Or.inr rfl)
      | 4 => σAxis 2 1 (Or.inl rfl)
      | 5 => σAxis 2 (-1) (Or.inr rfl)
    refine ⟨6, le_rfl, E, σ, ?_, ?_, ?_⟩
    · intro i
      have heff_psd : ∀ j, (effAxis j 1).PosSemidef ∧ (effAxis j (-1)).PosSemidef := by
        intro j
        dsimp only [effAxis]
        split_ifs with hw0
        · exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
        · have hc_nn : (0 : ℂ) ≤ ((1 / (2 * τ j) : ℝ) : ℂ) := by
            have hpos : (0 : ℝ) < τ j := hτ_pos j
            exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (2 * τ j))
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
    · have hpair : ∀ j : Fin 3, effAxis j 1 + effAxis j (-1) = (p j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        intro j
        dsimp only [effAxis, p, τ]
        split_ifs with hw0
        · simp [hw0]
        · ext a b
          have htne : (t j : ℂ) ≠ 0 := by exact_mod_cast (ht_pos j).ne'
          have hσne : (σsum : ℂ) ≠ 0 := by exact_mod_cast hσ_pos.ne'
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
          push_cast; field_simp; ring
      have hp_sum : p 0 + p 1 + p 2 = 1 := by
        dsimp only [p]
        have hσne : σsum ≠ 0 := hσ_pos.ne'
        have hs : w 0 / t 0 + w 1 / t 1 + w 2 / t 2 = σsum := by
          simp only [σsum, Fin.sum_univ_three]
        field_simp
        linarith
      rw [Fin.sum_univ_six]
      simp only [E]
      have hsum6 : effAxis 0 1 + effAxis 0 (-1) + effAxis 1 1 + effAxis 1 (-1) +
          effAxis 2 1 + effAxis 2 (-1) =
          (effAxis 0 1 + effAxis 0 (-1)) + (effAxis 1 1 + effAxis 1 (-1)) +
          (effAxis 2 1 + effAxis 2 (-1)) := by abel
      rw [hsum6, hpair 0, hpair 1, hpair 2]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hpc : (p 0 : ℂ) + (p 1 : ℂ) + (p 2 : ℂ) = 1 := by exact_mod_cast hp_sum
      linear_combination hpc * (1 : Matrix (Fin d) (Fin d) ℂ) a b
    · intro ρ
      have hpair_out : ∀ j : Fin 3,
          (ρ * effAxis j 1).trace • (σAxis j 1 (Or.inl rfl)).mat +
          (ρ * effAxis j (-1)).trace • (σAxis j (-1) (Or.inr rfl)).mat =
          ((p j : ℂ) * ρ.trace) • qubitFromBloch c +
          (1 / 2 : ℂ) • (∑ k : Fin 3,
            ((ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace * (u j k : ℂ)) • pauli k) := by
        intro j
        dsimp only [effAxis, σAxis, p, vAxis, τ]
        split_ifs with hw0
        · rw [hw0, hw0_eq j hw0]; simp
        · have htne : (t j : ℂ) ≠ 0 := by exact_mod_cast (ht_pos j).ne'
          have hσne : (σsum : ℂ) ≠ 0 := by exact_mod_cast hσ_pos.ne'
          set Δ := (ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace
          have htr_p : (ρ * (((1 / (2 * (σsum * t j)) : ℝ) : ℂ) •
              ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
                ((1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)))).trace =
              (1 / (2 * ((σsum : ℂ) * (t j : ℂ)))) * ((w j : ℂ) * ρ.trace + Δ) := by
            simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
              Matrix.trace_add, smul_eq_mul, Δ]
            push_cast; ring
          have htr_m : (ρ * (((1 / (2 * (σsum * t j)) : ℝ) : ℂ) •
              ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
                ((-1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)))).trace =
              (1 / (2 * ((σsum : ℂ) * (t j : ℂ)))) * ((w j : ℂ) * ρ.trace - Δ) := by
            simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
              Matrix.trace_add, smul_eq_mul, Δ]
            push_cast; ring
          rw [htr_p, htr_m]
          ext a b
          simp only [qubitFromBloch, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
            smul_eq_mul, Fin.sum_univ_three]
          push_cast; field_simp; ring
      have hp_sum : (p 0 : ℂ) + (p 1 : ℂ) + (p 2 : ℂ) = 1 := by
        have h1 : p 0 + p 1 + p 2 = 1 := by
          dsimp only [p]
          have hσne : σsum ≠ 0 := hσ_pos.ne'
          have hs : w 0 / t 0 + w 1 / t 1 + w 2 / t 2 = σsum := by
            simp only [σsum, Fin.sum_univ_three]
          field_simp; linarith
        exact_mod_cast h1
      conv_lhs => rw [QubitOutputEntanglementBreaking.pauli_expansion (N.applyMat ρ)]
      simp_rw [QubitOutputEntanglementBreaking.trace_applyMat,
        QubitOutputEntanglementBreaking.trace_applyMat_mul_pauli]
      rw [Fin.sum_univ_six]
      simp only [E, σ]
      have hgrp :
          (ρ * effAxis 0 1).trace • (σAxis 0 1 (Or.inl rfl)).mat +
          (ρ * effAxis 0 (-1)).trace • (σAxis 0 (-1) (Or.inr rfl)).mat +
          (ρ * effAxis 1 1).trace • (σAxis 1 1 (Or.inl rfl)).mat +
          (ρ * effAxis 1 (-1)).trace • (σAxis 1 (-1) (Or.inr rfl)).mat +
          (ρ * effAxis 2 1).trace • (σAxis 2 1 (Or.inl rfl)).mat +
          (ρ * effAxis 2 (-1)).trace • (σAxis 2 (-1) (Or.inr rfl)).mat =
          ((ρ * effAxis 0 1).trace • (σAxis 0 1 (Or.inl rfl)).mat +
           (ρ * effAxis 0 (-1)).trace • (σAxis 0 (-1) (Or.inr rfl)).mat) +
          ((ρ * effAxis 1 1).trace • (σAxis 1 1 (Or.inl rfl)).mat +
           (ρ * effAxis 1 (-1)).trace • (σAxis 1 (-1) (Or.inr rfl)).mat) +
          ((ρ * effAxis 2 1).trace • (σAxis 2 1 (Or.inl rfl)).mat +
           (ρ * effAxis 2 (-1)).trace • (σAxis 2 (-1) (Or.inr rfl)).mat) := by abel
      rw [hgrp, hpair_out 0, hpair_out 1, hpair_out 2]
      ext a b
      have hc0 := hcoeff ρ 0
      have hc1 := hcoeff ρ 1
      have hc2 := hcoeff ρ 2
      simp only [Fin.sum_univ_three] at hc0 hc1 hc2
      simp only [qubitFromBloch, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul]
      linear_combination
        -(1 / 2 : ℂ) * pauli 0 a b * hc0 -
        (1 / 2 : ℂ) * pauli 1 a b * hc1 -
        (1 / 2 : ℂ) * pauli 2 a b * hc2 -
        (1 / 2 : ℂ) * ρ.trace * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b +
          ((c 0 : ℂ) * pauli 0 a b + (c 1 : ℂ) * pauli 1 a b + (c 2 : ℂ) * pauli 2 a b)) * (hp_sum - 1)

/-- **Theorem 1(2b) (Shifted-center aligned box criterion, eq. (5)):**
    When `u₀` is aligned with `c` so that `c = s • u₀` (`s ∈ [0, 1)`), the strictly weaker
    condition `w₀ + √(s² + (w₁ + w₂)²) ≤ 1` implies `IsMeasureAndPrepareLe 6 N`. -/
theorem thm_eb_box_aligned {d : ℕ} (N : QuantumChannel d 2)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (u : Fin 3 → Fin 3 → ℝ)
    (hu_ortho : ∀ i j : Fin 3, dot3 (u i) (u j) = if i = j then 1 else 0)
    (w : Fin 3 → ℝ) (hw : ∀ j : Fin 3, 0 ≤ w j)
    (hplus : ∀ j : Fin 3,
      ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (dirAdjPauli N (u j) - (dot3 (u j) (fun k => s * u 0 k) : ℂ) • 1)).PosSemidef)
    (hminus : ∀ j : Fin 3,
      ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (dirAdjPauli N (u j) - (dot3 (u j) (fun k => s * u 0 k) : ℂ) • 1)).PosSemidef)
    (halign : w 0 + Real.sqrt (s ^ 2 + (w 1 + w 2) ^ 2) ≤ 1) :
    IsMeasureAndPrepareLe 6 N := by
  let c : Fin 3 → ℝ := fun k => s * u 0 k
  have hc_normSq : normSq3 c = s ^ 2 := by
    have h00 : normSq3 (u 0) = 1 := by simpa [normSq3] using hu_ortho 0 0
    unfold normSq3 dot3 c at *
    simp only [Fin.sum_univ_three] at h00 ⊢
    nlinarith
  have hc_lt : normSq3 c < 1 := by rw [hc_normSq]; nlinarith
  have hdot_c : ∀ j : Fin 3, dot3 (u j) c = if j = 0 then s else 0 := by
    intro j
    have h : dot3 (u j) c = s * dot3 (u j) (u 0) := by
      unfold dot3 c; simp only [Fin.sum_univ_three]; ring
    rw [h, hu_ortho j 0]
    split_ifs <;> ring
  by_cases hw0 : w 0 = 0
  · -- When `w₀ = 0`, `√(s² + (w₁ + w₂)²) ≤ 1` coincides with `w₁/√(1-s²) + w₂/√(1-s²) ≤ 1`!
    refine thm_eb_box_off_center N c hc_lt u hu_ortho w hw hplus hminus ?_
    have hsq : s ^ 2 + (w 1 + w 2) ^ 2 ≤ 1 := by
      have h1 : Real.sqrt (s ^ 2 + (w 1 + w 2) ^ 2) ≤ 1 := by linarith
      have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s ^ 2 + (w 1 + w 2) ^ 2)
      nlinarith [Real.sqrt_nonneg (s ^ 2 + (w 1 + w 2) ^ 2)]
    have hrad1 : boxRadius c (u 1) = Real.sqrt (1 - s ^ 2) := by
      unfold boxRadius; rw [hc_normSq, hdot_c 1]; simp
    have hrad2 : boxRadius c (u 2) = Real.sqrt (1 - s ^ 2) := by
      unfold boxRadius; rw [hc_normSq, hdot_c 2]; simp
    have hpos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    simp only [Fin.sum_univ_three, hw0, zero_div, zero_add, hrad1, hrad2, ← add_div]
    rw [div_le_one hpos]
    have hsq1 : (w 1 + w 2) ^ 2 ≤ 1 - s ^ 2 := by linarith
    have hsq2 : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
    nlinarith [hw 1, hw 2, Real.sqrt_nonneg (1 - s ^ 2)]
  · by_cases hw12 : w 1 + w 2 = 0
    · -- When `w₁ = w₂ = 0`, `w₀ + s ≤ 1` coincides with `w₀ / (1 - s) ≤ 1`!
      have hw1 : w 1 = 0 := by linarith [hw 1, hw 2]
      have hw2 : w 2 = 0 := by linarith [hw 1, hw 2]
      refine thm_eb_box_off_center N c hc_lt u hu_ortho w hw hplus hminus ?_
      have hrad0 : boxRadius c (u 0) = 1 - s := by
        unfold boxRadius
        rw [hc_normSq, hdot_c 0]
        simp [abs_of_nonneg hs0]
      simp only [Fin.sum_univ_three, hw1, hw2, zero_div, add_zero, hrad0]
      rw [div_le_one (by linarith)]
      have hss : s ≤ Real.sqrt (s ^ 2 + (w 1 + w 2) ^ 2) := by
        rw [hw12]; simp [Real.sqrt_sq hs0]
      linarith
    · -- Main case: `w₀ > 0` and `w₁ + w₂ > 0`, forcing `w₀ < 1`!
      have hw0_pos : 0 < w 0 := lt_of_le_of_ne (hw 0) (Ne.symm hw0)
      have hw12_pos : 0 < w 1 + w 2 := lt_of_le_of_ne (add_nonneg (hw 1) (hw 2)) (Ne.symm hw12)
      have hrt_pos : 0 < Real.sqrt (s ^ 2 + (w 1 + w 2) ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hw0_lt1 : w 0 < 1 := by linarith
      have h1w0_pos : 0 < 1 - w 0 := by linarith
      have hsq_align : s ^ 2 + (w 1 + w 2) ^ 2 ≤ (1 - w 0) ^ 2 := by
        have h1 : Real.sqrt (s ^ 2 + (w 1 + w 2) ^ 2) ≤ 1 - w 0 := by linarith
        have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s ^ 2 + (w 1 + w 2) ^ 2)
        nlinarith [Real.sqrt_nonneg (s ^ 2 + (w 1 + w 2) ^ 2)]
      -- Helper: when `w j = 0`, `dirAdjPauli N (u j) - (u_j · c) I = 0`
      have hwj0_eq : ∀ j : Fin 3, w j = 0 →
          dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
        intro j hwj
        have hp0 := hplus j; have hm0 := hminus j
        rw [hwj] at hp0 hm0
        simp only [Complex.ofReal_zero, zero_smul, zero_add, zero_sub] at hp0 hm0
        set D := dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
        have hquad0 : ∀ v : Fin d → ℂ, star v ⬝ᵥ (D *ᵥ v) = 0 := fun v => by
          have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp0).2 v
          have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm0).2 v
          simp only [Matrix.neg_mulVec, dotProduct_neg] at h2
          exact le_antisymm (neg_nonneg.mp h2) h1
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
      -- Frame completeness
      let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => u i j
      have hUTU : Uᵀ * U = 1 := mul_eq_one_comm.mp (by
        ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
        exact hu_ortho i j)
      have hframe : ∀ (x : Fin 3 → ℂ) (k : Fin 3),
          ∑ j : Fin 3, (u j k : ℂ) * (∑ l : Fin 3, (u j l : ℂ) * x l) = x k := by
        intro x k
        calc ∑ j : Fin 3, (u j k : ℂ) * (∑ l : Fin 3, (u j l : ℂ) * x l)
            = ∑ l : Fin 3, (∑ j : Fin 3, (u j k : ℂ) * (u j l : ℂ)) * x l := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ l : Fin 3, (((Uᵀ * U) k l : ℝ) : ℂ) * x l := by
              refine Finset.sum_congr rfl fun l _ => by congr 1; simp [U, Matrix.mul_apply]
          _ = x k := by simp [hUTU, Matrix.one_apply, apply_ite]
      have hcoeff : ∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (k : Fin 3),
          ∑ j : Fin 3, (ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace * (u j k : ℂ) =
          (ρ * adjPauli N k).trace - (c k : ℂ) * ρ.trace := by
        intro ρ k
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
            ∑ j : Fin 3, (u j k : ℂ) * (∑ l : Fin 3, (u j l : ℂ) * ((ρ * adjPauli N l).trace - (c l : ℂ) * ρ.trace)) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hswap]
        exact hframe (fun l => (ρ * adjPauli N l).trace - (c l : ℂ) * ρ.trace) k
      -- Axis 0: mass `p₀ = w₀`, effects `E_{0,±} = (1/2)(w₀ I ± (u₀·A - s I))`, preparations `± u₀`.
      -- Axes 1, 2: mass `p_j = (1 - w₀) w_j / (w₁ + w₂)`,
      --   effects `E_{j,±} = ((1-w₀)/(2(w₁+w₂))) (w_j I ± u_j·A)`,
      --   shifted preparations `v_{j,±} = (s/(1-w₀)) u₀ ± ((w₁+w₂)/(1-w₀)) u_j`.
      let eff0 (sgn : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
        (1 / 2 : ℂ) • ((w 0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (sgn : ℂ) • (dirAdjPauli N (u 0) - (dot3 (u 0) c : ℂ) • 1))
      let effT (j : Fin 3) (sgn : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
        if w j = 0 then 0
        else (((1 - w 0) / (2 * (w 1 + w 2)) : ℝ) : ℂ) •
          ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
            (sgn : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1))
      let v0 (sgn : ℝ) : Fin 3 → ℝ := fun k => sgn * u 0 k
      let vT (j : Fin 3) (sgn : ℝ) : Fin 3 → ℝ :=
        fun k => (s / (1 - w 0)) * u 0 k + sgn * ((w 1 + w 2) / (1 - w 0)) * u j k
      have hv0_le : ∀ sgn, sgn = 1 ∨ sgn = -1 → normSq3 (v0 sgn) ≤ 1 := by
        intro sgn hsgn
        have h00 : normSq3 (u 0) = 1 := by simpa [normSq3] using hu_ortho 0 0
        have h1 : normSq3 (v0 sgn) = sgn ^ 2 * normSq3 (u 0) := by
          unfold normSq3 dot3 v0; simp only [Fin.sum_univ_three]; ring
        rw [h1, h00, mul_one]; rcases hsgn with rfl | rfl <;> norm_num
      have hvT_le : ∀ j : Fin 3, j ≠ 0 → ∀ sgn, sgn = 1 ∨ sgn = -1 → normSq3 (vT j sgn) ≤ 1 := by
        intro j hj sgn hsgn
        have h00 : normSq3 (u 0) = 1 := by simpa [normSq3] using hu_ortho 0 0
        have hjj : normSq3 (u j) = 1 := by simpa [normSq3] using hu_ortho j j
        have h0j : dot3 (u 0) (u j) = 0 := by simpa [hj.symm] using hu_ortho 0 j
        have h1 : normSq3 (vT j sgn) =
            (s / (1 - w 0)) ^ 2 * normSq3 (u 0) +
            2 * (s / (1 - w 0)) * (sgn * ((w 1 + w 2) / (1 - w 0))) * dot3 (u 0) (u j) +
            (sgn * ((w 1 + w 2) / (1 - w 0))) ^ 2 * normSq3 (u j) := by
          unfold normSq3 dot3 vT; simp only [Fin.sum_univ_three]; ring
        rw [h1, h00, hjj, h0j, mul_one, mul_one, mul_zero, add_zero]
        have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hrew : (s / (1 - w 0)) ^ 2 + (sgn * ((w 1 + w 2) / (1 - w 0))) ^ 2 =
            (s ^ 2 + (w 1 + w 2) ^ 2) / (1 - w 0) ^ 2 := by
          rw [mul_pow, hsgn2, one_mul, div_pow, div_pow, add_div]
        rw [hrew, div_le_one (sq_pos_of_pos h1w0_pos)]
        exact hsq_align
      let σ0 (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : DensityMatrix 2 :=
        ⟨qubitFromBloch (v0 sgn), (qubitFromBloch_posSemidef_iff _).mpr (hv0_le sgn hsgn), qubitFromBloch_trace _⟩
      let σT (j : Fin 3) (hj : j ≠ 0) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : DensityMatrix 2 :=
        ⟨qubitFromBloch (vT j sgn), (qubitFromBloch_posSemidef_iff _).mpr (hvT_le j hj sgn hsgn), qubitFromBloch_trace _⟩
      let E : Fin 6 → Matrix (Fin d) (Fin d) ℂ
        | 0 => eff0 1
        | 1 => eff0 (-1)
        | 2 => effT 1 1
        | 3 => effT 1 (-1)
        | 4 => effT 2 1
        | 5 => effT 2 (-1)
      let σ : Fin 6 → DensityMatrix 2
        | 0 => σ0 1 (Or.inl rfl)
        | 1 => σ0 (-1) (Or.inr rfl)
        | 2 => σT 1 (by decide) 1 (Or.inl rfl)
        | 3 => σT 1 (by decide) (-1) (Or.inr rfl)
        | 4 => σT 2 (by decide) 1 (Or.inl rfl)
        | 5 => σT 2 (by decide) (-1) (Or.inr rfl)
      refine ⟨6, le_rfl, E, σ, ?_, ?_, ?_⟩
      · intro i
        have h0_psd : (eff0 1).PosSemidef ∧ (eff0 (-1)).PosSemidef := by
          have hc_nn : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have hp : eff0 1 = ((1 / 2 : ℝ) : ℂ) •
              ((w 0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
                (dirAdjPauli N (u 0) - (dot3 (u 0) c : ℂ) • 1)) := by
            ext a b; simp [eff0]; ring
          have hm : eff0 (-1) = ((1 / 2 : ℝ) : ℂ) •
              ((w 0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
                (dirAdjPauli N (u 0) - (dot3 (u 0) c : ℂ) • 1)) := by
            ext a b; simp [eff0]; ring
          rw [hp, hm]
          exact ⟨(hplus 0).smul hc_nn, (hminus 0).smul hc_nn⟩
        have hT_psd : ∀ j, (effT j 1).PosSemidef ∧ (effT j (-1)).PosSemidef := by
          intro j; dsimp only [effT]
          split_ifs with hwj
          · exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
          · have hc_nn : (0 : ℂ) ≤ (((1 - w 0) / (2 * (w 1 + w 2)) : ℝ) : ℂ) := by
              exact_mod_cast (by positivity : (0 : ℝ) ≤ (1 - w 0) / (2 * (w 1 + w 2)))
            refine ⟨?_, ?_⟩
            · have hp : (((1 - w 0) / (2 * (w 1 + w 2)) : ℝ) : ℂ) •
                  ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
                    ((1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)) =
                  (((1 - w 0) / (2 * (w 1 + w 2)) : ℝ) : ℂ) •
                  ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
                    (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)) := by
                congr 1; ext a b; simp
              rw [hp]; exact (hplus j).smul hc_nn
            · have hm : (((1 - w 0) / (2 * (w 1 + w 2)) : ℝ) : ℂ) •
                  ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
                    ((-1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)) =
                  (((1 - w 0) / (2 * (w 1 + w 2)) : ℝ) : ℂ) •
                  ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
                    (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)) := by
                congr 1; ext a b; simp; ring
              rw [hm]; exact (hminus j).smul hc_nn
        fin_cases i
        · exact h0_psd.1
        · exact h0_psd.2
        · exact (hT_psd 1).1
        · exact (hT_psd 1).2
        · exact (hT_psd 2).1
        · exact (hT_psd 2).2
      · have hp0 : eff0 1 + eff0 (-1) = (w 0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext a b; simp only [eff0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        have hpT : ∀ j : Fin 3, effT j 1 + effT j (-1) =
            (((1 - w 0) * w j / (w 1 + w 2) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          intro j; dsimp only [effT]
          split_ifs with hwj
          · simp [hwj]
          · ext a b
            have hne : ((w 1 + w 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw12_pos.ne'
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; field_simp; ring
        rw [Fin.sum_univ_six]; simp only [E]
        have hsum6 : eff0 1 + eff0 (-1) + effT 1 1 + effT 1 (-1) + effT 2 1 + effT 2 (-1) =
            (eff0 1 + eff0 (-1)) + (effT 1 1 + effT 1 (-1)) + (effT 2 1 + effT 2 (-1)) := by abel
        rw [hsum6, hp0, hpT 1, hpT 2]
        ext a b
        have hne : ((w 1 : ℂ) + (w 2 : ℂ)) ≠ 0 := by exact_mod_cast hw12_pos.ne'
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; field_simp; ring
      · intro ρ
        have h0_out : (ρ * eff0 1).trace • (σ0 1 (Or.inl rfl)).mat +
            (ρ * eff0 (-1)).trace • (σ0 (-1) (Or.inr rfl)).mat =
            ((w 0 : ℂ) * ρ.trace) • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
            (1 / 2 : ℂ) • (∑ k : Fin 3,
              ((ρ * (dirAdjPauli N (u 0) - (dot3 (u 0) c : ℂ) • 1)).trace * (u 0 k : ℂ)) • pauli k) := by
          set Δ := (ρ * (dirAdjPauli N (u 0) - (dot3 (u 0) c : ℂ) • 1)).trace
          have htr_p : (ρ * eff0 1).trace = (1 / 2 : ℂ) * ((w 0 : ℂ) * ρ.trace + Δ) := by
            simp only [eff0, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
              Matrix.trace_add, smul_eq_mul, Δ]; push_cast; ring
          have htr_m : (ρ * eff0 (-1)).trace = (1 / 2 : ℂ) * ((w 0 : ℂ) * ρ.trace - Δ) := by
            simp only [eff0, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
              Matrix.trace_add, smul_eq_mul, Δ]; push_cast; ring
          rw [htr_p, htr_m]
          ext a b
          simp only [σ0, v0, qubitFromBloch, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
            smul_eq_mul, Fin.sum_univ_three]
          push_cast; ring
        have hT_out : ∀ (j : Fin 3) (hj : j ≠ 0),
            (ρ * effT j 1).trace • (σT j hj 1 (Or.inl rfl)).mat +
            (ρ * effT j (-1)).trace • (σT j hj (-1) (Or.inr rfl)).mat =
            ((((1 - w 0) * w j / (w 1 + w 2) : ℝ) : ℂ) * ρ.trace) •
              ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
                ∑ k : Fin 3, ((s / (1 - w 0) * u 0 k : ℝ) : ℂ) • pauli k)) +
            (1 / 2 : ℂ) • (∑ k : Fin 3,
              ((ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace * (u j k : ℂ)) • pauli k) := by
          intro j hj
          dsimp only [effT, σT, vT]
          split_ifs with hwj
          · rw [hwj, hwj0_eq j hwj]; simp
          · have hne12 : ((w 1 : ℂ) + (w 2 : ℂ)) ≠ 0 := by exact_mod_cast hw12_pos.ne'
            have hne1w : (1 - (w 0 : ℂ)) ≠ 0 := by exact_mod_cast h1w0_pos.ne'
            set Δ := (ρ * (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)).trace
            have htr_p : (ρ * ((((1 - w 0) / (2 * (w 1 + w 2)) : ℝ) : ℂ) •
                ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
                  ((1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)))).trace =
                ((1 - (w 0 : ℂ)) / (2 * ((w 1 : ℂ) + (w 2 : ℂ)))) * ((w j : ℂ) * ρ.trace + Δ) := by
              simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
                Matrix.trace_add, smul_eq_mul, Δ]; push_cast; ring
            have htr_m : (ρ * ((((1 - w 0) / (2 * (w 1 + w 2)) : ℝ) : ℂ) •
                ((w j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
                  ((-1 : ℝ) : ℂ) • (dirAdjPauli N (u j) - (dot3 (u j) c : ℂ) • 1)))).trace =
                ((1 - (w 0 : ℂ)) / (2 * ((w 1 : ℂ) + (w 2 : ℂ)))) * ((w j : ℂ) * ρ.trace - Δ) := by
              simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
                Matrix.trace_add, smul_eq_mul, Δ]; push_cast; ring
            rw [htr_p, htr_m]
            ext a b
            simp only [qubitFromBloch, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
              smul_eq_mul, Fin.sum_univ_three]
            push_cast; field_simp; ring
        conv_lhs => rw [QubitOutputEntanglementBreaking.pauli_expansion (N.applyMat ρ)]
        simp_rw [QubitOutputEntanglementBreaking.trace_applyMat,
          QubitOutputEntanglementBreaking.trace_applyMat_mul_pauli]
        rw [Fin.sum_univ_six]; simp only [E, σ]
        have hgrp :
            (ρ * eff0 1).trace • (σ0 1 (Or.inl rfl)).mat +
            (ρ * eff0 (-1)).trace • (σ0 (-1) (Or.inr rfl)).mat +
            (ρ * effT 1 1).trace • (σT 1 (by decide) 1 (Or.inl rfl)).mat +
            (ρ * effT 1 (-1)).trace • (σT 1 (by decide) (-1) (Or.inr rfl)).mat +
            (ρ * effT 2 1).trace • (σT 2 (by decide) 1 (Or.inl rfl)).mat +
            (ρ * effT 2 (-1)).trace • (σT 2 (by decide) (-1) (Or.inr rfl)).mat =
            ((ρ * eff0 1).trace • (σ0 1 (Or.inl rfl)).mat +
             (ρ * eff0 (-1)).trace • (σ0 (-1) (Or.inr rfl)).mat) +
            ((ρ * effT 1 1).trace • (σT 1 (by decide) 1 (Or.inl rfl)).mat +
             (ρ * effT 1 (-1)).trace • (σT 1 (by decide) (-1) (Or.inr rfl)).mat) +
            ((ρ * effT 2 1).trace • (σT 2 (by decide) 1 (Or.inl rfl)).mat +
             (ρ * effT 2 (-1)).trace • (σT 2 (by decide) (-1) (Or.inr rfl)).mat) := by abel
        rw [hgrp, h0_out, hT_out 1 (by decide), hT_out 2 (by decide)]
        have hsum_frac : ((((1 - w 0) * w 1 / (w 1 + w 2) : ℝ) : ℂ) * ρ.trace) +
            ((((1 - w 0) * w 2 / (w 1 + w 2) : ℝ) : ℂ) * ρ.trace) =
            ((1 - (w 0 : ℂ)) * ρ.trace) := by
          have h12 : ((w 1 : ℂ) + (w 2 : ℂ)) ≠ 0 := by exact_mod_cast hw12_pos.ne'
          push_cast; field_simp
        have h1w : (1 - (w 0 : ℂ)) ≠ 0 := by exact_mod_cast h1w0_pos.ne'
        have hs_cancel : (1 - (w 0 : ℂ)) * ((s : ℂ) / (1 - (w 0 : ℂ))) = (s : ℂ) := by
          field_simp
        set Mshift : Matrix (Fin 2) (Fin 2) ℂ :=
          (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
            ∑ k : Fin 3, ((s / (1 - w 0) * u 0 k : ℝ) : ℂ) • pauli k)
        have hshift_eq : ((1 - (w 0 : ℂ)) * ρ.trace) • Mshift =
            ((1 - (w 0 : ℂ)) * ρ.trace) • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
            (1 / 2 : ℂ) • (∑ k : Fin 3, ((s : ℂ) * (u 0 k : ℂ) * ρ.trace) • pauli k) := by
          ext a b
          simp only [Mshift, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast
          linear_combination
            (1 / 2 : ℂ) * ρ.trace * (u 0 0 : ℂ) * pauli 0 a b * hs_cancel +
            (1 / 2 : ℂ) * ρ.trace * (u 0 1 : ℂ) * pauli 1 a b * hs_cancel +
            (1 / 2 : ℂ) * ρ.trace * (u 0 2 : ℂ) * pauli 2 a b * hs_cancel
        have hcomb_T :
            ((((1 - w 0) * w 1 / (w 1 + w 2) : ℝ) : ℂ) * ρ.trace) • Mshift +
            ((((1 - w 0) * w 2 / (w 1 + w 2) : ℝ) : ℂ) * ρ.trace) • Mshift =
            ((1 - (w 0 : ℂ)) * ρ.trace) • Mshift := by
          rw [← add_smul, hsum_frac]
        -- Group the three output terms and apply `hcomb_T`, `hshift_eq`, and `hcoeff`!
        have hhc0 := hcoeff ρ 0
        have hhc1 := hcoeff ρ 1
        have hhc2 := hcoeff ρ 2
        simp only [Fin.sum_univ_three, c] at hhc0 hhc1 hhc2
        ext a b
        have hm1 := congr_fun (congr_fun hcomb_T a) b
        have hm2 := congr_fun (congr_fun hshift_eq a) b
        simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hm1 hm2 ⊢
        push_cast at hhc0 hhc1 hhc2 hm1 hm2 ⊢
        linear_combination
          -(1 / 2 : ℂ) * pauli 0 a b * hhc0 -
          (1 / 2 : ℂ) * pauli 1 a b * hhc1 -
          (1 / 2 : ℂ) * pauli 2 a b * hhc2 - hm1 - hm2

/-- Existence of an orthonormal frame `{u₀, u₁, u₂}` in `ℝ³` with `c = ‖c‖ • u₀`. -/
theorem exists_orthonormal_frame_aligned (c : Fin 3 → ℝ) :
    ∃ u : Fin 3 → Fin 3 → ℝ,
      (∀ i j : Fin 3, dot3 (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ k : Fin 3, c k = norm3 c * u 0 k) := by
  by_cases hc0 : normSq3 c = 0
  · have hc_zero : c = 0 := by
      ext k
      have hle := Finset.single_le_sum (f := fun j => c j * c j) (fun j _ => mul_self_nonneg (c j)) (Finset.mem_univ k)
      exact mul_self_eq_zero.mp (le_antisymm (le_trans hle (le_of_eq hc0)) (mul_self_nonneg _))
    refine ⟨fun i j => if i = j then 1 else 0, fun i j => by fin_cases i <;> fin_cases j <;> simp [dot3, Fin.sum_univ_three], ?_⟩
    intro k; simp [hc_zero, norm3, normSq3, dot3]
  · have hpos : 0 < normSq3 c := lt_of_le_of_ne (normSq3_nonneg c) (Ne.symm hc0)
    set s := norm3 c
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    let u0 : Fin 3 → ℝ := fun k => c k / s
    have hu0 : normSq3 u0 = 1 := by
      have hsq : s ^ 2 = c 0 * c 0 + c 1 * c 1 + c 2 * c 2 := by
        have := norm3_sq c; simpa [normSq3, dot3, Fin.sum_univ_three] using this
      have hne : s ≠ 0 := hs_pos.ne'
      unfold normSq3 dot3 u0
      simp only [Fin.sum_univ_three]
      field_simp; linarith
    have hc_eq : ∀ k, c k = s * u0 k := fun k => by dsimp only [u0]; field_simp [hs_pos.ne']
    -- Pick a vector perpendicular to `u0`: if `u0 0^2 + u0 1^2 > 0`, use `(-u0 1, u0 0, 0) / √(...)`,
    -- else `u0 = (0, 0, ±1)` and use `(1, 0, 0)`. Then `u2 = u0 × u1`!
    by_cases hxy : u0 0 ^ 2 + u0 1 ^ 2 = 0
    · have h0 : u0 0 = 0 := by nlinarith [sq_nonneg (u0 0), sq_nonneg (u0 1)]
      have h1 : u0 1 = 0 := by nlinarith [sq_nonneg (u0 0), sq_nonneg (u0 1)]
      have h2 : u0 2 ^ 2 = 1 := by
        unfold normSq3 dot3 at hu0; simp only [Fin.sum_univ_three, h0, h1] at hu0; nlinarith
      let u : Fin 3 → Fin 3 → ℝ := ![u0, ![1, 0, 0], ![0, u0 2, 0]]
      refine ⟨u, ?_, hc_eq⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [u, dot3, Fin.sum_univ_three, h0, h1] <;> nlinarith
    · have hxy_pos : 0 < u0 0 ^ 2 + u0 1 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hxy)
      set t := Real.sqrt (u0 0 ^ 2 + u0 1 ^ 2)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hxy_pos
      have ht_sq : t ^ 2 = u0 0 ^ 2 + u0 1 ^ 2 := Real.sq_sqrt hxy_pos.le
      let u1 : Fin 3 → ℝ := ![-u0 1 / t, u0 0 / t, 0]
      let u2 : Fin 3 → ℝ := ![-(u0 0 * u0 2) / t, -(u0 1 * u0 2) / t, t]
      let u : Fin 3 → Fin 3 → ℝ := ![u0, u1, u2]
      refine ⟨u, ?_, hc_eq⟩
      have hu0_sq : u0 0 ^ 2 + u0 1 ^ 2 + u0 2 ^ 2 = 1 := by
        unfold normSq3 dot3 at hu0; simp only [Fin.sum_univ_three] at hu0; nlinarith
      intro i j
      have htne : t ≠ 0 := ht_pos.ne'
      fin_cases i <;> fin_cases j <;>
        (simp [u, u1, u2, dot3, Fin.sum_univ_three]; field_simp;
         (try rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]);
         (try rw [ht_sq]);
         nlinarith [hu0_sq])

/-- **Theorem 1(3a) (Sharp off-center Euclidean ball criterion, eq. (6)):**
    If every output Bloch vector lies in `B(c, r)` (encoded as `-r I ≤ u·A - (u·c) I ≤ r I`
    for all unit `u ∈ S²`) with either `s = ‖c‖ < 1` and `r + √(s² + 4r²) ≤ 1`,
    or `s = 1` and `r = 0`, then `N` is measure-and-prepare with at most six outcomes
    (`IsMeasureAndPrepareLe 6 N`). This strictly subsumes `s + 3r ≤ 1` and `R ≤ 1/3`. -/
theorem thm_eb_box_ball_sharp {d : ℕ} (N : QuantumChannel d 2)
    (c : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hball : (norm3 c < 1 ∧ r + Real.sqrt (normSq3 c + 4 * r ^ 2) ≤ 1) ∨ (norm3 c = 1 ∧ r = 0))
    (hplus : ∀ u : Fin 3 → ℝ, normSq3 u = 1 →
      ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (dirAdjPauli N u - (dot3 u c : ℂ) • 1)).PosSemidef)
    (hminus : ∀ u : Fin 3 → ℝ, normSq3 u = 1 →
      ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (dirAdjPauli N u - (dot3 u c : ℂ) • 1)).PosSemidef) :
    IsMeasureAndPrepareLe 6 N := by
  rcases hball with ⟨hs1, hsharp⟩ | ⟨hc1, hr0⟩
  · obtain ⟨u, hu_ortho, hc_eq⟩ := exists_orthonormal_frame_aligned c
    have hc_fun : c = fun k => norm3 c * u 0 k := funext hc_eq
    have halign : r + Real.sqrt (norm3 c ^ 2 + (r + r) ^ 2) ≤ 1 := by
      rw [norm3_sq]; convert hsharp using 3; ring
    refine thm_eb_box_aligned N (norm3 c) (norm3_nonneg c) hs1 u hu_ortho (fun _ => r) (fun _ => hr)
      (fun j => by rw [← hc_fun]; exact hplus (u j) (by simpa [normSq3] using hu_ortho j j))
      (fun j => by rw [← hc_fun]; exact hminus (u j) (by simpa [normSq3] using hu_ortho j j))
      halign
  · -- Constant pure-output channel: `s = 1, r = 0`, 1 outcome ≤ 6!
    have hc_sq : normSq3 c = 1 := by rw [← norm3_sq, hc1, one_pow]
    let e : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0
    have he1 : ∀ j, normSq3 (e j) = 1 := fun j => by fin_cases j <;> simp [normSq3, dot3, e, Fin.sum_univ_three]
    have hdir : ∀ j, dirAdjPauli N (e j) = adjPauli N j := fun j => by fin_cases j <;> simp [dirAdjPauli, e, Fin.sum_univ_three]
    have hdot : ∀ j, dot3 (e j) c = c j := fun j => by fin_cases j <;> simp [dot3, e, Fin.sum_univ_three]
    let σc : DensityMatrix 2 :=
      ⟨qubitFromBloch c, (qubitFromBloch_posSemidef_iff c).mpr hc_sq.le, qubitFromBloch_trace c⟩
    refine ⟨1, by norm_num, fun _ => 1, fun _ => σc, fun _ => Matrix.PosSemidef.one, by simp, fun ρ => ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_one, σc]
    conv_lhs => rw [QubitOutputEntanglementBreaking.pauli_expansion (N.applyMat ρ)]
    simp_rw [QubitOutputEntanglementBreaking.trace_applyMat,
      QubitOutputEntanglementBreaking.trace_applyMat_mul_pauli]
    have hAj : ∀ j : Fin 3, adjPauli N j = (c j : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      intro j
      have hp0 := hplus (e j) (he1 j); have hm0 := hminus (e j) (he1 j)
      rw [hdir j, hdot j, hr0] at hp0 hm0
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

/-- **Theorem 1(3a, axis-aligned ball corollary):**
    `‖c‖ + 3r ≤ 1` with `-r I ≤ A_j - c_j I ≤ r I` (`j = 1, 2, 3`) implies `IsMeasureAndPrepareLe 6 N`. -/
theorem thm_eb_box_ball {d : ℕ} (N : QuantumChannel d 2)
    (c : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r) (hball : norm3 c + 3 * r ≤ 1)
    (hplus : ∀ j : Fin 3,
      ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (adjPauli N j - (c j : ℂ) • 1)).PosSemidef)
    (hminus : ∀ j : Fin 3,
      ((r : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (adjPauli N j - (c j : ℂ) • 1)).PosSemidef) :
    IsMeasureAndPrepareLe 6 N := by
  by_cases hc1 : norm3 c = 1
  · have hr0 : r = 0 := by linarith
    have hc_sq : normSq3 c = 1 := by rw [← norm3_sq, hc1, one_pow]
    let σc : DensityMatrix 2 :=
      ⟨qubitFromBloch c, (qubitFromBloch_posSemidef_iff c).mpr hc_sq.le, qubitFromBloch_trace c⟩
    refine ⟨1, by norm_num, fun _ => 1, fun _ => σc, fun _ => Matrix.PosSemidef.one, by simp, fun ρ => ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_one, σc]
    conv_lhs => rw [QubitOutputEntanglementBreaking.pauli_expansion (N.applyMat ρ)]
    simp_rw [QubitOutputEntanglementBreaking.trace_applyMat,
      QubitOutputEntanglementBreaking.trace_applyMat_mul_pauli]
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
  · have hc_lt : norm3 c < 1 := lt_of_le_of_ne (by linarith) hc1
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
    If `-R I ≤ A_j ≤ R I` with `0 ≤ R ≤ 1/3`, then `N` is entanglement breaking with at most
    six outcomes, and under `ShorEBAdditivity` (for positive dimensions `d, e₁, e₂ > 0`),
    `δ(N, M) = 0`, `χ(N ⊗ M) = χ(N) + χ(M)`, and `χ(N^{⊗ n}) = n χ(N)` for every partner `M`. -/
theorem thm_eb_box_radius_third_strong_additivity {d e₁ e₂ : ℕ}
    (hd : 0 < d) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hShor : ShorEBAdditivity)
    (N : QuantumChannel d 2) (M : QuantumChannel e₁ e₂) {R : ℝ}
    (hR0 : 0 ≤ R) (hR3 : 3 * R ≤ 1)
    (hplus : ∀ j : Fin 3, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + adjPauli N j).PosSemidef)
    (hminus : ∀ j : Fin 3, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - adjPauli N j).PosSemidef) :
    IsMeasureAndPrepareLe 6 N ∧
    additivityGap N M = 0 ∧
    holevoInfoTensor N M = holevoInfoN N 1 + holevoInfoN M 1 ∧
    (∀ n : ℕ, 0 < n → holevoInfoN N n = (n : ℝ) * holevoInfoN N 1) := by
  have hEB6 : IsMeasureAndPrepareLe 6 N := by
    refine thm_eb_box_ball N (fun _ => 0) R hR0 ?_
      (fun j => by simpa using hplus j) (fun j => by simpa using hminus j)
    have h0 : norm3 (fun _ => 0) = 0 := by simp [norm3, normSq3, dot3]
    linarith
  exact ⟨hEB6, hShor hd he₁ he₂ N M hEB6.toMeasureAndPrepare⟩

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

/-- **Theorem 1(3, sharpness of `1/3` for entanglement breaking):**
    For every `t ∈ (1/3, 1]`, any channel `N : QuantumChannel 2 2` realizing `depolMap t`
    satisfies `maxBlochRadius N = t` and `¬ IsMeasureAndPrepare N`. -/
theorem thm_eb_box_depol_radius_and_not_eb {t : ℝ} (ht0 : 1 / 3 < t) (ht1 : t ≤ 1)
    (N : QuantumChannel 2 2) (hN : ∀ X, N.applyMat X = depolMap t X) :
    maxBlochRadius N = t ∧ ¬ IsMeasureAndPrepare N := by
  have hbloch : ∀ ρ : DensityMatrix 2, blochVec (N.applyMat ρ.mat) = fun j => t * blochVec ρ.mat j := by
    intro ρ
    ext j
    unfold blochVec
    rw [hN ρ.mat, depolMap, ρ.trace_one, one_smul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      pauli_trace_zero, smul_eq_mul, mul_zero, add_zero, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm : ∀ ρ : DensityMatrix 2, norm3 (blochVec (N.applyMat ρ.mat)) = t * norm3 (blochVec ρ.mat) := by
    intro ρ
    rw [hbloch ρ]
    unfold norm3 normSq3 dot3
    have hmul : ∑ j : Fin 3, (t * blochVec ρ.mat j) * (t * blochVec ρ.mat j) =
        t ^ 2 * ∑ j : Fin 3, blochVec ρ.mat j * blochVec ρ.mat j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq (by linarith : 0 ≤ t)]
  have hR : maxBlochRadius N = t := by
    apply le_antisymm
    · unfold maxBlochRadius
      have hne : { r : ℝ | ∃ ρ : DensityMatrix 2, r = norm3 (blochVec (N.applyMat ρ.mat)) }.Nonempty :=
        ⟨_, basisZeroDensity (by norm_num), rfl⟩
      apply csSup_le hne
      rintro _ ⟨ρ, rfl⟩
      rw [hnorm ρ]
      have hle1 : norm3 (blochVec ρ.mat) ≤ 1 := by
        have hsq : norm3 (blochVec ρ.mat) ^ 2 ≤ 1 := by rw [norm3_sq]; exact blochVec_normSq_le_one ρ
        nlinarith [norm3_nonneg (blochVec ρ.mat)]
      nlinarith
    · let ρ0 : DensityMatrix 2 := ⟨qubitFromBloch ![0, 0, 1],
        (qubitFromBloch_posSemidef_iff _).mpr (by norm_num [normSq3, dot3, Fin.sum_univ_three]),
        qubitFromBloch_trace _⟩
      have hρ0_norm : norm3 (blochVec ρ0.mat) = 1 := by
        have hb : blochVec ρ0.mat = ![0, 0, 1] := by
          ext j; fin_cases j <;> simp [ρ0, blochVec, qubitFromBloch, Matrix.trace, Matrix.mul_apply,
            Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
        rw [hb]; norm_num [norm3, normSq3, dot3, Fin.sum_univ_three]
      have hle := norm3_blochVec_le_maxBlochRadius N ρ0
      rw [hnorm ρ0, hρ0_norm, mul_one] at hle
      exact hle
  refine ⟨hR, fun hEB => ?_⟩
  have hppt := isMeasureAndPrepare_ppt hEB
  have hJ : unnormChoiMat N =
      Matrix.of fun p q : Fin 2 × Fin 2 => (depolMap t (Matrix.single p.1 q.1 (1 : ℂ))) p.2 q.2 := by
    ext p q; simp [unnormChoiMat, hN]
  rw [hJ] at hppt
  exact (thm_eb_box_depol_sharpness t).2.2.2 ht0 hppt

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
