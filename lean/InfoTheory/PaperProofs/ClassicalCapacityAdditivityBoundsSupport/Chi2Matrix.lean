import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Chi2Covariance

/-! # Operator trace for the sandwiched chi-squared ceiling -/

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

open Matrix
open scoped BigOperators Matrix Kronecker

noncomputable section

private def covarianceMatrix (C : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • ∑ i : Fin 3, ∑ j : Fin 3, (C i j : ℂ) • (pauli i ⊗ₖ pauli j)

private def inverseMarginalRoots (x : ℝ) : Fin 2 → ℝ :=
  ![1 / Real.sqrt ((1 + Real.sqrt x) / 2), 1 / Real.sqrt ((1 - Real.sqrt x) / 2)]

private def weightedPauliTrace (a b : Fin 2 → ℝ) (C : Fin 3 → Fin 3 → ℝ) : ℝ :=
  let W := Matrix.diagonal (fun i : Fin 2 × Fin 2 => ((a i.1 * b i.2 : ℝ) : ℂ))
  ((covarianceMatrix C * W) ^ 2).trace.re

private theorem weightedPauliTrace_formula (a b : Fin 2 → ℝ) (C : Fin 3 → Fin 3 → ℝ) :
    weightedPauliTrace a b C =
      (a 0 * a 1 * (b 0 * b 1) / 4) * (C 0 0 ^ 2 + C 0 1 ^ 2 + C 1 0 ^ 2 + C 1 1 ^ 2) +
      ((a 0 ^ 2 + a 1 ^ 2) * (b 0 * b 1) / 8) * (C 2 0 ^ 2 + C 2 1 ^ 2) +
      (a 0 * a 1 * (b 0 ^ 2 + b 1 ^ 2) / 8) * (C 0 2 ^ 2 + C 1 2 ^ 2) +
      ((a 0 ^ 2 + a 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2) / 16) * C 2 2 ^ 2 := by
  let L := covarianceMatrix C
  let w : Fin 2 × Fin 2 → ℂ := fun i => ((a i.1 * b i.2 : ℝ) : ℂ)
  have htrace : ((L * Matrix.diagonal w) ^ 2).trace =
      ∑ i, ∑ j, (L i j * w j) * (L j i * w i) := by
    rw [pow_two]
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  change (((L * Matrix.diagonal w) ^ 2).trace).re = _
  rw [htrace]
  simp only [L, w,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sum_apply,
    covarianceMatrix, Matrix.kroneckerMap_apply, Fin.sum_univ_three, smul_eq_mul]
  norm_num [pauli, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  ring

private theorem inverseMarginalRoots_products {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    inverseMarginalRoots x 0 * inverseMarginalRoots x 1 = 2 / Real.sqrt (1 - x) ∧
    inverseMarginalRoots x 0 ^ 2 + inverseMarginalRoots x 1 ^ 2 = 4 / (1 - x) := by
  let r := Real.sqrt x
  have hr : r ^ 2 = x := Real.sq_sqrt hx0
  have hr1 : r < 1 := by nlinarith [Real.sqrt_nonneg x]
  have hpos : 0 < (1 + r) / 2 := by positivity
  have hneg : 0 < (1 - r) / 2 := by linarith
  constructor
  · change (1 / Real.sqrt ((1 + r) / 2)) * (1 / Real.sqrt ((1 - r) / 2)) = _
    rw [one_div_mul_one_div, ← Real.sqrt_mul hpos.le,
      show (1 + r) / 2 * ((1 - r) / 2) = (1 - x) / 4 by nlinarith,
      Real.sqrt_div (by linarith : 0 ≤ 1 - x), show Real.sqrt 4 = 2 by
        convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> norm_num]
    field_simp
  · change (1 / Real.sqrt ((1 + r) / 2)) ^ 2 + (1 / Real.sqrt ((1 - r) / 2)) ^ 2 = _
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt hneg.le]
    have hn₁ : (1 + r) / 2 ≠ 0 := hpos.ne'
    have hn₂ : (1 - r) / 2 ≠ 0 := hneg.ne'
    calc
      _ = 4 / ((1 + r) * (1 - r)) := by
        rw [div_add_div _ _ hn₁ hn₂]
        have hmul : (1 + r) / 2 * ((1 - r) / 2) = (1 + r) * (1 - r) / 4 := by ring
        rw [hmul, div_div_eq_mul_div]
        ring
      _ = 4 / (1 - x) := by congr 1; nlinarith

/-- The joint state minus the product of its qubit marginals is exactly the Pauli covariance matrix. -/
theorem twoQubit_covarianceMatrix (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    twoQubitFromParams a b T - qubitFromBloch a ⊗ₖ qubitFromBloch b =
      covarianceMatrix (fun i j => T i j - a i * b j) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [twoQubitFromParams, qubitFromBloch, covarianceMatrix, Matrix.kroneckerMap_apply,
      Fin.sum_univ_three, pauli] <;> push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The partial traces of the Pauli representation recover both given marginals. -/
theorem twoQubit_partialTraces (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    (∀ i j, ∑ k : Fin 2, twoQubitFromParams a b T (i, k) (j, k) = qubitFromBloch a i j) ∧
    (∀ i j, ∑ k : Fin 2, twoQubitFromParams a b T (k, i) (k, j) = qubitFromBloch b i j) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [twoQubitFromParams, qubitFromBloch, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, pauli] <;> ring

/-- The trace of the squared sandwiched covariance in a diagonal marginal basis. -/
def sandwichedChi2Matrix (x y : ℝ) (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  let a : Fin 3 → ℝ := ![0, 0, Real.sqrt x]
  let b : Fin 3 → ℝ := ![0, 0, Real.sqrt y]
  let Δ := τ - qubitFromBloch a ⊗ₖ qubitFromBloch b
  let W := Matrix.diagonal (fun i : Fin 2 × Fin 2 =>
    ((inverseMarginalRoots x i.1 * inverseMarginalRoots y i.2 : ℝ) : ℂ))
  ((Δ * W) ^ 2).trace.re

/-- Matrix-level chi-squared bound in the joint coordinates of the two marginal eigenbases. -/
theorem lem_sandwiched_chi2_matrix_ceiling {R S x y : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (T : Fin 3 → Fin 3 → ℝ)
    (hBP : IsBlockPositive (rescaledTwoQubit R S ![0, 0, Real.sqrt x]
      ![0, 0, Real.sqrt y] T)) :
    sandwichedChi2Matrix x y (twoQubitFromParams ![0, 0, Real.sqrt x] ![0, 0, Real.sqrt y] T) ≤
      min (2 * S ^ 2 * (R ^ 2 - x)) (2 * R ^ 2 * (S ^ 2 - y)) /
        Real.sqrt ((1 - x) * (1 - y)) + (R ^ 2 - x) * (S ^ 2 - y) / ((1 - x) * (1 - y)) := by
  let C : Fin 3 → Fin 3 → ℝ := fun i j =>
    T i j - (![0, 0, Real.sqrt x] : Fin 3 → ℝ) i * (![0, 0, Real.sqrt y] : Fin 3 → ℝ) j
  have heq :
      sandwichedChi2Matrix x y (twoQubitFromParams ![0, 0, Real.sqrt x] ![0, 0, Real.sqrt y] T) =
        chi2SandVal x y C := by
    dsimp only [sandwichedChi2Matrix]
    rw [twoQubit_covarianceMatrix]
    change weightedPauliTrace (inverseMarginalRoots x) (inverseMarginalRoots y) C = _
    obtain ⟨hxm, hxs⟩ := inverseMarginalRoots_products hx0 hx1
    obtain ⟨hym, hys⟩ := inverseMarginalRoots_products hy0 hy1
    rw [weightedPauliTrace_formula, hxs, hys, hxm, hym]
    simp only [chi2SandVal, div_pow, one_pow,
      Real.sq_sqrt (show 0 ≤ 1 - x by linarith), Real.sq_sqrt (show 0 ≤ 1 - y by linarith)]
    ring
  rw [heq]
  exact lem_sandwiched_chi2_ceiling_blockPositive hR hS hx0 hx1 hy0 hy1 T hBP

end

end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
