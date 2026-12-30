import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ComplexMatrixSchur
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Sum the per-level Cauchy error bounds in the Euclidean operator norm. -/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem sum_norm_le_of_support {I : Type*} [Fintype I] (f : I → ℂ)
    {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hSize : (Finset.univ.filter fun i => f i ≠ 0).card ≤ d) (h : ∀ i, ‖f i‖ ≤ a) :
    (∑ i, ‖f i‖) ≤ (d : ℝ) * a := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => f i ≠ 0), ‖f i‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hi
      rw [hi, norm_zero]
    _ ≤ ∑ _i ∈ (Finset.univ : Finset I).filter (fun i => f i ≠ 0), a :=
      Finset.sum_le_sum fun i _ => h i
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSize) ha

private theorem levelRowCol_error_bound {I : Type*} [Fintype I] (p B : ℕ)
    (hB : 0 < B) (f : I → ℂ)
    (hSize : (Finset.univ.filter fun i => f i ≠ 0).card ≤ 5 * B)
    (h : ∀ i, ‖f i‖ ≤ 5 / (12 * (B : ℝ)) * (3 / 5 : ℝ) ^ p) :
    (∑ i, ‖f i‖) ≤ 3 * (3 / 5 : ℝ) ^ p := by
  classical
  have hB₀ : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hB₁ : (0 : ℝ) < B := by exact_mod_cast hB
  calc
    _ ≤ ((5 * B : ℕ) : ℝ) * (5 / (12 * (B : ℝ)) * (3 / 5 : ℝ) ^ p) :=
      sum_norm_le_of_support f (by positivity) hSize h
    _ = 25 / 12 * (3 / 5 : ℝ) ^ p := by
      push_cast
      field_simp [hB₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The supported entry bounds give the paper's total level error
3m(3/5)^p when each level has at most five neighboring boxes per row and column. -/
theorem multipole_multilevel_operator_error {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
    (p m : ℕ) (B : L → ℕ) (E : L → Matrix I I ℂ)
    (hB : ∀ l, 0 < B l) (hLevels : Fintype.card L ≤ m)
    (hRows : ∀ l i, (Finset.univ.filter fun j => E l i j ≠ 0).card ≤ 5 * B l)
    (hCols : ∀ l j, (Finset.univ.filter fun i => E l i j ≠ 0).card ≤ 5 * B l)
    (hEntry : ∀ l i j, ‖E l i j‖ ≤ 5 / (12 * (B l : ℝ)) * (3 / 5 : ℝ) ^ p) :
    ‖∑ l, E l‖ ≤ 3 * (m : ℝ) * (3 / 5 : ℝ) ^ p := by
  classical
  let r := 3 * (3 / 5 : ℝ) ^ p
  let R := (m : ℝ) * r
  have hR : 0 ≤ R := by dsimp [R, r]; positivity
  have hSum (g : L → I → ℂ) (hg : ∀ l, (∑ i, ‖g l i‖) ≤ r) :
      (∑ i, ‖∑ l, g l i‖) ≤ R := by
    calc
      _ ≤ ∑ i, ∑ l, ‖g l i‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ l, ∑ i, ‖g l i‖ := Finset.sum_comm
      _ ≤ ∑ _l : L, r := Finset.sum_le_sum fun l _ => hg l
      _ ≤ R := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLevels) (by dsimp [r]; positivity)
  have hRow (i : I) : (∑ j, ‖(∑ l, E l) i j‖) ≤ R := by
    simp only [Matrix.sum_apply]
    exact hSum (fun l j => E l i j) (fun l =>
      levelRowCol_error_bound p (B l) (hB l) (E l i) (hRows l i) (hEntry l i))
  have hCol (j : I) : (∑ i, ‖(∑ l, E l) i j‖) ≤ R := by
    simp only [Matrix.sum_apply]
    exact hSum (fun l i => E l i j) (fun l =>
      levelRowCol_error_bound p (B l) (hB l) (fun i => E l i j)
        (hCols l j) (fun i => hEntry l i j))
  have hNorm := complexMatrix_schur_norm_le (∑ l, E l) hR hR hRow hCol
  rw [← sq, Real.sqrt_sq hR] at hNorm
  linarith only [hNorm, show R = 3 * (m : ℝ) * (3 / 5 : ℝ) ^ p by dsimp [R, r]; ring]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
