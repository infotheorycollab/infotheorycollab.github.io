import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyCircleSeparation
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyMultilevelError

/-! The supported level errors add to the error of the source-to-target matrix. -/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The weighted Cauchy map on the prescribed source and target points. -/
noncomputable def weightedCauchyMap {I : Type*} (x y w : I → ℂ) : Matrix I I ℂ :=
  fun i j => w j * (x i - y j)⁻¹

/-- Near pairs are evaluated exactly. Each far pair is assigned to its
    separated boxes, where it uses the square Taylor truncation. -/
noncomputable def squareCauchyApproximation {I L : Type*} (p : ℕ)
    (x y w : I → ℂ) (assigned : I → I → Option L) (targetCenter sourceCenter : L → I → ℂ) :
    Matrix I I ℂ := fun i j =>
  match assigned i j with
  | none => weightedCauchyMap x y w i j
  | some l => w j * squareMultipoleKernel p (targetCenter l i - sourceCenter l j)
      (x i - targetCenter l i) (y j - sourceCenter l j)

/-- One interaction per far pair, with at most five boxes per row and per
    column at each level, gives the exact multilevel operator bound. -/
theorem squareCauchyApproximation_operator_error {I L : Type*}
    [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] (p m : ℕ)
    (x y w : I → ℂ) (assigned : I → I → Option L) (targetCenter sourceCenter : L → I → ℂ)
    (B : L → ℕ) (hB : ∀ l, 0 < B l) (hLevels : Fintype.card L ≤ m)
    (hRows : ∀ l i, (Finset.univ.filter fun j => assigned i j = some l).card ≤ 5 * B l)
    (hCols : ∀ l j, (Finset.univ.filter fun i => assigned i j = some l).card ≤ 5 * B l)
    (hBlocks : ∀ l i j, assigned i j = some l →
      ‖weightedCauchyMap x y w i j -
        w j * squareMultipoleKernel p (targetCenter l i - sourceCenter l j)
          (x i - targetCenter l i) (y j - sourceCenter l j)‖ ≤
        5 / (12 * (B l : ℝ)) * (3 / 5 : ℝ) ^ p) :
    ‖weightedCauchyMap x y w - squareCauchyApproximation p x y w assigned targetCenter sourceCenter‖ ≤
      3 * (m : ℝ) * (3 / 5 : ℝ) ^ p := by
  classical
  let Exact := weightedCauchyMap x y w
  let Approx := squareCauchyApproximation p x y w assigned targetCenter sourceCenter
  let E (l : L) : Matrix I I ℂ := fun i j =>
    if assigned i j = some l then (Exact - Approx) i j else 0
  have hE : Exact - Approx = ∑ l, E l := by
    ext i j
    rw [Matrix.sum_apply]
    cases h : assigned i j with
    | none => simp [E, Exact, Approx, squareCauchyApproximation, h]
    | some l => simp only [E, h, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hErow (l : L) (i : I) : (Finset.univ.filter fun j => E l i j ≠ 0).card ≤ 5 * B l := by
    apply (Finset.card_le_card ?_).trans (hRows l i)
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    by_contra! h
    exact (Finset.mem_filter.mp hj).2 (by simp [E, h])
  have hEcol (l : L) (j : I) : (Finset.univ.filter fun i => E l i j ≠ 0).card ≤ 5 * B l := by
    apply (Finset.card_le_card ?_).trans (hCols l j)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    by_contra! h
    exact (Finset.mem_filter.mp hi).2 (by simp [E, h])
  have hEntry (l : L) (i j : I) : ‖E l i j‖ ≤ 5 / (12 * (B l : ℝ)) * (3 / 5 : ℝ) ^ p := by
    by_cases h : assigned i j = some l
    · simpa [E, Exact, Approx, squareCauchyApproximation, h] using hBlocks l i j h
    · simp [E, h]
      positivity
  rw [show weightedCauchyMap x y w - squareCauchyApproximation p x y w assigned targetCenter sourceCenter =
    ∑ l, E l from hE]
  exact multipole_multilevel_operator_error p m B E hB hLevels hErow hEcol hEntry

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
