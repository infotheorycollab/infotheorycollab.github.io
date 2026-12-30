import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Transfer
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Positive
import Mathlib.Analysis.Matrix.Normed

/-! From finite-memory output bounds to positive inverse cylinders. -/
noncomputable section
open Finset Matrix
open scoped NNReal Matrix.Norms.Operator
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Reset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : Bool → Matrix ι ι ℝ} {M : ℕ} {t : ℝ}

omit [Nonempty ι] in
theorem row_bound (A : Matrix ι ι ℝ) (i : ι) : variation (A i) ≤ ‖A‖ := by
  rw [linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (mem_univ i)
  simpa [variation, NNReal.coe_sum] using (show ((∑ j, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤
    ((univ.sup (fun i => ∑ j, ‖A i j‖₊) : ℝ≥0) : ℝ) from h)

theorem norm_bound (A : Matrix ι ι ℝ) (r : ℝ) (h : ∀ i, variation (A i) ≤ r) :
    ‖A‖ ≤ r := by
  rw [linfty_opNorm_def]
  obtain ⟨i,_,he⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => ∑ j, ‖A i j‖₊)
  rw [he]
  simpa [variation, NNReal.coe_sum] using h i

/-- Conditions on the original output transfer matrices only. -/
structure OutputBounds (F : Bool → Matrix ι ι ℝ) (M : ℕ) : Prop where
  positive : 0 < M
  stochastic : ∀ i, variation ((F false + F true) i) ≤ 1
  nonneg : ∀ w : List Bool, w.length ≤ M → ∀ i j, 0 ≤ kernel F w i j
  fair : ∀ w : List Bool, 0 < w.length → w.length ≤ M → ∀ i,
    |mass (kernel F w i) - weight w| ≤ weight w / 32
  reset : ∀ w : List Bool, w.length = M → ∃ c, ∀ i j, j ≠ c → kernel F w i j = 0

theorem scaled_bound (h : OutputBounds F M) (w : List Bool) (hw : w.length ≤ M) :
    ‖transfer (fun a => (2:ℝ) • F a) w‖ ≤ 2 := by
  by_cases hz : w.length = 0
  · simp [List.length_eq_zero_iff.mp hz, transfer]
  have hh : ‖transfer F w‖ ≤ weight w * 2 := by
    apply norm_bound
    intro i
    have he : variation (kernel F w i) = mass (kernel F w i) := by
      unfold variation mass
      simp_rw [abs_of_nonneg (h.nonneg w hw i _)]
    change variation (kernel F w i) ≤ _
    rw [he]
    have hp : 0 < weight w := by unfold weight; positivity
    linarith [(abs_le.mp (h.fair w (by omega) hw i)).2]
  rw [scaled_transfer F w, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

def inverseLetters (F : Bool → Matrix ι ι ℝ) (t : ℝ) (a : Bool) :=
  signedStep t (resolvent t (F false + F true)) (F a)

theorem inverse_blocks (h : OutputBounds F M) (ht : |t| < 1/3) (hs : 576 * M * |t| ≤ 1) :
    BlockBounds (inverseLetters F t) F M := by
  refine ⟨h.positive, h.fair, ?_, h.reset⟩
  intro w _ hw i
  exact (row_bound _ i).trans (short_perturbation ht (norm_bound _ _ h.stochastic)
    F M hs (scaled_bound h) w hw)

theorem inverse_positive (h : OutputBounds F M) (ht : |t| < 1/3) (hs : 576 * M * |t| ≤ 1)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hm : mass π = 1) (w : List Bool) :
    0 < mass (π ᵥ* kernel (inverseLetters F t) w) := by
  apply cylinder_positive (inverse_blocks h ht hs)
  have he : variation π = mass π := by simp [variation, mass, abs_of_nonneg (hπ _)]
  exact ⟨by linarith, by linarith⟩

open Lean in
run_cmd do
  for nm in #[``row_bound, ``norm_bound, ``scaled_bound, ``inverse_blocks, ``inverse_positive] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Reset
end
