import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Realization

/-! Positive eigenvectors give the same pressure even when chosen independently. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset Matrix

theorem positive_root_le {ι : Type*} [Fintype ι] [Nonempty ι] {W : Matrix ι ι ℝ}
    (hw : ∀ i j, 0 ≤ W i j) {x y : ι → ℝ} {a b : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (ha : W *ᵥ x = a • x) (hb : W *ᵥ y = b • y) :
    a ≤ b := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => x i / y i) univ_nonempty
  have hh : (W *ᵥ x) i ≤ x i / y i * (W *ᵥ y) i := by
    simp only [mulVec,dotProduct,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm (x i / y i)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hy j)).mp (hi j (mem_univ j))) (hw i j)
  rw [ha,hb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm _ b,div_mul_cancel₀ _ (hy i).ne'] at hh
  exact le_of_mul_le_mul_right hh (hx i)

open Lean in
run_cmd do
  for nm in #[``positive_root_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
