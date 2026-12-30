import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Prefix

/-! Total mass, positivity, and comparison on prefix events. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem trace_expect (n : ℕ) (f : List Bool → ℝ) :
    (∑ y, X.traceLaw d n y * f (wordOf y)) =
      ∑ x : Word n, X.prob (List.ofFn x) * traces d (List.ofFn x) f := by
  unfold traceLaw
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [trace_eq_sum hd hu.le _ (show (List.ofFn x).length ≤ n by simp),mul_sum]
  simp only [mul_assoc]

theorem trace_nonneg (n : ℕ) (y : Out n) : 0 ≤ X.traceLaw d n y := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (X.nonneg _)
  rw [kernel_raw]
  have : 0 < 1-d := sub_pos.mpr hu
  positivity

theorem trace_total (n : ℕ) : ∑ y, X.traceLaw d n y = 1 := by
  simpa [traces_const,X.total] using X.trace_expect hd hu n (fun _ => 1)

theorem trace_prefix (n : ℕ) (w : List Bool) :
    (∑ y, X.traceLaw d n y * starts w (wordOf y)) ≤ (X.thinned hd hu).prob w := by
  rw [X.trace_expect hd hu]
  change _ ≤ thin X.prob d w
  rw [X.thin_initial hd hu]
  simpa [seen] using X.seen_le hd hu n w []

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

open Lean InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw in
run_cmd do
  for nm in #[``trace_expect,``trace_nonneg,``trace_total,``trace_prefix] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end
