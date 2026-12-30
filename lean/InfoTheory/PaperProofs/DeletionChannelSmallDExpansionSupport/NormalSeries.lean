import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunPower

/-! A locally normally convergent series of jointly holomorphic functions. The Schwarz estimate bounds all Fréchet derivatives uniformly on a smaller ball. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Metric

theorem normal_series {U : Set (ℂ × ℂ)} {F : ℕ → ℂ × ℂ → ℂ} {b : ℕ → ℝ}
    (ho : IsOpen U) (hf : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : Summable b) (hm : ∀ n x, x ∈ U → ‖F n x‖ ≤ b n) :
    DifferentiableOn ℂ (fun x => ∑' n, F n x) U := by
  intro x hx
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp ho x hx
  have hp : 0 < r/2 := half_pos hr
  have hs : ball x (r/2) ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans hu
  have hd (n : ℕ) (y : ℂ × ℂ) (hy : y ∈ ball x (r/2)) :
      ‖fderiv ℂ (F n) y‖ ≤ (2*b n)/(r/2) := by
    have ht : ball y (r/2) ⊆ U := by
      intro z hz
      apply hu
      rw [mem_ball] at hz hy ⊢
      linarith [dist_triangle z y x]
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball ((hf n).mono ht) ?_ hp
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [hm n z (ht hz),hm n y (hs hy)])
  have hz := mem_ball_self (x := x) hp
  have hw := Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg (F n x))
    (fun n => hm n x hx) hb)
  have ht := hasFDerivAt_tsum_of_isPreconnected ((hb.mul_left 2).div_const (r/2))
    isOpen_ball (convex_ball x (r/2)).isPreconnected
    (fun n y hy => ((hf n).differentiableAt (ho.mem_nhds (hs hy))).hasFDerivAt)
    hd hz hw hz
  exact ht.differentiableAt.differentiableWithinAt

open Lean in
run_cmd do
  for nm in #[``normal_series] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
