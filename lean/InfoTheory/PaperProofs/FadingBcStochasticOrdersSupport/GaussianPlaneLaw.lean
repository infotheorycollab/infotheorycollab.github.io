import InfoTheory.PaperProofs.MimoIcConstantDofSupport.StandardGaussianChannel
import Mathlib.Probability.Independence.CharacteristicFunction

open MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped MeasureTheory NNReal
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem gaussian_plane_scale (v : ℝ≥0) (c : ℝ) :
    (vectorGaussian (0 : Fin 2 → ℝ) v).map (fun x => c • x) =
      vectorGaussian (0 : Fin 2 → ℝ) (⟨c^2, sq_nonneg _⟩ * v) := by
  unfold vectorGaussian
  change Measure.map (fun x : Fin 2 → ℝ => fun i => c * x i) _ = _
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun z : ℝ => c*z)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  simp <;> rfl

theorem gaussian_plane_sum (v w : ℝ≥0) :
    (vectorGaussian (0 : Fin 2 → ℝ) v) ∗ (vectorGaussian (0 : Fin 2 → ℝ) w) =
      vectorGaussian (0 : Fin 2 → ℝ) (v+w) := by
  unfold vectorGaussian
  apply charFunDual_eq_pi_iff.mp
  intro φ
  rw [charFunDual_conv, charFunDual_pi, charFunDual_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← charFunDual_conv, gaussianReal_conv_gaussianReal]
  simp

open Lean in
run_cmd do
  for decl in [``gaussian_plane_scale, ``gaussian_plane_sum] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
