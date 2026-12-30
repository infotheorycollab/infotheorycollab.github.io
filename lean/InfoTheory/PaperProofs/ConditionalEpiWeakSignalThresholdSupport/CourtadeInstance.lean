import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianMidpoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real ProbabilityTheory Potential Weak Ent
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Non-vacuity check for the cited input `courtade`: the centered Gaussian law
with covariance one half satisfies every hypothesis of the cited statement
(taking both summands equal to it), and the conclusion holds with equality. -/
theorem courtade_gaussian_instance :
    ∃ (X : Measure E) (_ : IsProbabilityMeasure X) (U : E → ℝ),
      finiteLaw X ∧ Law U X ∧ Integrable (fun x => ‖gradV U x‖^2) X ∧
      power (X ∗ X) = power X * power X *
        (((∫ x, ‖gradV U x‖^2 ∂X) + (∫ y, ‖gradV U y‖^2 ∂X)) / finrank ℝ E) := by
  obtain ⟨X,c,hX,hx⟩ := round_exists E (show (0:ℝ) < 2 by norm_num)
  obtain ⟨G,d,hG,hg⟩ := round_exists E (show (0:ℝ) < 1 by norm_num)
  obtain ⟨hf,hp⟩ := round_exact_power (by norm_num : (0:ℝ) < 2) hx
  obtain ⟨_,hpG⟩ := round_exact_power zero_lt_one hg
  have hgrad (x : E) : gradV (gaussV (roundOp 2) c) x = (2:ℝ) • x := by
    apply ext_inner_left ℝ
    intro v
    rw [project,Potential.slope,(gauss_deriv c (round_symm 2) x).fderiv,round_form,
      real_inner_smul_right,real_inner_comm v x]
  have hv : (fun x : E => ‖gradV (gaussV (roundOp 2) c) x‖^2) = fun x => 4 * ‖x‖^2 := by
    ext x
    rw [hgrad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    norm_num
  have hm := (round_exact_moments (by norm_num : (0:ℝ) < 2) hx).2.total
  have htrace : (∫ x, ‖x‖^2 ∂X) = (finrank ℝ E : ℝ) / 2 := by
    rw [hm]
    change LinearMap.trace ℝ E ((2:ℝ)⁻¹ • (1 : E →ₗ[ℝ] E)) = _
    rw [map_smul, LinearMap.trace_one, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨X,hX,gaussV (roundOp 2) c,hf,hx,?_,?_⟩
  · rw [hv]
    exact hf.2.const_mul 4
  rw [half_gaussian_sum hx hg, hpG, hp, hv, integral_const_mul, htrace]
  have hd : (0:ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  field_simp
  ring

open Lean in
run_cmd do
  for ax in ← collectAxioms ``courtade_gaussian_instance do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
