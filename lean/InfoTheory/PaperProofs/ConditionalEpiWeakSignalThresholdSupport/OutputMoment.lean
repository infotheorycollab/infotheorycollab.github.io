import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Moments
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Ent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak

theorem output_moment (hq : Integrable (fun x => ‖x‖^2) Q)
    (hp : Integrable (fun w => ‖w‖^2) P) (ε : ℝ) :
    Integrable (fun x => ‖x‖^2) (signal P Q ε).snd ∧
    (∫ x, ‖x‖^2 ∂(signal P Q ε).snd) ≤ (∫ x, ‖x‖^2 ∂Q) +
      2*|ε| * ((∫ x, ‖x‖ ∂Q)*(∫ w, ‖w‖ ∂P)) + ε^2*(∫ w, ‖w‖^2 ∂P) := by
  let F := fun x : E × E => ‖x.1 + ε • x.2‖^2
  let B := fun x : E × E => ‖x.1‖^2 + 2*|ε| * (‖x.1‖*‖x.2‖) + ε^2*‖x.2‖^2
  have h₁ := hq.comp_fst P
  have h₂ := (((first_moment hq).norm.mul_prod (first_moment hp).norm).const_mul (2*|ε|))
  have h₃ := (hp.comp_snd Q).const_mul (ε^2)
  have hb : Integrable B (Q.prod P) := (h₁.add h₂).add h₃
  have he : F ≤ B := by
    intro x
    unfold F B
    calc
      _ ≤ (‖x.1‖ + ‖ε • x.2‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
      _ = _ := by rw [norm_smul,Real.norm_eq_abs]; linear_combination ‖x.2‖^2 * sq_abs ε
  have hi : Integrable F (Q.prod P) := hb.mono' (by unfold F; fun_prop)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F x from sq_nonneg _)]
      exact he x)
  have hm : Measurable (fun x : E => ‖x‖^2) := by fun_prop
  unfold Measure.snd signal
  rw [Measure.map_map measurable_snd channel_meas,
    integrable_map_measure hm.aestronglyMeasurable (measurable_snd.comp channel_meas).aemeasurable,
    integral_map (measurable_snd.comp channel_meas).aemeasurable hm.aestronglyMeasurable]
  refine ⟨hi,(integral_mono hi hb he).trans_eq ?_⟩
  unfold B
  rw [integral_add (show Integrable (fun x : E × E => ‖x.1‖^2 + 2*|ε| * (‖x.1‖*‖x.2‖)) (Q.prod P) from h₁.add h₂) h₃,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_prod_mul,integral_fun_fst (fun x : E => ‖x‖^2),integral_fun_snd (fun x : E => ‖x‖^2)]
  simp

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.output_moment] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
