import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScoreLimit
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TraceParts
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped ContDiff RealInnerProductSpace
namespace Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {V : E → ℝ} {v : E}

theorem Law.fisher_le_test (h : Law V Q) {A : E →L[ℝ] E} (ha : Upper V A)
    (C : E →L[ℝ] E) :
    ENNReal.ofReal (∫ x, ⟪C (gradV V x),gradV V x⟫ ∂Q) ≤ CR.fisher Q C := by
  obtain ⟨F,hf,hc,hu,hl⟩ := approx _ h.cont_grad
  have hs := (h.score ha).finite
  have hd := fun n => (hf n).continuous
  have hl₁ := bilinear_limit C hs hd (G := fun _ => gradV V) (fun _ => h.cont_grad)
    hu (fun _ _ => le_add_of_nonneg_right zero_le_one) hl (fun _ => tendsto_const_nhds)
  have hl₂ := bilinear_limit C hs hd hd hu hu hl hl
  have ht := (hl₁.const_mul 2).sub hl₂
  rw [show ∀ a : ℝ, 2*a-a = a from fun a => by ring] at ht
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp ht)
    (Eventually.of_forall fun n => ?_)
  refine le_iSup_of_le (F n) (le_iSup_of_le (hf n) (le_iSup_of_le (hc n) ?_))
  have hp := h.trace_parts C (hf n) (hc n)
  have hi : Integrable (fun x => ⟪F n x,C (F n x)⟫) Q :=
    ((hd n).inner (C.continuous.comp (hd n))).integrable_of_hasCompactSupport
      ((hc n).comp_left (g := fun w => ⟪w,C w⟫) (by simp))
  rw [CR.objective,integral_sub (hp.1.const_mul 2) hi,integral_const_mul,hp.2]
  simp_rw [real_inner_comm (C (F n _)) (F n _)]
  exact le_rfl

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.fisher_le_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
