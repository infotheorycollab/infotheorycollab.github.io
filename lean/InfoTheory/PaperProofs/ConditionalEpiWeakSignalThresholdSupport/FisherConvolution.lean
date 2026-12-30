import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TraceTest
import Mathlib.MeasureTheory.Group.Convolution
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak

open CR
open scoped ContDiff

theorem conv_upper (Q P : Measure E) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {S : E →L[ℝ] E} {a : ℝ} (ha : 0 ≤ a) (hq : fisher Q S ≤ ENNReal.ofReal a) :
    fisher (Q ∗ P) S ≤ ENNReal.ofReal a := by
  refine iSup_le fun F => iSup_le fun hf => iSup_le fun hs => ENNReal.ofReal_le_ofReal ?_
  let g x := 2 * traceTerm S F x - ⟪F x,S (F x)⟫
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
  obtain ⟨D,hD⟩ := hd.continuous.bounded_above_of_compact_support (hs.fderiv ℝ)
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hs
  have hi : Integrable g (Q ∗ P) :=
    ((trace_integrable _ S (hd.differentiable (by simp)) hD).const_mul 2).sub
      (energy_int _ S hf.continuous.measurable hB)
  let add : E × E → E := fun z => z.1 + z.2
  have hm : Measurable add := measurable_fst.add measurable_snd
  have hp : Integrable (fun z : E × E => g (z.1+z.2)) (Q.prod P) :=
    (integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).mp hi
  change (∫ x, g x ∂(Q.prod P).map add) ≤ a
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable,integral_prod_symm _ hp]
  refine (integral_mono hp.integral_prod_right (integrable_const a) ?_).trans (by simp)
  intro y
  let G := fun x => F (x+y)
  have hg : ContDiff ℝ ∞ G := hf.comp (contDiff_id.add contDiff_const)
  have hk : HasCompactSupport G := hs.comp_homeomorph (Homeomorph.addRight y)
  have hh : ENNReal.ofReal (objective Q S G) ≤ ENNReal.ofReal a :=
    by
      refine le_trans ?_ hq
      exact le_iSup_of_le G (le_iSup_of_le hg (le_iSup_of_le hk le_rfl))
  refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_le_ofReal_iff ha).mp hh)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : fderiv ℝ G x = fderiv ℝ F (x+y) := by
    exact (((hf.differentiable (by simp)) (x+y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const y)).fderiv
  change g (x+y) = 2 * traceTerm S G x - _
  rw [traceTerm,he]
  rfl

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.conv_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
