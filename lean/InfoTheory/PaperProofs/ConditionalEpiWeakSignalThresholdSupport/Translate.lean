import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.LocalLaw
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Bump
variable {j k : ℕ}


theorem series_int {F : ℕ → ℝ → ℝ} (hi : ∀ i, Integrable (F i))
    (hs : Summable (fun i => ∫ x, ‖F i x‖)) :
    Integrable (fun x => ∑' i, F i x) := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hi i).1),hasFiniteIntegral_iff_eNorm.mp ?_⟩
  refine lt_of_le_of_lt (lintegral_mono (fun x => eNorm_tsum_le_tsum_eNorm
    (f := fun i => F i x))) ?_
  rw [lintegral_tsum (fun i => (hi i).1.eNorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
  exact lt_top_iff_ne_top.mpr hs.tsum_ofReal_ne_top

def blend (a : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑' j, a j * f (x - radius j)

theorem translated {a : ℕ → ℝ} (ha : Summable a) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (blend a f) ∧ (∫ x, blend a f x) = (∑' j, a j) * ∫ x, f x := by
  let F (j : ℕ) (x : ℝ) := a j * f (x - radius j)
  have hi (j : ℕ) : Integrable (F j) :=
    ((measurePreserving_sub_right volume (radius j)).integrable_comp_of_integrable hf).const_mul _
  have hs : Summable (fun i => ∫ x, ‖F i x‖) := by
    refine (ha.norm.mul_right (∫ x, ‖f x‖)).congr ?_
    intro i
    simp only [F,norm_mul,integral_const_mul]
    rw [integral_sub_right_eq_self (fun x => ‖f x‖)]
  refine ⟨series_int hi hs,?_⟩
  change (∫ x, ∑' j, F j x) = _
  rw [← integral_tsum_of_summable_integral_norm hi hs,← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [show (∫ x, F i x) = _ from integral_const_mul (a i) (fun x => f (x-radius i))]
  rw [integral_sub_right_eq_self f]

theorem mix_unit {f : ℝ → ℝ} (hc : Regular f) :
    Integrable (mixture f) ∧ (∫ x, mixture f x) = 1 := by
  obtain ⟨hi,he⟩ := translated total.summable hc.integral
  exact ⟨hi,he.trans (by rw [total.tsum_eq,hc.unit,one_mul])⟩

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.series_int, ``Bump.translated, ``Bump.mix_unit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
