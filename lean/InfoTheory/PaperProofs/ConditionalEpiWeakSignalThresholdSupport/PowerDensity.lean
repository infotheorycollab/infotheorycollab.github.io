import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerBounds
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Potential

def energy (α x : ℝ) := (1+x^2)^(α/2)

theorem controls {α : ℝ} (ha : 2 < α) (x : ℝ) :
    1+x^2 ≤ energy α x ∧ |x|^α ≤ energy α x := by
  have hp := sq_nonneg x
  have ht : 1 ≤ 1+x^2 := by linarith
  constructor
  · exact (Real.rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le ht (by linarith : 1 ≤ α/2))
  have h := rpow_le_rpow (sq_nonneg |x|)
    (show |x|^2 ≤ 1+x^2 by rw [sq_abs];linarith) (show 0 ≤ α/2 by linarith)
  rw [← rpow_natCast_mul (abs_nonneg _) 2,show (↑(2:ℕ):ℝ)*(α/2)=α by push_cast;ring] at h
  exact h

theorem power_integrable {α : ℝ} (ha : 2 < α) :
    Integrable (fun x => exp (-energy α x)) := by
  refine (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).mono'
    (by unfold energy; fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply Real.exp_le_exp.mpr
  linarith [(controls ha x).1]

theorem power_exists {α : ℝ} (ha : 2 < α) :
    ∃ (Q : Measure ℝ) (c : ℝ), IsProbabilityMeasure Q ∧ Law (powerV α c) Q := by
  let f := fun x => exp (-energy α x)
  have hi : Integrable f := power_integrable ha
  let Z := ∫ x, f x
  have hz : 0 < Z := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hi).mpr
    rw [show Function.support f = univ from Set.eq_univ_of_forall fun _ => (exp_pos _).ne']
    simp
  let Q := volume.withDensity (fun x => ENNReal.ofReal (f x / Z))
  refine ⟨Q,log Z,?_,power_smooth _ _,?_⟩
  · constructor
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z)
        (Eventually.of_forall fun x => div_nonneg (exp_pos _).le hz.le),
      integral_div,div_self hz.ne',ENNReal.ofReal_one]
  unfold Q
  congr 1
  ext x
  have he : dens (powerV α (log Z)) x = f x / Z := by
    rw [dens,powerV,neg_add_rev,exp_add,exp_neg (log Z),exp_log hz,div_eq_mul_inv]
    rfl
  rw [he]

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.controls, ``Rare.power_integrable, ``Rare.power_exists] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
