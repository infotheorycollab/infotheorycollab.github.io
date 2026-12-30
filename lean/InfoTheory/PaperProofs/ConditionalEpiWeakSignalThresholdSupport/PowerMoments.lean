import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerDensity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Potential
variable {α c : ℝ}

theorem half_exp (ha : 2 < α) (h : Law (powerV α c) Q) :
    Integrable (fun x => exp (energy α x / 2)) Q := by
  rw [h.density,integrable_withDensity_iff_integrable_smul' h.meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [dens, ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]
  have hg := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul (exp (-c))
  refine hg.mono' (by unfold powerV energy;fun_prop) (Eventually.of_forall fun x => ?_)
  rw [← exp_add,Real.norm_of_nonneg (exp_pos _).le,← exp_add,exp_le_exp]
  change -(c+energy α x) + energy α x/2 ≤ _
  linarith [(controls ha x).1]

theorem tail_exp (ha : 2 < α) (h : Law (powerV α c) Q) :
    Integrable (fun x => exp (|x|^α / 2)) Q := by
  refine (half_exp ha h).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  exact div_le_div_of_nonneg_right (controls ha x).2 (by norm_num)

theorem energy_moment (ha : 2 < α) (h : Law (powerV α c) Q) (k : ℕ) :
    Integrable (fun x => energy α x ^ k) Q := by
  refine ((half_exp ha h).const_mul ((2:ℝ)^k * k.factorial)).mono'
    (by unfold energy;fun_prop) (Eventually.of_forall fun x => ?_)
  have hp : 0 ≤ energy α x := by unfold energy; positivity
  have hv := Real.pow_div_factorial_le_exp (energy α x / 2) (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2)) k
  rw [div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hv
  rw [Real.norm_of_nonneg (pow_nonneg hp _)]
  exact hv.trans (le_of_eq (by ring))

theorem all_moments (ha : 2 < α) (h : Law (powerV α c) Q) (k : ℕ) :
    Integrable (fun x => |x| ^ k) Q := by
  refine (energy_moment ha h k).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  refine pow_le_pow_left₀ (abs_nonneg _) (le_trans ?_ (controls ha x).1) k
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.half_exp, ``Rare.tail_exp, ``Rare.energy_moment, ``Rare.all_moments] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
