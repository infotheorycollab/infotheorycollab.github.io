import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Law
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Bump
variable {j k : ℕ}


open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B U : Ω → ℝ} {K : Ω → ℕ} {f : ℝ → ℝ}

theorem law_mixture (hk : Measurable K) (hb : Measurable B)
    (hi : IndepFun K B P) (hm : ∀ j, P.real {x | K x = j} = mass j)
    (hl : Law P B f) (hc : Regular f) :
    Law P (fun x => radius (K x) + B x) (mixture f) := by
  intro s hs
  rw [law_split hk hb hi hm hl hs]
  let F (j : ℕ) := s.indicator (fun x => mass j * f (x - radius j))
  have hF (j : ℕ) : Integrable (F j) :=
    (((measurePreserving_sub_right volume (radius j)).integrable_comp_of_integrable
      hc.integral).const_mul (mass j)).indicator hs
  have hn (j : ℕ) (x : ℝ) : 0 ≤ F j x := by
    by_cases hx : x ∈ s
    · simpa [F,hx] using mul_nonneg (mass_pos j).le (hc.nonneg (x-radius j))
    simp [F,hx]
  have ht : Summable (fun j => ∫ x, ‖F j x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      ?_ total.summable
    intro j
    have hj : Integrable (fun x => mass j * f (x - radius j)) :=
      ((measurePreserving_sub_right volume (radius j)).integrable_comp_of_integrable
        hc.integral).const_mul (mass j)
    refine (integral_mono (hF j).norm hj (fun x => ?_)).trans ?_
    · rw [Real.norm_of_nonneg (hn j x)]
      by_cases hx : x ∈ s
      · simp [F,hx]
      simpa [F,hx] using mul_nonneg (mass_pos j).le (hc.nonneg (x-radius j))
    rw [integral_const_mul,integral_sub_right_eq_self f,hc.unit,mul_one]
  have he : s.indicator (mixture f) = fun x => ∑' j, F j x := by
    ext x
    by_cases hx : x ∈ s <;> simp [F,hx,mixture]
  rw [he,← integral_tsum_of_summable_integral_norm hF ht]
  apply tsum_congr
  intro j
  rw [← integral_add_left_eq_self (F j) (radius j),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : radius j + x ∈ s <;> simp [F,hx,Set.indicator,Set.mem_preimage]

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.law_mixture] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
