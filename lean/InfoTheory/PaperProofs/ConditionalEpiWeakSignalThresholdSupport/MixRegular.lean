import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Translate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Bump
variable {j k : ℕ}


variable {f : ℝ → ℝ}

theorem log_mix (hf : Narrow f) (x : ℝ) :
    mixture f x * log (mixture f x) =
      mixture (fun z => f z * log (f z)) x +
      blend (fun j => mass j * log (mass j)) f x := by
  obtain ⟨j,hj⟩ := one_local hf x
  unfold mixture blend
  rw [tsum_eq_single j (f := fun k => mass k * f (x-radius k)) (by
        intro k hk; simp [hj.self_of_nhds k hk]),
      tsum_eq_single j (f := fun k => mass k * (f (x-radius k) * log (f (x-radius k)))) (by
        intro k hk; simp [hj.self_of_nhds k hk]),
      tsum_eq_single j (f := fun k => mass k * log (mass k) * f (x-radius k)) (by
        intro k hk; simp [hj.self_of_nhds k hk])]
  by_cases h : f (x-radius j) = 0
  · simp [h]
  rw [log_mul (mass_pos j).ne' h]
  ring

theorem second_mix (hf : Narrow f) (hc : Regular f) :
    Integrable (fun x => x^2 * mixture f x) := by
  have hi := (translated variance_series hc.integral).1
  have hg := ((mix_unit hc).1.add hi).const_mul 2
  refine hg.mono' ((continuous_id.pow 2).mul (mix_smooth hf hc).continuous).aestronglyMeasurable ?_
  filter_upwards with x
  obtain ⟨j,hj⟩ := one_local hf x
  change ‖x^2 * mixture f x‖ ≤ 2 * (mixture f x + blend _ _ x)
  unfold mixture blend
  rw [tsum_eq_single j (f := fun k => mass k * f (x-radius k)) (by
        intro k hk; simp [hj.self_of_nhds k hk]),
      tsum_eq_single j (f := fun k => mass k * radius k ^ 2 * f (x-radius k)) (by
        intro k hk; simp [hj.self_of_nhds k hk])]
  by_cases h : f (x-radius j) = 0
  · simp [h]
  have hh := hf _ h
  have hq : x^2 ≤ 2 * (1 + radius j^2) := by
    nlinarith [hh.1,hh.2,sq_nonneg (x-2*radius j)]
  have hp := mul_nonneg (mass_pos j).le (hc.nonneg (x-radius j))
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
  linarith only [mul_le_mul_of_nonneg_right hq hp]

theorem regular_mix (hf : Narrow f) (hc : Regular f) : Regular (mixture f) := by
  refine ⟨mix_smooth hf hc,fun x => tsum_nonneg
    (fun j => mul_nonneg (mass_pos j).le (hc.nonneg (x-radius j))),
    (mix_unit hc).1,(mix_unit hc).2,?_,second_mix hf hc,?_⟩
  · simp_rw [log_mix hf]
    have hs : Summable (fun j => mass j * log (mass j)) := summable_abs_iff.mp entropy_series
    exact ((translated total.summable hc.entropy).1).add ((translated hs hc.integral).1)
  · rw [show energy (mixture f) = mixture (energy f) from funext (energy_mix hf hc)]
    exact (translated total.summable hc.fisher).1

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.log_mix, ``Bump.second_mix, ``Bump.regular_mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
