import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MixLaw
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.BumpBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped Topology

open Set
namespace Bump
variable {j k : ℕ}


open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B U : Ω → ℝ} {K : Ω → ℕ} {f : ℝ → ℝ}

open scoped ContDiff

/-- Proposition on compactly supported bumps. The atoms are indexed by K.
Only independence of K and B is needed for the mixture identity. The
information inequality is written after clearing the positive denominator
so it remains meaningful for singular joint laws. -/
theorem compact_witness (a b : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a) (hna : ∃ x, a x ≠ 0)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) (hnb : ∃ x, b x ≠ 0)
    (hsa : ∀ x, a x ≠ 0 → x ∈ Icc (0:ℝ) (1/4)) (hsb : Narrow b)
    (hu : Measurable U) (hB : Measurable B) (hk : Measurable K)
    (hi : IndepFun K B P) (hm : ∀ j, P.real {x | K x = j} = mass j)
    (lu : Law P U (density a)) (lb : Law P B (density b)) :
    Regular (density a) ∧ Law P (fun x => radius (K x) + B x) (mixture (density b)) ∧
    Regular (mixture (density b)) ∧
    (∀ j : ℕ, 0 < j → 0 < scale j ∧
      ENNReal.ofReal (j * log 2 * scale j ^ 2 / 2) ≤ pairInfo (P.map (experiment U B K j))) ∧
    Tendsto scale atTop (𝓝 0) ∧ Tendsto (fun j : ℕ => j * log 2) atTop atTop := by
  have h := regular hb hcb hnb
  have hz : Narrow (density b) := by
    intro x hx
    exact hsb x (fun he => hx (by simp [density,he]))
  refine ⟨regular ha hca hna,law_mixture hk hB hi hm lb h,regular_mix hz h,
    ?_,vanishing,tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))⟩
  intro j hj
  refine ⟨inv_pos.mpr (by linarith [large hj] : 0 < radius j),?_⟩
  apply information P U B K hu hB hk _ (ae_range measurableSet_Icc lb hz) hj
  · simpa [mass,hj.ne'] using hm j
  · exact ae_range measurableSet_Icc lu (fun x hx => hsa x (fun he => hx (by simp [density,he])))

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.compact_witness] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
