import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareTest
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak

theorem detect {R T ε : ℝ} (ht : 0 < T) (he : 0 < ε) (hr : ε*R = 8*T) :
    Q.real (Ici 0) * P.real (Ici (R/2)) ≤
      (signal P Q ε).real (Ici (R/2) ×ˢ Ici (2*T)) := by
  rw [← rectangle,signal,measureReal_def,measureReal_def,
    Measure.map_apply channel_meas (measurableSet_Ici.prod measurableSet_Ici)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ⟨u,w⟩ ⟨hu,hw⟩
  change 0 ≤ u at hu
  change R/2 ≤ w at hw
  refine ⟨hw,?_⟩
  change 2*T ≤ u+ε*w
  linarith [mul_le_mul_of_nonneg_left hw he.le]

theorem false_alarm {R T ε : ℝ} (he : 0 < ε) (hr : ε*R = 8*T) :
    (signal P Q ε).snd.real (Ici (2*T)) ≤ Q.real (Ici T) + P.real (Ici (R/8)) := by
  let D := (Ici T ×ˢ (univ : Set ℝ)) ∪ (univ ×ˢ Ici (R/8))
  refine le_trans (b := (Q.prod P).real D) ?_ ?_
  · rw [measureReal_def,signal,Measure.snd_apply measurableSet_Ici,
      Measure.map_apply channel_meas (measurable_snd measurableSet_Ici),measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    rintro ⟨u,w⟩ hz
    change 2*T ≤ u+ε*w at hz
    by_cases hu : T ≤ u
    · exact Or.inl ⟨hu,mem_univ _⟩
    refine Or.inr ⟨mem_univ _,show R/8 ≤ w from ?_⟩
    by_contra! hw
    linarith [mul_lt_mul_of_pos_left hw he]
  exact (measureReal_union_le _ _).trans (by simp only [rectangle,probReal_univ,mul_one,one_mul,le_refl])

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.detect, ``Rare.false_alarm] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
