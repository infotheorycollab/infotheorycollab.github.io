import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Detect
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Bump
variable {j k : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def experiment (U B : Ω → ℝ) (K : Ω → ℕ) (j : ℕ) (x : Ω) :=
  (radius (K x) + B x, U x + scale j * (radius (K x) + B x))

/-- In fact the lower bound does not need independence between the two
bumps or even densities. Only the ranges and the one atom mass enter. -/
theorem information (U B : Ω → ℝ) (K : Ω → ℕ)
    (hm : Measurable U) (hb : Measurable B) (hk : Measurable K)
    (hu : ∀ᵐ x ∂P, U x ∈ Icc (0:ℝ) (1/4))
    (hf : ∀ᵐ x ∂P, B x ∈ Icc (0:ℝ) (1/8))
    (hj : 0 < j) (ha : P.real {x | K x = j} = atom j) :
    ENNReal.ofReal (j * log 2 * scale j ^ 2 / 2) ≤
      pairInfo (P.map (experiment U B K j)) := by
  let f := experiment U B K j
  have hr : Measurable (fun x => radius (K x) + B x) :=
    ((measurable_of_countable radius).comp hk).add hb
  have h : Measurable f := hr.prodMk (hm.add (measurable_const.mul hr))
  letI : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply h MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have he : MeasurableSet (event j) := measurableSet_Icc
  have hw : MeasurableSet window := measurableSet_Icc
  refine (ENNReal.ofReal_le_ofReal (mass_gain hj)).trans
    (observable (P.map f) he hw ?_ (positive hj) ?_)
  · apply (ae_map_iff h.aemeasurable ((measurable_fst he).iff (measurable_snd hw))).mpr
    filter_upwards [hu,hf] with x hx hy
    have hc := detects hj hx hy (K x)
    exact hc.1.trans hc.2.symm
  rw [measureReal_def,Measure.fst_apply he,Measure.map_apply h (measurable_fst he),← ha]
  apply measureReal_congr
  filter_upwards [hu,hf] with x hx hy
  exact (detects hj hx hy (K x)).1

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.experiment, ``Bump.information] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
