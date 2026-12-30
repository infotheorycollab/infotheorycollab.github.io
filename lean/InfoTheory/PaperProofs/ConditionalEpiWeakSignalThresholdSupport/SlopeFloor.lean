import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherPositive
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GapLimit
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
open Weak Ent


/-- Sequential lower slope bound for real lower approximants of the
two Fisher functionals. Either functional may be infinite. -/
theorem slope_floor {W : ℕ → Measure E} [∀ i, IsProbabilityMeasure (W i)]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : ∀ i, finiteLaw (W i))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (htm : Tendsto (fun i => (t i)^2 * ∫ x, ‖x‖^2 ∂W i) atTop (𝓝 0))
    {C : E →L[ℝ] E} (hc : ∀ i, Moments (center (W i)) C)
    {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0))
    (hu : ∀ i (n : ℕ), tail (center (W i)) n ≤ m n)
    (hC : C.IsPositive) (hn : C ≠ 0)
    {a b U r : ℝ} (ha : ENNReal.ofReal a ≤ CR.fisher Q C)
    (hb : ENNReal.ofReal b ≤ CR.fisher P C) (hU : ∀ i, power (W i) ≤ U)
    (hr : r < power Q * power P * ((a+b) / finrank ℝ E) - U * power (Q ∗ P)) :
    ∀ᶠ i in atTop, r ≤ commonGap Q P (W i) (t i) := by
  let p := power Q * power P
  let d : ℝ := finrank ℝ E
  let v := U * power (Q ∗ P)
  have hcont : Continuous (fun e : ℝ => p*((a-e+(b-e))/d)-v-e) := by fun_prop
  have hnear := (hcont.continuousAt.eventually (lt_mem_nhds (show
      r < p*((a-0+(b-0))/d)-v-0 from by simpa [p,d,v] using hr)))
  obtain ⟨e,he,hre⟩ := Filter.Eventually.exists <|
    Filter.Eventually.and (f := 𝓝[>] (0:ℝ)) self_mem_nhdsWithin
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds hnear)
  change 0 < e at he
  have below (Z : Measure E) [IsProbabilityMeasure Z] {c : ℝ}
      (hz : finiteLaw Z) (h : ENNReal.ofReal c ≤ CR.fisher Z C) :
      ENNReal.ofReal (c-e) < CR.fisher Z C := by
    by_cases hcz : 0 < c
    · exact ((ENNReal.ofReal_lt_ofReal_iff hcz).mpr (sub_lt_self _ he)).trans_le h
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
      exact fisher_pos hz.2 hC hn
  filter_upwards [eventual_gap hp hq hw ht htm hc hm hu (below Q hq ha)
    (below P hp hb) hU he] with i hi
  exact hre.le.trans hi

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.slope_floor] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
