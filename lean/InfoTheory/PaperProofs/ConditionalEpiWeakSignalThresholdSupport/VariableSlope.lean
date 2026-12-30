import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.VariableSignal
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


/-- The strict real lower approximation works even when the limiting
Fisher integrals are infinite, and allows the noise entropy power to vary. -/
theorem variable_slope {W : ℕ → Measure E} [∀ i, IsProbabilityMeasure (W i)]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : ∀ i, finiteLaw (W i))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (htm : Tendsto (fun i => (t i)^2 * ∫ x, ‖x‖^2 ∂W i) atTop (𝓝 0))
    {C : E →L[ℝ] E} (D : ℕ → E →L[ℝ] E) (hD : Tendsto D atTop (𝓝 C))
    (hc : ∀ i, Moments (center (W i)) (D i))
    {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0))
    (hu : ∀ i (n : ℕ), tail (center (W i)) n ≤ m n)
    (hX : 0 < CR.fisher Q C) (hY : 0 < CR.fisher P C)
    {a b U r : ℝ} (ha : ENNReal.ofReal a ≤ CR.fisher Q C)
    (hb : ENNReal.ofReal b ≤ CR.fisher P C)
    (hU : Tendsto (fun i => power (W i)) atTop (𝓝 U))
    (hr : r < power Q * power P * ((a+b) / finrank ℝ E) - U * power (Q ∗ P)) :
    ∀ᶠ i in atTop, r ≤ commonGap Q P (W i) (t i) := by
  let f (e : ℝ) := power Q * power P * ((a-e+(b-e)) / (finrank ℝ E : ℝ)) -
    (U+e)*power (Q ∗ P)-e
  have hcont : Continuous f := by unfold f; fun_prop
  have hnear : ∀ᶠ e in 𝓝 (0:ℝ), r < f e :=
    (hcont.tendsto 0).eventually (lt_mem_nhds (by simpa [f] using hr))
  obtain ⟨e,he,hre⟩ := Filter.Eventually.exists <|
    Filter.Eventually.and (f := 𝓝[>] (0:ℝ)) self_mem_nhdsWithin
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds hnear)
  change 0 < e at he
  have below {c : ℝ} {j : ℝ≥0∞} (hj : 0 < j) (h : ENNReal.ofReal c ≤ j) :
      ENNReal.ofReal (c-e) < j := by
    by_cases hp' : 0 < c
    · exact ((ENNReal.ofReal_lt_ofReal_iff hp').mpr (sub_lt_self _ he)).trans_le h
    · rwa [ENNReal.ofReal_eq_zero.mpr (by linarith)]
  have hx := variable_lower Q W D hD ht (fun i => (hw i).2) hc hm hu
  have hy := variable_lower P W D hD ht (fun i => (hw i).2) hc hm hu
  have hz := hU.eventually (gt_mem_nhds (lt_add_of_pos_right U he))
  filter_upwards [gap_from_limits hp hq hw ht htm ((below hX ha).trans_le hx)
    ((below hY hb).trans_le hy) (hz.mono fun _ h => h.le) he] with i hi
  exact hre.le.trans hi

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.variable_slope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
