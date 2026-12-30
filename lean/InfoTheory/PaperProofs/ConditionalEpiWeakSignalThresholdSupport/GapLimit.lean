import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NoiseLimit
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

theorem eventual_info_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ≥0∞} {a : ℝ≥0∞} (h : a ≤ liminf F l) {b : ℝ}
    (hf : ∀ᶠ i in l, F i ≠ ∞) (hb : ENNReal.ofReal b < a) :
    ∀ᶠ i in l, b ≤ (F i).toReal := by
  filter_upwards [hf,eventually_lt_of_lt_liminf (hb.trans_le h)] with i hi hj
  by_cases h0 : 0 ≤ b
  · exact (ENNReal.ofReal_le_iff_le_toReal hi).mp hj.le
  · exact (le_of_not_ge h0).trans ENNReal.toReal_nonneg

/-- The lower bound with both Fisher terms represented by strict finite
approximants. This also treats an infinite Fisher integral. -/
theorem gap_from_limits {W : ℕ → Measure E} [∀ i, IsProbabilityMeasure (W i)]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : ∀ i, finiteLaw (W i))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (htm : Tendsto (fun i => (t i)^2 * ∫ x, ‖x‖^2 ∂W i) atTop (𝓝 0))
    {a b U : ℝ}
    (ha : ENNReal.ofReal a < liminf (fun i => scaled (W i) Q (t i)) atTop)
    (hb : ENNReal.ofReal b < liminf (fun i => scaled (W i) P (t i)) atTop)
    (hU : ∀ᶠ i in atTop, power (W i) ≤ U)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop,
      power Q * power P * ((a+b) / finrank ℝ E) - U * power (Q ∗ P) - ε ≤
      commonGap Q P (W i) (t i) := by
  have hfinite (Z : Measure E) [IsProbabilityMeasure Z] (hz : finiteLaw Z) (i : ℕ) :
      scaled (W i) Z (t i) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (noise_identity hz.1 hz.2 (hw i).2 (t i)).2.1
  have h₁ := eventual_info_bound le_rfl (Eventually.of_forall (hfinite Q hq)) ha
  have h₂ := eventual_info_bound le_rfl (Eventually.of_forall (hfinite P hp)) hb
  have hlim := (small_power (hq.conv hp) W (fun i => (hw i).2) htm).const_mul U
  filter_upwards [h₁,h₂,hU,ht.eventually self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with i hxi hyi hui hti hli
  have hi := common_lower hq hp (hw i).2 (show 0 < t i from hti)
  refine le_trans ?_ hi
  have hJ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add hxi hyi) (by positivity : 0 ≤ (finrank ℝ E : ℝ)))
    (mul_nonneg (power_pos Q).le (power_pos P).le)
  have hE := mul_le_mul_of_nonneg_right hui (power_pos (signal (W i) (Q ∗ P) (t i)).snd).le
  linarith

/-- The lower bound with both Fisher terms represented by strict finite
approximants. This also treats an infinite Fisher integral. -/
theorem eventual_gap {W : ℕ → Measure E} [∀ i, IsProbabilityMeasure (W i)]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : ∀ i, finiteLaw (W i))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (htm : Tendsto (fun i => (t i)^2 * ∫ x, ‖x‖^2 ∂W i) atTop (𝓝 0))
    {C : E →L[ℝ] E} (hc : ∀ i, Moments (center (W i)) C)
    {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0))
    (hu : ∀ i (n : ℕ), tail (center (W i)) n ≤ m n)
    {a b U : ℝ} (ha : ENNReal.ofReal a < CR.fisher Q C)
    (hb' : ENNReal.ofReal b < CR.fisher P C) (hU : ∀ i, power (W i) ≤ U)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop,
      power Q * power P * ((a+b) / finrank ℝ E) - U * power (Q ∗ P) - ε ≤
      commonGap Q P (W i) (t i) := by
  exact gap_from_limits hp hq hw ht htm
    (ha.trans_le (uniform_lower Q W ht (fun i => (hw i).2) hc hm hu))
    (hb'.trans_le (uniform_lower P W ht (fun i => (hw i).2) hc hm hu)) (Eventually.of_forall hU) he

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.eventual_info_bound, ``Reverse.gap_from_limits, ``Reverse.eventual_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
