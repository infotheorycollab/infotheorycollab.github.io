import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TaylorEnvelope
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped ContDiff RealInnerProductSpace
namespace Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {V : E → ℝ} {v : E}

open Weak
variable {P : Measure E} [IsProbabilityMeasure P] {A : E →L[ℝ] E}

theorem Law.envelope_int (h : Law V Q) (ha : Upper V A)
    (hi : Integrable (fun w => ‖w‖^2) P) {ε : ℝ} (he : 0 < ε) :
    Integrable (envelope V ε) (Q.prod P) :=
  integrable_of_le_of_le (h.envelope_cont ε).aestronglyMeasurable
    (Eventually.of_forall fun _ => le_max_left _ _) (Eventually.of_forall (h.envelope_le ha he))
    (h.hess_int ha hi).1 ((quad_int A hi).comp_snd Q)

theorem Law.expected_limit (h : Law V Q) (ha : Upper V A)
    (hi : Integrable (fun w => ‖w‖^2) P) :
    Tendsto (fun ε => ∫ z, envelope V ε z ∂Q.prod P) (𝓝[>] 0)
      (𝓝 (∫ z, hess V z ∂Q.prod P)) := by
  have hm := (h.hess_int ha hi).1.norm.add ((quad_int A hi).comp_snd Q).norm
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε => (h.envelope_cont ε).aestronglyMeasurable) ?_
    hm (Eventually.of_forall h.envelope_limit)
  filter_upwards [self_mem_nhdsWithin] with ε he
  filter_upwards with z
  change ‖envelope V ε z‖ ≤ ‖hess V z‖ + ‖quad A z.2‖
  simp only [Real.norm_eq_abs]
  have ht : hess V z ≤ envelope V ε z := le_max_left _ _
  exact abs_le.mpr ⟨by linarith [neg_abs_le (hess V z),abs_nonneg (quad A z.2)],
    (h.envelope_le ha he z).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

theorem Law.upper (h : Law V Q) (ha : Upper V A)
    (hi : Integrable (fun w => ‖w‖^2) P) {ε : ℝ} (he : 0 < ε) :
    pairInfo (signal P Q ε) ≤
      ENNReal.ofReal (ε^2 / 2 * ∫ z, envelope V ε z ∂Q.prod P) := by
  obtain ⟨hs,hz,_⟩ := h.lin_int ha hi
  have hd := h.envelope_int ha hi he
  let B z := ε * lin V z + ε^2 / 2 * envelope V ε z
  have hb : Integrable B (Q.prod P) := (hs.const_mul ε).add (hd.const_mul _)
  have hu (z) : changeV V ε z ≤ B z := by
    have hl : rem V ε z ≤ envelope V ε z := le_max_right _ _
    have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ε^2 / 2)
    have hx : ε^2 / 2 * rem V ε z = changeV V ε z - ε * lin V z := by
      unfold rem
      field_simp
    rw [hx] at hh
    exact sub_le_iff_le_add'.mp hh
  refine (h.cost P ε hb hu).2.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (integral_mono (h.cost P ε hb hu).1 hb hu).trans ?_
  unfold B
  rw [integral_add (hs.const_mul ε) (hd.const_mul _),integral_const_mul,integral_const_mul,hz,
    mul_zero,zero_add]

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.envelope_int, ``Potential.Law.expected_limit, ``Potential.Law.upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
