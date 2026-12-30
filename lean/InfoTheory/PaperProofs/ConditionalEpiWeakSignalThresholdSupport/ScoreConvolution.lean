import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ProjectionLoss
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyPower
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeakTrace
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


open scoped ContDiff
open ContinuousLinearMap
open CR

theorem projected_trace_left {b g F : E → E} (hb : Score Q b) (hg : Score (Q ∗ P) g)
    (C : E →L[ℝ] E) (hf : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    Integrable (fun z : E × E => ⟪C (F (z.1+z.2)),b z.1⟫) (Q.prod P) ∧
    (∫ z : E × E, ⟪C (F (z.1+z.2)),b z.1⟫ ∂Q.prod P) =
      ∫ z : E × E, traceTerm C F (z.1+z.2) ∂Q.prod P := by
  let T (z : E × E) := traceTerm C F (z.1+z.2)
  let G (z : E × E) := ⟪C (F (z.1+z.2)),b z.1⟫
  have hm : Measurable (fun z : E × E => z.1+z.2) := measurable_fst.add measurable_snd
  have hiT : Integrable T (Q.prod P) := by
    have hf' := (weak_trace hg C hf hs).1
    rw [Measure.conv] at hf'
    exact (integrable_map_measure hf'.aestronglyMeasurable hm.aemeasurable).mp hf'
  have hb₂ : MemLp b 2 Q :=
    (memLp_two_iff_integrable_sq_norm hb.measurable.aestronglyMeasurable).mpr hb.finite
  obtain ⟨M,hM⟩ := (C.continuous.comp hf.continuous).bounded_above_of_compact_support
    (hs.comp_left C.map_zero)
  have hiG : Integrable G (Q.prod P) := by
    refine ((((hb₂.integrable (by norm_num)).norm).const_mul M).comp_fst P).mono'
      (((C.continuous.measurable.comp (hf.continuous.measurable.comp hm)).inner
        (hb.measurable.comp measurable_fst)).aestronglyMeasurable) ?_
    filter_upwards with z
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  refine ⟨hiG,?_⟩
  change (∫ z, G z ∂Q.prod P) = ∫ z, T z ∂Q.prod P
  rw [integral_prod_symm G hiG,integral_prod_symm T hiT]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let F' := F ∘ (Homeomorph.addRight y)
  have hh : ContDiff ℝ ∞ F' := hf.comp (contDiff_id.add contDiff_const)
  have hc : HasCompactSupport F' := hs.comp_homeomorph (Homeomorph.addRight y)
  have he (x : E) : traceTerm C F' x = traceTerm C F (x+y) := by
    have hder : HasFDerivAt F' (fderiv ℝ F (x+y)) x := by
      convert ((hf.differentiable (by simp) (x+y)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).add_const y)) using 1 <;> simp [F',Function.comp_def,comp_id]
    rw [traceTerm,traceTerm,hder.fderiv]
  have h := (weak_trace hb C hh hc).2.2
  simp_rw [he] at h
  exact h.symm

theorem projected_trace_right {b g F : E → E} (hb : Score P b) (hg : Score (Q ∗ P) g)
    (C : E →L[ℝ] E) (hf : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    Integrable (fun z : E × E => ⟪C (F (z.1+z.2)),b z.2⟫) (Q.prod P) ∧
    (∫ z : E × E, ⟪C (F (z.1+z.2)),b z.2⟫ ∂Q.prod P) =
      ∫ z : E × E, traceTerm C F (z.1+z.2) ∂Q.prod P := by
  have hg' : Score (P ∗ Q) g := by rwa [Measure.conv_comm]
  obtain ⟨hi,h⟩ := projected_trace_left (Q := P) (P := Q) hb hg' C hf hs
  refine ⟨by simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,add_comm] using hi.swap,?_⟩
  have hL := integral_prod_swap (μ := P) (ν := Q) (fun z => ⟪C (F (z.1+z.2)),b z.1⟫)
  have hR := integral_prod_swap (μ := P) (ν := Q) (fun z => traceTerm C F (z.1+z.2))
  simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using hL.trans (h.trans hR.symm)

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.projected_trace_left, ``Reverse.projected_trace_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
