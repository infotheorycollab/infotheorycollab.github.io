import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScaledSignal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P] {R : ℝ}

open scoped ContDiff

variable (Q : Measure E) [IsProbabilityMeasure Q] {C : E →L[ℝ] E}
  {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ}

def envelope (C : E →L[ℝ] E) (B D H R a t : ℝ) :=
  2*D*a + t * (2*R*H*LinearMap.trace ℝ E C.toLinearMap +
    2*B*D*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap)) +
    2*exp (2*t*R*B)/3 * t * R * B^3 * ‖C‖

/-- The signal law may vary along any filter, provided all centered
second moments have a common vanishing tail bound. -/
theorem uniform_lower (W : ι → Measure E) [∀ i, IsProbabilityMeasure (W i)]
    (he : Tendsto ε l (𝓝[>] 0))
    (h : ∀ i, Integrable (fun w => ‖w‖^2) (W i))
    (hc : ∀ i, Moments (center (W i)) C)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hu : ∀ i (n : ℕ), tail (center (W i)) n ≤ a n) :
    CR.fisher Q C ≤ liminf (fun i => scaled (W i) Q (ε i)) l := by
  refine iSup_le fun φ => iSup_le fun hf => iSup_le fun hs => ?_
  have hg : ContDiff ℝ ∞ (fderiv ℝ φ) := hf.fderiv_right (by simp)
  obtain ⟨B,hb⟩ := hf.continuous.bounded_above_of_compact_support hs
  obtain ⟨D,hd⟩ := hg.continuous.bounded_above_of_compact_support (hs.fderiv ℝ)
  obtain ⟨H,hh⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hs.fderiv ℝ).fderiv ℝ)
  have hD := (norm_nonneg _).trans (hd 0)
  let J := CR.objective Q C φ
  have ht : Tendsto (fun n => ENNReal.ofReal (J - 2*D*a n)) atTop (𝓝 (ENNReal.ofReal J)) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := J)).sub (ha.const_mul (2*D)))
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  let b := fun t => ENNReal.ofReal (J - envelope C B D H n (a n) t)
  have hb' : Continuous b := by
    exact ENNReal.continuous_ofReal.comp (show Continuous (fun t => J - envelope C B D H n (a n) t) by unfold envelope; fun_prop)
  have hlim : Tendsto (fun i => b (ε i)) l (𝓝 (ENNReal.ofReal (J - 2*D*a n))) := by
    simpa [Function.comp_def,b,envelope] using
      ((hb'.tendsto 0).comp (he.mono_right nhdsWithin_le_nhds))
  refine hlim.liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [he.eventually self_mem_nhdsWithin] with i hi
  refine (ENNReal.ofReal_le_ofReal ?_).trans (scaled_lower Q (h i) (hc i)
    (Nat.cast_nonneg n) hi (hf.differentiable (by simp)) (hg.differentiable (by simp)) hb hd hh)
  apply sub_le_sub_left
  unfold penalty envelope
  exact add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (hu i n) (by positivity)) _) _

theorem universal_lower (h : Integrable (fun w => ‖w‖^2) P) (hc : Moments (center P) C) :
    CR.fisher Q C ≤ liminf (scaled P Q) (𝓝[>] 0) :=
  uniform_lower Q (fun _ : ℝ => P) tendsto_id (fun _ => h) (fun _ => hc)
    (tail_limit (center_second P h)) (fun _ _ => le_rfl)

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.uniform_lower, ``Weak.universal_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
