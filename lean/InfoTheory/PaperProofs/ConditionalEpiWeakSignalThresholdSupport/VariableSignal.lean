import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.UniformSignal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ObjectiveContinuous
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

theorem variable_lower (W : ι → Measure E) [∀ i, IsProbabilityMeasure (W i)]
    (D : ι → (E →L[ℝ] E)) (hD : Tendsto D l (𝓝 C))
    (he : Tendsto ε l (𝓝[>] 0))
    (h : ∀ i, Integrable (fun w => ‖w‖^2) (W i))
    (hc : ∀ i, Moments (center (W i)) (D i))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hu : ∀ i (n : ℕ), tail (center (W i)) n ≤ a n) :
    CR.fisher Q C ≤ liminf (fun i => scaled (W i) Q (ε i)) l := by
  refine iSup_le fun φ => iSup_le fun hf => iSup_le fun hs => ?_
  have hg : ContDiff ℝ ∞ (fderiv ℝ φ) := hf.fderiv_right (by simp)
  obtain ⟨B,hb⟩ := hf.continuous.bounded_above_of_compact_support hs
  obtain ⟨K,hk⟩ := hg.continuous.bounded_above_of_compact_support (hs.fderiv ℝ)
  obtain ⟨H,hh⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hs.fderiv ℝ).fderiv ℝ)
  have hK := (norm_nonneg _).trans (hk 0)
  let J := CR.objective Q C φ
  have hsub : Tendsto (fun n => J-2*K*a n) atTop (𝓝 J) := by
    have hconst : Tendsto (fun _ : ℕ => J) atTop (𝓝 J) := tendsto_const_nhds
    simpa only [mul_zero,sub_zero] using hconst.sub (ha.const_mul (2*K))
  have ht := (ENNReal.continuous_ofReal.tendsto J).comp hsub
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have hj := ((objective_continuous Q hf hs).tendsto C).comp hD
  have htr : Continuous (fun A : E →L[ℝ] E => LinearMap.trace ℝ E A.toLinearMap) := by
    simpa [traceOp] using (traceOp (ContinuousLinearMap.id ℝ E)).toContinuousLinearMap.continuous
  have henv : Continuous (fun x : (E →L[ℝ] E) × ℝ => envelope x.1 B K H n (a n) x.2) := by
    unfold envelope
    have htrace : Continuous (fun x : (E →L[ℝ] E) × ℝ => LinearMap.trace ℝ E x.1.toLinearMap) :=
      htr.comp continuous_fst
    have hnorm : Continuous (fun x : (E →L[ℝ] E) × ℝ => ‖x.1‖) := continuous_fst.norm
    refine (continuous_const.add (continuous_snd.mul ((continuous_const.mul htrace).add
      ((continuous_const.mul hnorm).mul htrace.sqrt)))).add ?_
    fun_prop
  have hx := (henv.tendsto (C,0)).comp
    (hD.prodMk_nhds (he.mono_right nhdsWithin_le_nhds))
  have hzero : envelope C B K H n (a n) 0 = 2*K*a n := by simp [envelope]
  have hz : Tendsto (fun i => ENNReal.ofReal (CR.objective Q (D i) φ -
      envelope (D i) B K H n (a n) (ε i))) l (𝓝 (ENNReal.ofReal (J - 2*K*a n))) := by
    exact hzero ▸ (ENNReal.continuous_ofReal.tendsto _).comp (hj.sub hx)
  refine hz.liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [he.eventually self_mem_nhdsWithin] with i hi
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (scaled_lower Q (h i) (hc i) (Nat.cast_nonneg n) hi (hf.differentiable (by simp))
      (hg.differentiable (by simp)) hb hk hh)
  apply sub_le_sub_left
  unfold Weak.penalty envelope
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left (hu i n) (by positivity)) _) _

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.variable_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
