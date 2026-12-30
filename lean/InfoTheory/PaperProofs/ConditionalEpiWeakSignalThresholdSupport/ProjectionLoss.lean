import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.DenseTests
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


open scoped ContDiff
variable [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem inner_toLp_eq {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, ⟪f x,g x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem norm_toLp_sq {f : Ω → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,inner_toLp_eq hf hf]
  simp_rw [real_inner_self_eq_norm_sq]

theorem residual_orthogonal {U r : Ω → E} (hU : Measurable U)
    [IsProbabilityMeasure (μ.map U)] {b : E → E}
    (hb : MemLp b 2 (μ.map U)) (hbmeas : Measurable b)
    (hr : MemLp r 2 μ)
    (htest : ∀ F : E → E, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∫ x, ⟪F (U x),r x⟫ ∂μ) = 0) :
    (∫ x, ⟪b (U x),r x⟫ ∂μ) = 0 := by
  have hBu : MemLp (fun x => b (U x)) 2 μ := hb.comp_of_map hU.aemeasurable
  let B := hBu.toLp (fun x => b (U x))
  let R := hr.toLp r
  rw [← inner_toLp_eq hBu hr]
  change ⟪B,R⟫ = 0
  by_contra hne
  let e := |⟪B,R⟫| / (1+‖R‖)
  have he : 0 < e := div_pos (abs_pos.mpr hne) (by positivity)
  obtain ⟨F,hF,hc,happrox⟩ := dense_l2_tests hb he
  have hFm := hF.continuous.memLp_of_hasCompactSupport (μ := μ.map U) (p := 2) hc
  have hFu : MemLp (fun x => F (U x)) 2 μ := hFm.comp_of_map hU.aemeasurable
  let G := hFu.toLp (fun x => F (U x))
  have hG : ⟪G,R⟫ = 0 := (inner_toLp_eq hFu hr).trans (htest F hF hc)
  have hDiff := hBu.sub hFu
  have hd : hDiff.toLp _ = B-G := by
    apply Lp.ext
    filter_upwards [hDiff.coeFn_toLp,Lp.coeFn_sub B G,hBu.coeFn_toLp,hFu.coeFn_toLp] with x ha hb' hc' hd'
    change B x = b (U x) at hc'
    change G x = F (U x) at hd'
    rw [ha,hb']
    simp only [Pi.sub_apply, hc', hd']
  have hd₂ : Measurable (fun w => ‖b w-F w‖^2) :=
    (hbmeas.sub hF.continuous.measurable).norm.pow_const 2
  have hn : ‖B-G‖^2 ≤ e^2 := by
    rw [← hd,norm_toLp_sq hDiff]
    change (∫ x, ‖b (U x)-F (U x)‖^2 ∂μ) ≤ _
    rwa [← integral_map hU.aemeasurable hd₂.aestronglyMeasurable]
  have hn' : ‖B-G‖ ≤ e := (sq_le_sq₀ (norm_nonneg _) he.le).mp hn
  have hi := norm_inner_le_norm (𝕜 := ℝ) (B-G) R
  rw [inner_sub_left,hG,sub_zero,Real.norm_eq_abs] at hi
  have hlt : e*‖R‖ < |⟪B,R⟫| := by
    rw [show |⟪B,R⟫| = e*(1+‖R‖) from (div_mul_cancel₀ _ (by positivity)).symm]
    linarith
  exact (not_lt_of_ge (hi.trans (mul_le_mul_of_nonneg_right hn' (norm_nonneg _)))) hlt

/-- Orthogonal projection of a score also decomposes every linearly weighted squared norm. -/
theorem projection_energy {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {U V : Ω → E} (hU : Measurable U)
    [IsProbabilityMeasure (μ.map U)] {b : E → E} (hb : CR.Score (μ.map U) b)
    (hV : MemLp V 2 μ)
    (hproj : ∀ F : E → E, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∫ x, ⟪F (U x),V x-b (U x)⟫ ∂μ) = 0)
    (D : E →L[ℝ] F) :
    (∫ x, ‖D (V x)‖^2 ∂μ) =
      (∫ x, ‖D (b (U x))‖^2 ∂μ) + ∫ x, ‖D (V x-b (U x))‖^2 ∂μ := by
  have hmem : MemLp b 2 (μ.map U) :=
    (memLp_two_iff_integrable_sq_norm hb.measurable.aestronglyMeasurable).mpr hb.finite
  have hu : MemLp (fun x => b (U x)) 2 μ := hmem.comp_of_map hU.aemeasurable
  have hr := hV.sub hu
  let T := D.adjoint.comp D
  have hz := residual_orthogonal hU
    (hmem.continuousLinearMap_comp T) (T.continuous.measurable.comp hb.measurable) hr hproj
  have hin : (∫ x, ⟪D (b (U x)),D (V x-b (U x))⟫ ∂μ) = 0 := by
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hz
    exact (D.adjoint_inner_left _ _).symm
  have ha := hu.continuousLinearMap_comp D
  have hc : MemLp (fun x => D (V x-b (U x))) 2 μ := hr.continuousLinearMap_comp D
  have ha' := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hc' := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc
  have hi₀ : Integrable (fun x => ⟪D (b (U x)), D (V x-b (U x))⟫) μ := by
    refine (L2.integrable_inner (ha.toLp _) (hc.toLp _)).congr ?_
    filter_upwards [ha.coeFn_toLp, hc.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hi := hi₀.const_mul (2:ℝ)
  calc
    _ = ∫ x, ‖D (b (U x))‖^2 + 2 * ⟪D (b (U x)),D (V x-b (U x))⟫ +
        ‖D (V x-b (U x))‖^2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← norm_add_sq_real, ← map_add, show b (U x) + (V x-b (U x)) = V x by abel]
    _ = _ := by
      have hs := integral_add (ha'.add hi) hc'
      simp only [Pi.add_apply] at hs
      rw [hs, integral_add ha' hi, integral_const_mul, hin, mul_zero, add_zero]

theorem projection_rigidity {U V : Ω → E} (hU : Measurable U)
    [IsProbabilityMeasure (μ.map U)] {b : E → E} (hb : CR.Score (μ.map U) b)
    (hV : MemLp V 2 μ)
    (hproj : ∀ F : E → E, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∫ x, ⟪F (U x),V x-b (U x)⟫ ∂μ) = 0)
    (he : (∫ x, ‖V x‖^2 ∂μ) = ∫ x, ‖b (U x)‖^2 ∂μ) :
    V =ᵐ[μ] fun x => b (U x) := by
  have hmem : MemLp b 2 (μ.map U) :=
    (memLp_two_iff_integrable_sq_norm hb.measurable.aestronglyMeasurable).mpr hb.finite
  have hBu : MemLp (fun x => b (U x)) 2 μ := hmem.comp_of_map hU.aemeasurable
  have hr := hV.sub hBu
  have hl := projection_energy hU hb hV hproj (ContinuousLinearMap.id ℝ E)
  simp only [ContinuousLinearMap.id_apply] at hl
  have hz : (∫ x, ‖V x-b (U x)‖^2 ∂μ) = 0 := by linarith only [hl,he]
  have hR := (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr
  have hall := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hR).mp hz
  filter_upwards [hall] with x hx
  change ‖V x-b (U x)‖^2 = 0 at hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.inner_toLp_eq, ``Reverse.norm_toLp_sq, ``Reverse.residual_orthogonal, ``Reverse.projection_energy, ``Reverse.projection_rigidity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
