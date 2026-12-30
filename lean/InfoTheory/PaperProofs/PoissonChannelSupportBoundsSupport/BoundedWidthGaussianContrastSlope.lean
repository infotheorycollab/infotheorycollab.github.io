import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianContrastDerivative
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianCurveContinuity
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianCurvatureMargin
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianWidthScore

/-! # Continuity of the Gaussian contrast width derivative -/

open scoped Topology
open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The Gaussian width derivative of the central-versus-endpoint contrast,
with a fixed central testing position. -/
noncomputable def symBinaryGaussContrastWidthSlope (a t : ℝ) : ℝ :=
  let w := fun s => deriv (fun x => symBinaryGaussDiv x s) a
  let d := deriv (symBinaryGaussDiv a)
  w t - (w a + w (-a) + d a - d (-a)) / 2

theorem symBinaryGaussDiv_width_slope_continuousAt {a t : ℝ} (ha : 0 < a) :
    ContinuousAt (fun x : ℝ × ℝ => deriv (fun u => symBinaryGaussDiv u x.2) x.1) (a, t) := by
  let L := fun x : ℝ × ℝ => deriv (symBinaryGaussDiv x.1) x.2
  let C := fun x : ℝ × ℝ => deriv (deriv (symBinaryGaussDiv x.1)) x.2
  let F := fun x : ℝ × ℝ => x.1 ^ 2 - x.2 * (x.2 - L x) - (1 - C x)
  have hL : Continuous L := symBinaryGaussDiv_slope_joint_continuous
  have hC : Continuous C := symBinaryGaussDiv_curvature_joint_continuous
  have hF : Continuous F := ((continuous_fst.pow 2).sub
    (continuous_snd.mul (continuous_snd.sub hL))).sub (continuous_const.sub hC)
  have hf : ContinuousAt (fun x : ℝ × ℝ => F x / x.1) (a, t) :=
    hF.continuousAt.div continuous_fst.continuousAt ha.ne'
  apply hf.congr_of_eventuallyEq
  have hfst : ContinuousAt (fun x : ℝ × ℝ => x.1) (a, t) := continuous_fst.continuousAt
  have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 (a, t), 0 < x.1 :=
    hfst.preimage_mem_nhds (Ioi_mem_nhds ha)
  filter_upwards [hnear] with x hx
  exact (eq_div_iff hx.ne').2 (by
    dsimp only [F, L, C]
    rw [mul_comm]
    exact symBinaryGaussDiv_scaled_width_deriv_eq x.1 x.2)

theorem symBinaryGaussContrastWidthSlope_continuousAt {a t : ℝ} (ha : 0 < a) :
    ContinuousAt (fun x : ℝ × ℝ => symBinaryGaussContrastWidthSlope x.1 x.2) (a, t) := by
  let W := fun x : ℝ × ℝ => deriv (fun u => symBinaryGaussDiv u x.2) x.1
  let L := fun x : ℝ × ℝ => deriv (symBinaryGaussDiv x.1) x.2
  let atRight := fun x : ℝ × ℝ => (x.1, x.1)
  let atLeft := fun x : ℝ × ℝ => (x.1, -x.1)
  have hR : Continuous atRight := continuous_fst.prodMk continuous_fst
  have hL : Continuous atLeft := continuous_fst.prodMk continuous_fst.neg
  have hW₀ : ContinuousAt W (a, t) := symBinaryGaussDiv_width_slope_continuousAt ha
  have hWR : ContinuousAt W (atRight (a, t)) := symBinaryGaussDiv_width_slope_continuousAt ha
  have hWL : ContinuousAt W (atLeft (a, t)) := symBinaryGaussDiv_width_slope_continuousAt ha
  have hL₀ : Continuous L := symBinaryGaussDiv_slope_joint_continuous
  have h := hW₀.sub (((((hWR.comp hR.continuousAt).add (hWL.comp hL.continuousAt)).add
    (hL₀.comp hR).continuousAt).sub (hL₀.comp hL).continuousAt).div_const 2)
  exact h

private lemma strict_lower_bound_on_rectangle {aStar c : ℝ} {K : ℝ × ℝ → ℝ}
    (haStar : 0 < aStar) (hK : ContinuousAt K (aStar, (0 : ℝ))) (hlt : c < K (aStar, 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ aStar / 4 ∧
      ∀ a ∈ Icc (aStar - δ) (aStar + δ), ∀ t ∈ Icc (-δ) δ, c < K (a, t) := by
  have hNear : K ⁻¹' Ioi c ∈ 𝓝 (aStar, (0 : ℝ)) := hK.preimage_mem_nhds (Ioi_mem_nhds hlt)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := min (R / 2) (aStar / 4)
  have hδ : 0 < δ := lt_min (div_pos hR (by norm_num)) (div_pos haStar (by norm_num))
  have hδr : δ ≤ R / 2 := min_le_left _ _
  refine ⟨δ, hδ, min_le_right _ _, fun a ha t ht => ?_⟩
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt, abs_lt]
  exact ⟨⟨by linarith only [ha.1, hδr, hR], by linarith only [ha.2, hδr, hR]⟩,
    ⟨by linarith only [ht.1, hδr, hR], by linarith only [ht.2, hδr, hR]⟩⟩

/-- Near a transverse Gaussian crossing, the fixed-testing contrast has a
positive width derivative throughout a fixed rectangle. -/
theorem symBinaryGaussContrastWidthSlope_positive_near {aStar : ℝ}
    (haStar : 0 < aStar) (hder : 0 < deriv symBinaryGaussContrast aStar) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ aStar / 4 ∧ 0 < c ∧
      ∀ a ∈ Icc (aStar - δ) (aStar + δ), ∀ t ∈ Icc (-δ) δ,
        c < symBinaryGaussContrastWidthSlope a t := by
  let K := fun x : ℝ × ℝ => symBinaryGaussContrastWidthSlope x.1 x.2
  let c := deriv symBinaryGaussContrast aStar / 2
  have hc : 0 < c := div_pos hder (by norm_num)
  have hval : K (aStar, 0) = deriv symBinaryGaussContrast aStar :=
    (symBinaryGaussContrast_deriv_eq_width_parts aStar).symm
  have hlt : c < K (aStar, 0) := by
    rw [hval]
    exact half_lt_self hder
  have hc₀ : ContinuousAt K (aStar, (0 : ℝ)) := symBinaryGaussContrastWidthSlope_continuousAt haStar
  obtain ⟨δ, hδ, hδa, hRect⟩ := strict_lower_bound_on_rectangle haStar hc₀ hlt
  exact ⟨δ, c, hδ, hδa, hc, hRect⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_width_slope_continuousAt,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussContrastWidthSlope_continuousAt,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussContrastWidthSlope_positive_near] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
