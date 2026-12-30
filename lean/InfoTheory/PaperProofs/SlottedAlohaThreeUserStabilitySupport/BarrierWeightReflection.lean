import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AnalyticRealReflection
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBoundaryStraightening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Reflect the ratio of a continuous canonical weight and its
analytic boundary coefficient in local straightening coordinates. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

open Complex Filter Metric Set
open scoped Topology

theorem HolomorphicBoundaryStraightening.extend_weight {Ω : Set ℂ} {z : ℂ}
    (p : HolomorphicBoundaryStraightening Ω z)
    {W c D : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W Ω) (hWc : ContinuousOn W (closure Ω))
    (hPhase : ∀ x ∈ frontier Ω, ∃ s : ℝ, 0 < s ∧ W x = (s : ℂ) * c x)
    (hD : AnalyticAt ℂ D 0) (hD0 : D 0 ≠ 0)
    (he : ∀ᶠ w in 𝓝 (0 : ℂ), w.im = 0 → D w = c (p.f w)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ F =ᶠ[𝓝[closure Ω] z] W := by
  obtain ⟨s₀, hs₀, hs₀p⟩ := Metric.eventually_nhds_iff_ball.mp
    (hD.eventually_analyticAt.and ((hD.continuousAt.eventually_ne hD0).and he))
  let s := min s₀ p.r
  let U := ball (0 : ℂ) s
  have hs : 0 < s := lt_min hs₀ p.radius_pos
  have hSmall : U ⊆ ball (0 : ℂ) p.r := ball_subset_ball (min_le_right ..)
  have hProps (w : ℂ) (hw : w ∈ U) :
      AnalyticAt ℂ D w ∧ D w ≠ 0 ∧ (w.im = 0 → D w = c (p.f w)) :=
    hs₀p w (ball_subset_ball (min_le_left ..) hw)
  have hUp : MapsTo p.f (U ∩ {w | 0 < w.im}) Ω :=
    fun _ hw => p.inside ⟨hSmall hw.1, hw.2⟩
  have hClosed : MapsTo p.f (U ∩ {w | 0 ≤ w.im}) (closure Ω) := by
    intro w hw
    rcases eq_or_lt_of_le (show 0 ≤ w.im from hw.2) with h | h
    · exact frontier_subset_closure (p.on_boundary ⟨hSmall hw.1, h.symm⟩)
    · exact subset_closure (hUp ⟨hw.1, h⟩)
  let Q := fun w => W (p.f w) / D w
  have hfd : DifferentiableOn ℂ p.f (U ∩ {w | 0 < w.im}) := by
    intro w hw
    exact (p.analytic w (hSmall hw.1)).differentiableAt.differentiableWithinAt
  have hDd : DifferentiableOn ℂ D (U ∩ {w | 0 < w.im}) := by
    intro w hw
    exact (hProps w hw.1).1.differentiableAt.differentiableWithinAt
  have hQd : DifferentiableOn ℂ Q (U ∩ {w | 0 < w.im}) :=
    (hW.comp hfd hUp).div hDd (fun w hw => (hProps w hw.1).2.1)
  have hfc : ContinuousOn p.f (U ∩ {w | 0 ≤ w.im}) := by
    intro w hw
    exact (p.analytic w (hSmall hw.1)).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (U ∩ {w | 0 ≤ w.im}) := by
    intro w hw
    exact (hProps w hw.1).1.continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q (U ∩ {w | 0 ≤ w.im}) :=
    (hWc.comp hfc hClosed).div hDc (fun w hw => (hProps w hw.1).2.1)
  have hQr (w : ℂ) (hw : w ∈ U) (hwr : w.im = 0) : (Q w).im = 0 := by
    obtain ⟨t, _, ht⟩ := hPhase (p.f w) (p.on_boundary ⟨hSmall hw, hwr⟩)
    change (W (p.f w) / D w).im = 0
    rw [ht, ← (hProps w hw).2.2 hwr, mul_div_cancel_right₀ _ (hProps w hw).2.1, ofReal_im]
  have hConj : MapsTo (starRingEnd ℂ) U U := by
    intro w hw
    simpa only [U, mem_ball_zero_iff, Complex.norm_conj] using hw
  obtain ⟨H, hHd, hHq, _⟩ := aloha_real_boundary_reflection isOpen_ball hConj hQd hQc hQr
  have hFa := p.analytic 0 (mem_ball_self p.radius_pos)
  let R := hFa.hasStrictDerivAt.localInverse _ _ _ p.deriv_ne
  have hR0 : R z = 0 := by
    rw [← p.value]
    exact HasStrictFDerivAt.localInverse_apply_image ..
  have hRa : AnalyticAt ℂ R z := by
    rw [← p.value]
    exact hFa.analyticAt_localInverse p.deriv_ne
  have hRr0 : ∀ᶠ x in 𝓝 (p.f 0), p.f (R x) = x :=
    hFa.hasStrictDerivAt.eventually_right_inverse p.deriv_ne
  have hRr : ∀ᶠ x in 𝓝 z, p.f (R x) = x := by
    simpa only [p.value] using hRr0
  have hRu : ∀ᶠ x in 𝓝 z, R x ∈ U :=
    hRa.continuousAt.eventually_mem (by rw [hR0]; exact ball_mem_nhds 0 hs)
  have hHa : AnalyticAt ℂ H 0 := hHd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hs))
  let F := fun x => H (R x) * D (R x)
  have hFa' : AnalyticAt ℂ F z :=
    ((show AnalyticAt ℂ H (R z) from hR0.symm ▸ hHa).comp hRa).mul
      ((show AnalyticAt ℂ D (R z) from hR0.symm ▸ hD).comp hRa)
  refine ⟨F, hFa', ?_⟩
  filter_upwards [nhdsWithin_le_nhds hRr, nhdsWithin_le_nhds hRu,
    eventually_mem_nhdsWithin (a := z) (s := closure Ω)] with x hxR hxU hx
  have hside : 0 ≤ (R x).im := by
    by_contra! h
    have ho := p.outside ⟨hSmall hxU, h⟩
    apply ho
    rw [hxR]
    exact hx
  change H (R x) * D (R x) = W x
  rw [hHq ⟨hxU, hside⟩]
  change W (p.f (R x)) / D (R x) * D (R x) = W x
  rw [div_mul_cancel₀ _ (hProps (R x) hxU).2.1, hxR]

open Lean Elab Command in
run_cmd do
  let n := ``HolomorphicBoundaryStraightening.extend_weight
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
