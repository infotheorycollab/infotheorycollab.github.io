import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AnalyticLineGluing
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Schwarz reflection for continuous real boundary values. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Topology

/-- A holomorphic function that extends continuously with real boundary
values on the straightened contour has a holomorphic reflection. -/
theorem aloha_real_boundary_reflection {U : Set ℂ} (hU : IsOpen U)
    (hconj : MapsTo (starRingEnd ℂ) U U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hFc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hR : ∀ z ∈ U, z.im = 0 → (f z).im = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ EqOn H f (U ∩ {z | 0 ≤ z.im}) ∧
      EqOn H (fun z => conj (f (conj z))) (U ∩ {z | z.im < 0}) := by
  let g := fun z : ℂ => conj (f (conj z))
  let H := fun z : ℂ => if 0 ≤ z.im then f z else g z
  have hGc : ContinuousOn g (U ∩ {z | z.im ≤ 0}) :=
    Complex.continuous_conj.comp_continuousOn (hFc.comp Complex.continuous_conj.continuousOn
      (fun z hz => ⟨hconj hz.1, by
        change 0 ≤ (conj z).im
        rw [Complex.conj_im]
        exact neg_nonneg.mpr hz.2⟩))
  have hHc : ContinuousOn H U := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro z ⟨hz, hF⟩
      have him : z.im = 0 := by simpa only [frontier_setOfPred_le_im, mem_setOf_eq] using hF
      have hz' : conj z = z := Complex.ext (by simp) (by simp [him])
      rw [show g z = conj (f (conj z)) from rfl, hz']
      exact Complex.ext (by simp) (by simp [hR z hz him])
    · rw [(isClosed_le continuous_const continuous_im).closure_eq]
      exact hFc
    · simpa only [not_le, closure_setOfPred_im_lt] using hGc
  refine ⟨H, aloha_analytic_line_glue hU hHc ?_, fun z hz => if_pos hz.2,
    fun z hz => if_neg hz.2.not_ge⟩
  intro z hz hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hcz : conj z ∈ U ∩ {w : ℂ | 0 < w.im} :=
      ⟨hconj hz, by
        change 0 < (conj z).im
        rw [Complex.conj_im]
        exact neg_pos.mpr h⟩
    have hF := hf.differentiableAt ((hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds hcz)
    have hg := hF.conj_conj
    simp only [Complex.conj_conj] at hg
    apply hg.congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const h] with w hw
    exact if_neg hw.not_ge
  · have hF := hf.differentiableAt ((hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
      (show z ∈ U ∩ {w : ℂ | 0 < w.im} from ⟨hz, h⟩))
    apply hF.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt h] with w hw
    exact if_pos hw.le

open Lean Elab Command in
run_cmd do
  let n := ``aloha_real_boundary_reflection
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
