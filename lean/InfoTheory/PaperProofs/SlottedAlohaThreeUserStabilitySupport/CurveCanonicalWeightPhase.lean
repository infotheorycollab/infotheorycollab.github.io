import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveCoefficientData
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBoundaryStraightening
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The principal argument of the actual asymmetric coefficient is
real analytic in the boundary charts and odd under conjugation. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Metric Set
open scoped Topology

theorem aloha_asymmetric_radial_coefficient_phase {P : Params3}
    (hB1 : P.Branch1) (law : ArrivalLaw) (C : RadialContour) {l r : ℝ}
    (hl : 0 < l) (hlr : l < r) (hr : r < P.yMax law)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0)
    (hD : ∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r)
    (hL : P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ))
    (hR : P.xPlusCurve law r = (C.outer : ℂ)) (hR1 : 1 < C.outer)
    (hF : frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
      (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r)) :
    let β := fun x => Complex.arg (P.radialBoundaryCoefficient law x)
    (∀ x ∈ frontier C.interiorSet,
      |β x| < Real.pi / 2 ∧ β (starRingEnd ℂ x) = -β x ∧
      ∀ p : HolomorphicBoundaryStraightening C.interiorSet x,
        AnalyticAt ℝ (fun t : ℝ => β (p.f t)) 0) ∧
    β (-C.inner : ℝ) = 0 ∧ β C.outer = 0 := by
  let c := P.radialBoundaryCoefficient law
  let β := fun x => Complex.arg (c x)
  have hdata := asymmetric_radial_coefficient_data hB1 law C hl hlr hr hDl hDr hD hL hR hR1 hF
  have hp (x : ℂ) (hx : x ∈ frontier C.interiorSet) :
      |β x| < Real.pi / 2 ∧ β (starRingEnd ℂ x) = -β x := by
    obtain ⟨y, _, _, _, _, _, _, hpos, _⟩ := hdata x hx
    have hb : |β x| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
    have hn : Complex.arg (c x) ≠ Real.pi := by
      intro hh
      change |Complex.arg (c x)| < Real.pi / 2 at hb
      rw [hh, abs_of_pos Real.pi_pos] at hb
      linarith [Real.pi_pos]
    exact ⟨hb, by simp only [β, c, radial_boundary_coefficient_conj, Complex.arg_conj, if_neg hn]⟩
  have hzero (t : ℝ) (ht : (t : ℂ) ∈ frontier C.interiorSet) : β t = 0 := by
    have hh : β t = -β t := by simpa only [Complex.conj_ofReal] using (hp t ht).2
    linarith
  refine ⟨fun x hx => ⟨(hp x hx).1, (hp x hx).2, ?_⟩, hzero _ ?_, hzero _ ?_⟩
  · intro p
    obtain ⟨y, _, hN, hy, hA, he, hc, hpos, hd⟩ := hdata x hx
    have hpa := p.analytic 0 (mem_ball_self p.radius_pos)
    obtain ⟨F, hFa, hF0, hFe⟩ := P.curve_analytic_coefficient_along_chart law
      (t := 0) (G := p.f) (by simpa only [ofReal_zero] using hpa)
      (by simpa only [ofReal_zero, p.value] using hN) hy hA
      (by simpa only [ofReal_zero, p.value] using he)
      (by simpa only [ofReal_zero, p.value] using hd)
    have hSlit : F ((0 : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [hF0, ofReal_zero, p.value, ← hc]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
    have hlog := (hFa.clog hSlit).im_ofReal
    apply hlog.congr
    exact Eventually.of_forall fun t => by simp only [Complex.log_im, hFe, β, c]
  · rw [← hL, hF]
    exact Or.inl ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩
  · rw [← hR, hF]
    exact Or.inl ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_asymmetric_radial_coefficient_phase
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
