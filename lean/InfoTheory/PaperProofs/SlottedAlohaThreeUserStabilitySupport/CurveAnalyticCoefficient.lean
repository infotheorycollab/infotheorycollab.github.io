import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveCoefficientParameter

/-! The exact oblique coefficient has a holomorphic extension in any
local analytic parameter of the asymmetric boundary. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter
open scoped Topology

def radialBoundaryCoefficient (P : Params3) (law : ArrivalLaw) (x : ℂ) : ℂ :=
  P.bcCoeff x (P.curveParameterByRadius law (Complex.normSq x))

theorem radial_boundary_coefficient_at_parameter (P : Params3) (law : ArrivalLaw)
    {x : ℂ} {y : ℝ} (hρ : 0 < Complex.normSq x) (hy : 0 < y) (hA : P.coeffA law y ≠ 0)
    (he : Complex.normSq x = P.coeffC law y / P.coeffA law y) :
    P.radialBoundaryCoefficient law x = P.bcCoeff x (y : ℂ) := by
  unfold radialBoundaryCoefficient
  rw [(P.curve_parameterByRadius_at_boundary law hρ hy hA he).1]

theorem radial_boundary_coefficient_conj (P : Params3) (law : ArrivalLaw) (x : ℂ) :
    P.radialBoundaryCoefficient law (starRingEnd ℂ x) =
      starRingEnd ℂ (P.radialBoundaryCoefficient law x) := by
  cases law <;>
    simp [radialBoundaryCoefficient, curveParameterByRadius, bcCoeff, map_mul,
      map_sub, map_div₀, map_inv₀, Complex.normSq_conj]

theorem curve_analytic_coefficient_along_chart (P : Params3) (law : ArrivalLaw)
    {G : ℂ → ℂ} {t y : ℝ} (hG : AnalyticAt ℂ G t)
    (hρ : 0 < Complex.normSq (G t)) (hy : 0 < y) (hA : P.coeffA law y ≠ 0)
    (he : Complex.normSq (G t) = P.coeffC law y / P.coeffA law y)
    (hden : (P.c : ℂ) * ((y : ℂ)⁻¹ - 1) - (P.s2 : ℂ) * ((G t)⁻¹ - 1) ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H t ∧ H t = P.bcCoeff (G t) y ∧
      ∀ u : ℝ, H u = P.radialBoundaryCoefficient law (G u) := by
  let R := fun z => G z * starRingEnd ℂ (G (starRingEnd ℂ z))
  let Y := fun z => P.curveParameterByRadius law (R z)
  let H := fun z => P.bcCoeff (G z) (Y z)
  obtain ⟨hYa, hYt⟩ := P.curve_parameterAlongChart_analytic law hG hρ hy hA he
  change AnalyticAt ℂ Y (t : ℂ) at hYa
  change Y t = (y : ℂ) at hYt
  have hG0 : G t ≠ 0 := fun hg => by simpa [hg] using hρ
  have hY0 : Y t ≠ 0 := hYt ▸ ofReal_ne_zero.mpr hy.ne'
  have hG' := (hG.inv hG0).sub (analyticAt_const (v := (1 : ℂ)))
  have hY' := (hYa.inv hY0).sub (analyticAt_const (v := (1 : ℂ)))
  have hHa : AnalyticAt ℂ H (t : ℂ) := by
    unfold H bcCoeff
    exact ((analyticAt_const.mul hY').sub (analyticAt_const.mul hG')).div
      ((analyticAt_const.mul hY').sub (analyticAt_const.mul hG')) (by simpa only [hYt] using hden)
  refine ⟨H, hHa, by simp only [H, hYt], ?_⟩
  intro u
  have hRu : R u = (Complex.normSq (G u) : ℂ) := by
    simpa only [R, Complex.conj_ofReal] using Complex.mul_conj (G u)
  simp only [H, Y, hRu, radialBoundaryCoefficient]

open Lean Elab Command in
run_cmd do
  for n in [``radial_boundary_coefficient_at_parameter, ``radial_boundary_coefficient_conj,
      ``curve_analytic_coefficient_along_chart] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
