import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveGeom
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Lean.Util.CollectAxioms

/-! Recover the real kernel parameter from the squared boundary radius.
In a local holomorphic boundary chart that radius can itself be
complexified by multiplying the chart by its conjugate reflection. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter
open scoped Topology

def curveParameterByRadius (P : Params3) (law : ArrivalLaw) (ρ : ℂ) : ℂ :=
  match law with
  | .bernoulli =>
    (P.s3 : ℂ) / ((P.coeffC .bernoulli 0 : ℂ) / ((P.lam2 : ℂ) * ρ) -
      (1 - (P.s2 : ℂ) - (P.s3 : ℂ)))
  | .geometric =>
    (1 + (P.lam3 : ℂ) - (P.coeffC .geometric 0 : ℂ) / ((P.lam2 : ℂ) * ρ)) / (P.lam3 : ℂ)

private theorem curve_radial_ratio (P : Params3) (law : ArrivalLaw) {ρ y : ℝ}
    (hρ : 0 < ρ) (hA : P.coeffA law y ≠ 0) (he : ρ = P.coeffC law y / P.coeffA law y) :
    P.coeffC law 0 / (P.lam2 * ρ) = P.coeffA law y / P.lam2 := by
  have hc : P.coeffC law 0 = P.coeffC law y := by cases law <;> rfl
  have hm := (eq_div_iff hA).mp he
  rw [hc, ← hm]
  field_simp [P.hlam2_pos.ne', hρ.ne']

set_option maxHeartbeats 450000 in
/-- The radius formula is an inverse for both arrival laws, and its
complexification is analytic at every admissible radius. -/
theorem curve_parameterByRadius_at_boundary (P : Params3) (law : ArrivalLaw)
    {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 < y) (hA : P.coeffA law y ≠ 0)
    (he : ρ = P.coeffC law y / P.coeffA law y) :
    P.curveParameterByRadius law ρ = (y : ℂ) ∧ AnalyticAt ℂ (P.curveParameterByRadius law) ρ := by
  have hratio := curve_radial_ratio P law hρ hA he
  have hρ0 : ((P.lam2 : ℂ) * (ρ : ℂ)) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr P.hlam2_pos.ne') (ofReal_ne_zero.mpr hρ.ne')
  have hRat : AnalyticAt ℂ (fun z => (P.coeffC law 0 : ℂ) / ((P.lam2 : ℂ) * z)) (ρ : ℂ) :=
    analyticAt_const.div (analyticAt_const.mul analyticAt_id) hρ0
  cases law with
  | bernoulli =>
    have hb : P.coeffC .bernoulli 0 / (P.lam2 * ρ) - (1 - P.s2 - P.s3) = P.s3 / y := by
      rw [hratio]
      unfold coeffA
      field_simp [P.hlam2_pos.ne', hy.ne']
      ring
    have hbC : (P.coeffC .bernoulli 0 : ℂ) / ((P.lam2 : ℂ) * (ρ : ℂ)) -
        (1 - (P.s2 : ℂ) - (P.s3 : ℂ)) = (P.s3 : ℂ) / (y : ℂ) := by exact_mod_cast hb
    have hB0 : (P.s3 : ℂ) / (y : ℂ) ≠ 0 :=
      div_ne_zero (ofReal_ne_zero.mpr P.s3_pos.ne') (ofReal_ne_zero.mpr hy.ne')
    have hden : (P.coeffC .bernoulli 0 : ℂ) / ((P.lam2 : ℂ) * (ρ : ℂ)) -
        (1 - (P.s2 : ℂ) - (P.s3 : ℂ)) ≠ 0 := by rw [hbC]; exact hB0
    constructor
    · unfold curveParameterByRadius
      rw [hbC]
      field_simp [ofReal_ne_zero.mpr P.s3_pos.ne', ofReal_ne_zero.mpr hy.ne']
    · unfold curveParameterByRadius
      have hAden := hRat.sub
        (analyticAt_const (v := (1 : ℂ) - (P.s2 : ℂ) - (P.s3 : ℂ)))
      exact (analyticAt_const (v := (P.s3 : ℂ))).div hAden hden
  | geometric =>
    have hg : (1 + P.lam3 - P.coeffC .geometric 0 / (P.lam2 * ρ)) / P.lam3 = y := by
      rw [hratio]
      unfold coeffA
      field_simp [P.hlam2_pos.ne', P.hlam3_pos.ne']
      ring
    constructor
    · change (1 + (P.lam3 : ℂ) - (P.coeffC .geometric 0 : ℂ) / ((P.lam2 : ℂ) * (ρ : ℂ))) /
        (P.lam3 : ℂ) = (y : ℂ)
      exact_mod_cast hg
    · unfold curveParameterByRadius
      exact ((analyticAt_const (v := (1 : ℂ) + (P.lam3 : ℂ))).sub hRat).div_const
        (c := (P.lam3 : ℂ))

/-- The analytic radius recovery applies to any regular local contour
chart at a real chart parameter, including the reflected endpoints. -/
theorem curve_parameterAlongChart_analytic (P : Params3) (law : ArrivalLaw)
    {G : ℂ → ℂ} {t y : ℝ} (hG : AnalyticAt ℂ G t)
    (hρ : 0 < Complex.normSq (G t)) (hy : 0 < y) (hA : P.coeffA law y ≠ 0)
    (he : Complex.normSq (G t) = P.coeffC law y / P.coeffA law y) :
    let R := fun z => G z * starRingEnd ℂ (G (starRingEnd ℂ z))
    AnalyticAt ℂ (fun z => P.curveParameterByRadius law (R z)) t ∧
      P.curveParameterByRadius law (R t) = (y : ℂ) := by
  let Gc := fun z => starRingEnd ℂ (G (starRingEnd ℂ z))
  let R := fun z => G z * Gc z
  have hGc : AnalyticAt ℂ Gc (t : ℂ) := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have ht : Tendsto (starRingEnd ℂ) (𝓝 (t : ℂ)) (𝓝 (t : ℂ)) := by
      simpa using (continuous_conj.continuousAt (x := (t : ℂ))).tendsto
    filter_upwards [ht.eventually hG.eventually_analyticAt] with z hz
    exact differentiableAt_conj_conj_iff.mpr hz.differentiableAt
  have hR : AnalyticAt ℂ R (t : ℂ) := hG.mul hGc
  have hRt : R t = (Complex.normSq (G t) : ℂ) := by
    simp only [R, Gc, conj_ofReal]
    exact Complex.mul_conj _
  obtain ⟨hval, hanalytic⟩ := curve_parameterByRadius_at_boundary P law hρ hy hA he
  change AnalyticAt ℂ (fun z => P.curveParameterByRadius law (R z)) (t : ℂ) ∧
    P.curveParameterByRadius law (R t) = (y : ℂ)
  rw [← hRt] at hval hanalytic
  exact ⟨hanalytic.comp hR, hval⟩

open Lean Elab Command in
run_cmd do
  for n in [``curve_parameterByRadius_at_boundary, ``curve_parameterAlongChart_analytic] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
