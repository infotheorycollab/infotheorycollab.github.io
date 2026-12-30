import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveAnalyticCoefficient
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveCoefficientPhase

/-! The data for the analytic coefficient at every point of the
actual asymmetric contour, including the two real endpoints. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Set

theorem asymmetric_radial_coefficient_data {P : Params3} (hB1 : P.Branch1) (law : ArrivalLaw)
    (C : RadialContour) {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < P.yMax law)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0)
    (hD : ∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r)
    (hL : P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ))
    (hR : P.xPlusCurve law r = (C.outer : ℂ)) (hR1 : 1 < C.outer)
    (hF : frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
      (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r)) :
    ∀ x ∈ frontier C.interiorSet, ∃ y ∈ Icc l r,
      0 < Complex.normSq x ∧ 0 < y ∧ P.coeffA law y ≠ 0 ∧
      Complex.normSq x = P.coeffC law y / P.coeffA law y ∧
      P.radialBoundaryCoefficient law x = P.bcCoeff x (y : ℂ) ∧
      0 < (P.radialBoundaryCoefficient law x).re ∧
      (P.c : ℂ) * ((y : ℂ)⁻¹ - 1) - (P.s2 : ℂ) * (x⁻¹ - 1) ≠ 0 := by
  have hNeg (y : ℝ) (hy : y ∈ Ioo l r) : P.discX law y < 0 :=
    (hD y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy
  have hPhase := (aloha_asymmetric_coefficient_phase hB1 law hl hlr hr hNeg
    ⟨-C.inner, neg_neg_of_pos C.inner_pos, hL⟩ ⟨C.outer, hR1, hR⟩).1
  have hy0 (y : ℝ) (hy : y ∈ Icc l r) : 0 < y := hl.trans_le hy.1
  have hy1 (y : ℝ) (hy : y ∈ Icc l r) : y ≤ 1 :=
    hy.2.trans (hr.le.trans (yMax_le_one law))
  have hA (y : ℝ) (hy : y ∈ Icc l r) : 0 < P.coeffA law y :=
    P.coeffA_pos_of_mem_Ioc law (hy0 y hy) (hy1 y hy)
  have hDisc (y : ℝ) (hy : y ∈ Icc l r) : P.discX law y ≤ 0 := by
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h, hDl]
    rcases eq_or_lt_of_le hy.2 with h' | h'
    · rw [h', hDr]
    exact (hNeg y ⟨h, h'⟩).le
  have hsq (y : ℝ) (hy : y ∈ Icc l r) :
      Complex.normSq (P.xPlusCurve law y) = P.coeffC law y / P.coeffA law y :=
    P.xPlusCurve_normSq law (hA y hy) (hDisc y hy)
  have build (x : ℂ) (hx : x ∈ frontier C.interiorSet) (y : ℝ) (hy : y ∈ Icc l r)
      (hradius : Complex.normSq x = P.coeffC law y / P.coeffA law y)
      (hp : 0 < (P.bcCoeff x (y : ℂ)).re) :
      0 < Complex.normSq x ∧ 0 < y ∧ P.coeffA law y ≠ 0 ∧
      Complex.normSq x = P.coeffC law y / P.coeffA law y ∧
      P.radialBoundaryCoefficient law x = P.bcCoeff x (y : ℂ) ∧
      0 < (P.radialBoundaryCoefficient law x).re ∧
      (P.c : ℂ) * ((y : ℂ)⁻¹ - 1) - (P.s2 : ℂ) * (x⁻¹ - 1) ≠ 0 := by
    have hxb : x ∈ C.boundarySet := C.frontier_interiorSet_eq ▸ hx
    have hnorm : 0 < ‖x‖ := C.inner_pos.trans_le hxb.1.1
    have hr0 : 0 < Complex.normSq x := by rw [Complex.normSq_eq_norm_sq]; positivity
    have he := radial_boundary_coefficient_at_parameter P law hr0 (hy0 y hy)
      (hA y hy).ne' hradius
    refine ⟨hr0, hy0 y hy, (hA y hy).ne', hradius, he, he.symm ▸ hp, ?_⟩
    intro hzero
    exact hp.ne' (by simpa [bcCoeff, hzero])
  intro x hx
  have hx' := hx
  rw [hF] at hx'
  rcases hx' with ⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · exact ⟨y, hy, build _ hx y hy (hsq y hy) (hPhase y hy).1⟩
  · exact ⟨y, hy, build _ hx y hy (by simpa only [Complex.normSq_conj] using hsq y hy)
      (hPhase y hy).2.1⟩

open Lean Elab Command in
run_cmd do
  let n := ``asymmetric_radial_coefficient_data
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
