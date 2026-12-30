import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryPoleFreeDomain
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveJordanDomain

/-! Pole-freeness and the full normalized boundary relation on the
actual bounded asymmetric Jordan domain. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ENNReal

/-- Pole exclusion, the removable point, and the normalized boundary
identity hold together on the actual ordered asymmetric Jordan domain. -/
theorem aloha_lemma2_asymmetric_pole_free {P : Params3} (hB1 : P.Branch1) (law : ArrivalLaw)
    (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      ∃ C : RadialContour,
        C.inner = ‖P.xPlusCurve law l‖ ∧ C.outer = (P.xPlusCurve law r).re ∧
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) ∧
        (∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
          arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0 →
          kernelR P law x y = 0 →
          (P.c : ℂ) * (x⁻¹ - 1) = (P.s3 : ℂ) * (y⁻¹ - 1) →
          x.im = 0 ∧ y.im = 0 ∧
            ¬ (‖y‖ < 1 ∧ x ∈ closure C.interiorSet ∧ 1 ≤ ‖x‖)) ∧
        (let H := stationaryBoundaryGlue P π (Params3.unitKernelSelectedRoot hB1 law)
         DifferentiableOn ℂ H C.interiorSet ∧ ContinuousOn H (closure C.interiorSet) ∧
         DifferentiableAt ℂ H 1 ∧ (∀ a ∈ Icc (-C.inner) C.outer, (H a).im = 0) ∧
         H 0 = 0 ∧ H 1 = ((π.toMeasure.real alohaQuadrant10 / (π (0, 0)).toReal : ℝ) : ℂ) ∧
         ∀ y ∈ Ioo l r, let x := P.xPlusCurve law y
           (P.bcCoeff x y * H x).im = (P.bcRhs x y).im) := by
  obtain ⟨l, r, hl, hlr, hr, hneg, C, hI, hO, _, he, hphi, _, _, _, _, hC, hB, hF⟩ :=
    Params3.lemma1_asymmetric_jordan_domain hB1 law
  refine ⟨l, r, hl, hlr, hr, C, hI, hO, hF, ?_, ?_⟩
  · intro x y hx hy hpgf hk hpole
    obtain ⟨hxR, hyR⟩ := P.lemma2_pole_coordinates_real hB1 law hx hy hpgf hk hpole
    refine ⟨hxR, hyR, ?_⟩
    rintro ⟨hyN, hxC, hxN⟩
    rw [hC] at hxC
    exact aloha_no_pole_on_radialClosed_exterior hB1 law C he hphi hxC hxN hy hyN hpgf hk
      (sub_eq_zero.mpr hpole)
  obtain ⟨hhol, hct, hAt1, hre, h0, h1⟩ :=
    aloha_stationary_pole_free_radial_domain hB1 law π A2 A3 hinv hA2 hA3 C he hphi
  refine ⟨hhol, hct, hAt1, hre, h0, h1, ?_⟩
  intro y hy
  have hzF : P.xPlusCurve law y ∈ frontier C.interiorSet := by
    rw [hF]
    exact Or.inl ⟨y, ⟨hy.1.le, hy.2.le⟩, rfl⟩
  have hzC : P.xPlusCurve law y ∈ C.closedSet := by
    rw [← hC]
    exact frontier_subset_closure hzF
  exact aloha_stationary_boundaryGlue_oblique_on_upper_arc hB1 law π A2 A3 hinv hA2 hA3
    (hl.trans hy.1) (hy.2.trans (hr.trans_le (Params3.yMax_le_one law))) (hneg y hy)
    ((mem_closedBall_zero_iff.mp (hB hzC)).trans_lt he)

open Lean Elab Command in
run_cmd do
  let n := ``aloha_lemma2_asymmetric_pole_free
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
