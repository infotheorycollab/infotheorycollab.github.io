import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBoundaryStraightening

/-! A common geometry witness for the asymmetric contour and all its
holomorphic straightening charts. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Set

/-- The actual asymmetric contour admits oriented straightening charts
on the same domain as the ordered roots and real endpoint data. -/
theorem lemma1_asymmetric_boundary_straightening_with_geometry {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      P.discX law l = 0 ∧ P.discX law r = 0 ∧
      (∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) ∧
      ∃ C : RadialContour,
        P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ) ∧
        P.xPlusCurve law r = (C.outer : ℂ) ∧
        1 < C.outer ∧ C.outer < P.xEq law ∧
        (law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner)) ∧
        IsSimplyConnected C.interiorSet ∧
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) ∧
        ∀ z ∈ frontier C.interiorSet,
          Nonempty (HolomorphicBoundaryStraightening C.interiorSet z) := by
  obtain ⟨l, r, hl, hlr, hr, hDl, hDr, hneg, C, hLeft, hRight, hOuterOne,
    hOuterEq, hPhi, hSimply, hF, hParam⟩ :=
    lemma1_asymmetric_holomorphic_boundary_parameters_with_geometry hB1 law
  refine ⟨l, r, hl, hlr, hr, hDl, hDr, hneg, C, hLeft, hRight, hOuterOne,
    hOuterEq, hPhi, hSimply, hF, fun z hz => ?_⟩
  obtain ⟨p⟩ := hParam z hz
  apply p.straighten C.interiorSet_open hz
  rw [C.closure_interiorSet_eq]
  rw [C.frontier_interiorSet_eq] at hz
  exact C.boundarySet_subset_exterior_closure hz

open Lean Elab Command in
run_cmd do
  let n := ``lemma1_asymmetric_boundary_straightening_with_geometry
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
