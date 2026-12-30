import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaActualSwap
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveCanonicalComparison

/-! Strict covariance and service comparison on both stability branches
for the actual algebraic arrival laws. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open MeasureTheory

theorem aloha_actual_interior_covariance {P : Params3} (hB : P.Branch1 ∨ P.Branch2)
    (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) :
    let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 hB
    0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  rcases hB with hB1 | hB2
  · exact aloha_asymmetric_covariance_exact hB1 law π A2 A3 hinv hA2 hA3 h2 h3 hm2 hm3
  · let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 (Or.inr hB2)
    have hB1' := P.branch1_swap23.mpr hB2
    have hinv' := aloha_actual_invariant_exchange P A2 A3 π hinv
    have h := aloha_asymmetric_covariance_exact hB1' law (π.map Prod.swap) A3 A2
      hinv' hA3 hA2 h3 h2 hm3 hm2
    dsimp only at h
    rw [aloha_actual_quadrants_exchange P A2 A3 π hinv h2 h3 hm2 hm3 hB2] at h
    have hcov : S.swap23.covI2I3 = S.covI2I3 := by
      unfold StationaryQuadrants.covI2I3 StationaryQuadrants.rho2 StationaryQuadrants.rho3 StationaryQuadrants.swap23
      ring
    have hμ : S.swap23.mu1 = S.mu1 := by
      unfold StationaryQuadrants.mu1 StationaryQuadrants.swap23 Params3.swap23
      ring
    change 0 < S.swap23.covI2I3 ∧ (0 < P.p1 → S.swap23.mu1 < P.swap23.mu1Ind) at h
    rw [hcov, hμ, swap23_mu1Ind] at h
    exact h

open Lean Elab Command in
run_cmd do
  let n := ``aloha_actual_interior_covariance
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
