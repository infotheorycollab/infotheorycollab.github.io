import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MonomialBarrier
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MonomialBarrierArc
import Lean.Util.CollectAxioms

/-! The monomial identity on the actual upper quadratic arc, with only
the normalized stationary boundary equation supplied as input. -/

open Complex

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
namespace Params3

noncomputable section

variable {P : Params3}

/-- On the open upper arc, the continued normalized boundary equation
implies the printed exact positive monomial for either arrival law. -/
theorem thm2_upper_arc_monomial (hB1 : P.Branch1) (S : StationaryQuadrants P)
    (law : ArrivalLaw) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hD : P.discX law y < 0)
    (H2hat : ℂ) (H3hat : ℝ)
    (hfeq : let u := (P.xPlusCurve law y)⁻¹ - 1
            let v := ((y⁻¹ - 1 : ℝ) : ℂ)
            ((P.c : ℂ) * u - (P.s3 : ℂ) * v) * H2hat +
            ((P.c : ℂ) * v - (P.s2 : ℂ) * u) * (H3hat : ℂ) -
            ((P.s2 : ℂ) * u + (P.s3 : ℂ) * v) = 0) :
    let x := P.xPlusCurve law y
    let u := x⁻¹ - 1
    let v := y⁻¹ - 1
    let DenB := ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) *
      (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * u)
    let DenG := ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) *
      (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * u)
    let common := P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind)
    (P.bcCoeff x (y : ℂ) * (P.H2Ind law x - H2hat)).im =
      (match law with
      | .bernoulli =>
        common * (2 - P.q1 * (1 - P.q2Ind * P.q3Ind)) /
          (Complex.normSq x * (1 + (1 - P.lam3) * v) * Complex.normSq DenB) * v ^ 2 * x.im
      | .geometric =>
        common * (2 - P.q1 * (1 - P.q2Ind) * (1 - P.q3Ind)) /
          (Complex.normSq x * (1 + v) * Complex.normSq DenG) * v ^ 2 * x.im) ∧
    0 < (P.bcCoeff x (y : ℂ) * (P.H2Ind law x - H2hat)).im := by
  obtain ⟨hxim, hR, _⟩ := thm2_kernel_upper_arc hB1 law hy0 hy1 hD
  have hbc := P.lemma2_part3_oblique_bc (P.xPlusCurve law y) hxim H2hat H3hat hfeq
  obtain ⟨hDenB, hDenG⟩ := thm2_part2_denominators_ne hB1 (y := y) hxim
  cases law with
  | bernoulli => exact thm2_part2_bernoulli hB1 S hxim hy0 hy1 hR H2hat hbc hDenB
  | geometric => exact thm2_part2_geometric hB1 S hxim hy0 hy1 hR H2hat hbc hDenG

open Lean Elab Command in
run_cmd do
  let n := ``thm2_upper_arc_monomial
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end Params3
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
