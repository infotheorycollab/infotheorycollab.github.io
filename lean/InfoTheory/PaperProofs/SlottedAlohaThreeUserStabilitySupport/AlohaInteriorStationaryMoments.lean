import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInteriorSlotMoments
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaSlotExchange
import Lean.Util.CollectAxioms

/-! Square moments on either strict two-queue stability branch. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- For independent arrivals of finite third moment, the stationary queue
lengths of the actual slot model have finite second moments everywhere
in the union of the two strict stability branches. -/
theorem aloha_interior_stationary_square_moments (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) (hbranch : P.Branch1 ∨ P.Branch2) :
    Integrable (fun q : ℕ × ℕ => (q.1 : ℝ)^2) π.toMeasure ∧
    Integrable (fun q : ℕ × ℕ => (q.2 : ℝ)^2) π.toMeasure := by
  rcases hbranch with h1 | h2
  · exact aloha_branch_one_stationary_squares P π A2 A3 hinv hA2 hA3 hmean2 hmean3 h1
  · have hinv' := aloha_invariant_exchange P π A2 A3 hinv
    have hbranch' := (P.branch1_swap23).2 h2
    obtain ⟨h3, h2⟩ := aloha_branch_one_stationary_squares P.swap23 (π.map Prod.swap) A3 A2 hinv'
      hA3 hA2 hmean3 hmean2 hbranch'
    have hp : MeasurePreserving Prod.swap π.toMeasure (π.map Prod.swap).toMeasure :=
      ⟨Measurable.of_discrete, PMF.toMeasure_map Prod.swap π Measurable.of_discrete⟩
    have h2' := hp.integrable_comp_of_integrable h2
    have h3' := hp.integrable_comp_of_integrable h3
    exact ⟨h2', h3'⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_interior_stationary_square_moments
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
