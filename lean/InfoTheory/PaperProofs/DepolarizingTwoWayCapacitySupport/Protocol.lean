import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Convergence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

theorem exponent_formula :
    α = 2 * (log (4 / (1+√2-√(2*√2-1))) / log 2) := by
  unfold α Pstar
  rw [div_div_eq_mul_div]
  norm_num

/-- Any rate function dominating each finite-round DEJMPS and hashing
protocol inherits the same lower power law. For the channel capacity
the input is the cited operational achievability of these protocols. -/
theorem channel_lower (h : FiniteData) (Q : ℝ → ℝ)
    (hc : ∀ ε, 0 < ε → ε ≤ εmax → ∀ n, (werner ε).payoff n ≤ Q (1/2-ε)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εmax → c * ε ^ α ≤ Q (1/2-ε) := by
  obtain ⟨c,C,hp,_,he⟩ := yield_law h
  exact ⟨c,hp,fun ε hu ht => (he ε hu ht).1.trans (ciSup_le (hc ε hu ht))⟩

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.exponent_formula, ``Bell.channel_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
