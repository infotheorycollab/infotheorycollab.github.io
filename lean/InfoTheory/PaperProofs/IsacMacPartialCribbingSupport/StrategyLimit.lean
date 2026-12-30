import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ShareClosed
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ConstantTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor
namespace Strategy

/-- Exhaustion for finite experiments with reset and concatenation.
The coding input is the finite-length conclusion of the superchannel
inner bound after running the trees and appending dummy letters. -/
theorem strategy_limit (E : ℕ → Experiment) (T : ℕ → Set Tests) (B : ℝ)
    (hne : ∀ n, 0 < n → Nonempty (E n).K ∧ Nonempty (E n).L)
    (hc : concatenates E B)
    (plain : ∀ k : ℕ, 0 < k → ∀ p q a b, (E k).plain p q a b ∈ T k)
    (coding : ∀ k : ℕ, 0 < k → ∀ x ∈ regionFrom T k,
      0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ blocks E x k B) :
    closure (⋃ i : ℕ, level (regionFrom T) (i+1)) = operational E := by
  refine test_exhaustion E T plain ?_ (sharing hc hne)
  intro k hk x hx
  obtain ⟨hd,he,hb⟩ := coding k hk x hx
  exact padded_operational hne hk hx.1 hx.2.1 hd he hb
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.strategy_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
