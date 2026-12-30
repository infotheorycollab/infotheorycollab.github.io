import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ResetLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor
namespace Strategy

/-- A boundary test point need only be approximable by rates with
padded physical codes. Each approximant has its own rates
and distortions, so zero rates at the limit require no extra hypothesis. -/
theorem interior_limit (E : ℕ → Experiment) (T : ℕ → Set Tests) (B : ℝ)
    (hne : ∀ n, 0 < n → Nonempty (E n).K ∧ Nonempty (E n).L)
    (hl : ∀ n, 0 < n → limited (E n) B)
    (hr : ∀ m n, 0 < m → 0 < n → Nonempty (Reset (E m) (E n) (E (m+n)) m n))
    (plain : ∀ k : ℕ, 0 < k → ∀ p q a b, (E k).plain p q a b ∈ T k)
    (coding : ∀ k : ℕ, 0 < k → regionFrom T k ⊆ closure
      {x : Point | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ blocks E x k B}) :
    closure (⋃ i : ℕ, level (regionFrom T) (i+1)) = operational E := by
  refine test_exhaustion E T plain ?_ (sharing (reset_concat hl hr) hne)
  intro k hk
  refine (coding k hk).trans (closure_minimal ?_ isClosed_closure)
  rintro x ⟨hx,hy,hd,he,hb⟩
  exact padded_operational hne hk hx hy hd he hb
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.interior_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
