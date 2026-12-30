import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.JoinCosts
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.StrategyLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor
open Thinning
namespace Strategy

theorem reset_concat {E : ℕ → Experiment} {B : ℝ}
    (hl : ∀ n, 0 < n → limited (E n) B)
    (hr : ∀ m n, 0 < m → 0 < n → Nonempty (Reset (E m) (E n) (E (m+n)) m n)) :
    concatenates E B := by
  intro m n hm hn r s d e p u v g h q hx hy
  obtain ⟨Z⟩ := hr m n hm hn
  obtain ⟨P,hp,h₁,h₂⟩ := MatrixCode.unpack hx
  obtain ⟨Q,hq,h₃,h₄⟩ := MatrixCode.unpack hy
  let i : Fin (count r m * count u n) ≃ Mail r m × Mail u n := finProdFinEquiv.symm
  let j : Fin (count s m * count v n) ≃ Mail s m × Mail v n := finProdFinEquiv.symm
  let C := Z.join P Q i j
  refine ⟨C,C.bounded (hl _ (by omega)),?_,?_,?_⟩
  · rw [← hp,← hq]
    exact Z.joint_error P Q i j
  · rw [show C = Z.join P Q i j from rfl,Z.joint_left]
    gcongr
  · rw [show C = Z.join P Q i j from rfl,Z.joint_right]
    gcongr

theorem reset_limit (E : ℕ → Experiment) (T : ℕ → Set Tests) (B : ℝ)
    (hne : ∀ n, 0 < n → Nonempty (E n).K ∧ Nonempty (E n).L)
    (hl : ∀ n, 0 < n → limited (E n) B)
    (hr : ∀ m n, 0 < m → 0 < n → Nonempty (Reset (E m) (E n) (E (m+n)) m n))
    (plain : ∀ k : ℕ, 0 < k → ∀ p q a b, (E k).plain p q a b ∈ T k)
    (coding : ∀ k : ℕ, 0 < k → ∀ x ∈ regionFrom T k,
      0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ blocks E x k B) :
    closure (⋃ i : ℕ, level (regionFrom T) (i+1)) = operational E :=
  strategy_limit E T B hne (reset_concat hl hr) plain coding
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.reset_concat, ``Strategy.reset_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
