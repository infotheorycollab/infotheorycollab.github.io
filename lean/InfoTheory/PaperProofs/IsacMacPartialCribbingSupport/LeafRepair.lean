import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LeafLaw
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Silent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Protocol
variable {d : A → B → D → ℝ} {e : B → A → E → ℝ}
    {a : ProbDist A} {b : ProbDist B} {z : Point} {t : ℕ}

theorem leaf_values (h : Turns d e [] a b z) :
    z.1 = shannonEntropy a ∧ z.2.1 = shannonEntropy b := by
  cases h
  exact ⟨rfl,rfl⟩

theorem repair [Nonempty D] [Nonempty E] {n : ℕ} (w : ProbDist (Fin n))
    (p : Fin n → ProbDist A) (q : Fin n → ProbDist B) (y : Fin n → Point)
    (h : ∀ i, 0 < w.pmf i → Turns d e [] (p i) (q i) (y i)) :
    ∃ y', (∀ i, Turns d e [] (p i) (q i) (y' i)) ∧ mix w y' = mix w y := by
  let g := fun _ : A => Classical.arbitrary D
  let k := fun _ : B => Classical.arbitrary E
  let y' := fun i => if 0 < w.pmf i then y i else
    (shannonEntropy (p i),shannonEntropy (q i),risk (p i) (q i) d g,risk (q i) (p i) e k)
  refine ⟨y',?_,?_⟩
  · intro i
    unfold y'
    split
    · exact h i (by assumption)
    exact Turns.leaf _ _ _ _
  · refine sum_congr rfl fun i _ => ?_
    rcases (w.nonneg i).eq_or_lt with he|he
    · rw [← he,zero_smul,zero_smul]
    · simp [y',he]
end Protocol
open Lean in
run_cmd do
  for n in #[``Protocol.leaf_values, ``Protocol.repair] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
