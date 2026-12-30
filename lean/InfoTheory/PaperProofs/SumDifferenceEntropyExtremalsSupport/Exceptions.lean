import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.PairLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

/-- At most ε times the cardinality many exceptional partners in every row. -/
def Rare (A : Finset G) (ε : ℝ) (bad : G × G → Prop) : Prop :=
  ∀ x ∈ A, ((A.filter fun y => bad (x,y)).card : ℝ) ≤ ε*A.card

theorem rare_count {A : Finset G} {ε : ℝ} {bad : G × G → Prop}
    (h : Rare A ε bad) :
    (((A ×ˢ A).filter bad).card : ℝ) ≤ ε*(A ×ˢ A).card := by
  have he : ((A ×ˢ A).filter bad).card =
      ∑ x ∈ A, (A.filter fun y => bad (x,y)).card := by
    have aux {β : Type} (S : Finset β) (p : β → Prop) :
        (S.filter p).card = ∑ x ∈ S, if p x then (1:ℕ) else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [aux,Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => (aux A (fun y => bad (x,y))).symm
  rw [he,Nat.cast_sum,Finset.card_product,Nat.cast_mul]
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

def ambiguous (A : Finset G) (s : Bool) (p : G × G) : Prop :=
  ∃ u ∈ A ×ˢ A, label s u = label s p ∧ u ≠ p ∧ (s = false ∨ u ≠ p.swap)

theorem rare_mono {A : Finset G} {ε : ℝ} {p r : G × G → Prop}
    (hp : Rare A ε p) (h : ∀ x, r x → p x) : Rare A ε r := by
  intro x hx
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card
    (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,h (x,y) (Finset.mem_filter.mp hy).2⟩))) (hp x hx)

open Lean in
run_cmd do
  for n in #[``Rare, ``rare_count, ``ambiguous, ``rare_mono] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
