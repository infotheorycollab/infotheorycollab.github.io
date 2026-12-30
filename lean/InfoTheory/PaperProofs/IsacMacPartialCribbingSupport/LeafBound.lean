import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.WordBound
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LeafSupport
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SideEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {L : Type} {u : List Bool}
namespace Dialogue

open Decode Bridge
variable {M O : Type} [Fintype M] [Nonempty M] [Fintype O] {n : ℕ}
variable (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)
    (W : X × Y → Fin n → ProbDist O) (f : X → A) (g : Y → B) (m : X × Y → M)
    (Q : L → A × B → Fin n → ProbDist O) (d : A × B → (Fin n → O) → M)

theorem prod_mean (F : X × Y → ℝ) :
    ∑ v, (p.prod q).pmf v * F v = average p q (fun x y => F (x,y)) := by
  simp only [average,ProbDist.prod,Fintype.sum_prod_type,mul_sum,mul_assoc]

def bill (l : L) (x : X) (y : Y) :=
  ∑ i, price (W (x,y) i) (Q l (f x,g y) i)

def fine (x : X) (y : Y) :=
  Decode.penalty (piProdDist (W (x,y))) (d (f x,g y)) (m (x,y)) * log2 (Fintype.card M)

theorem leaf_bound (l : L)
    (hi : Function.Injective fun v => (Prod.map f g v,m v))
    (ha : ∀ x y, 0 < p.pmf x → 0 < q.pmf y → ∀ i, AbsCont (W (x,y) i) (Q l (f x,g y) i)) :
    hidden p f + hidden q g ≤
      average p q (bill W f g Q l) + 1 + average p q (fine W f g m d) := by
  have h := word_bound (p.prod q) W (Prod.map f g) m (Q l) d hi (by
    rintro ⟨x,y⟩ hx
    exact ha x y (pos_of_mul_pos_left hx (q.nonneg y)) (pos_of_mul_pos_right hx (p.nonneg x)))
  rw [← hidden_prod]
  rw [prod_mean,prod_mean] at h
  unfold fine bill
  simp only [average,mul_sum,sum_mul,mul_assoc] at h ⊢
  exact h

end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.prod_mean, ``Dialogue.bill, ``Dialogue.fine, ``Dialogue.leaf_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
