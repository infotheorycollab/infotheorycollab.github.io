import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LeafBound
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RecordLaw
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

theorem path_bound
    (hi : Function.Injective fun v => (Prod.map f g v,m v))
    (ha : ∀ x y, 0 < p.pmf x → 0 < q.pmf y → ∀ i,
      AbsCont (W (x,y) i) (Q (label c x y) (f x,g y) i)) :
    expect (fun a _ _ => hidden a f) c p q + expect (fun _ b _ => hidden b g) c p q ≤
      average p q (fun x y => bill W f g Q (label c x y) x y) + 1 +
        average p q (fine W f g m d) := by
  have h := expect_on c p q
    (fun l x y => ∀ i, AbsCont (W (x,y) i) (Q l (f x,g y) i))
    (F:=fun a b _ => hidden a f + hidden b g)
    (G:=fun a b l => average a b (bill W f g Q l) + 1 + average a b (fine W f g m d))
    ha (fun a b l hs => leaf_bound a b W f g m Q d l hi hs)
  rw [expect_add,expect_add,expect_add,expect_const,rectangle c p q (bill W f g Q),
    rectangle c p q (fun _ => fine W f g m d)] at h
  exact h
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.path_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
