import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Visit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FreshPair
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record
variable {M N : Type} [Fintype M] [Fintype N] {n : ℕ}

namespace Policy
variable {G H : Type} [Fintype G] [Fintype H]
variable (P : Policy (Record M A n) (Record N B n) X Y G H n)
  (p : ProbDist (Record M A n)) (q : ProbDist (Record N B n)) (l : List (G × H))
  (z : Fin n → Node (Record M A n) (Record N B n) X Y G H)
  (a : ProbDist A) (b : ProbDist B)

def causal := ∀ (i j : Fin n), i ≤ j → ∀ t,
  (∀ x v, P.f i t (put j x v) = P.f i t x) ∧ (∀ y v, P.k i t (put j y v) = P.k i t y)

variable (F : ProbDist X → ProbDist Y → X × Y → A → B → ℝ)

def observed (i : Fin n) (v : Node (Record M A n) (Record N B n) X Y G H)
    (x : Record M A n) (y : Record N B n) := F v.px v.py (v.f x,v.k y) (x.1 i) (y.1 i)

def forecastMean (s : ProbDist X) (t : ProbDist Y) :=
  average a b (fun u w => ∑ v, (s.prod t).pmf v * F s t v u w)

theorem causal_mean (hc : P.causal) (is : List (Fin n)) (hs : is.Pairwise (· < ·))
    (hp : ∀ j ∈ is, Fresh j p a) (hq : ∀ j ∈ is, Fresh j q b) :
    P.visits p q l z is (observed F) =
    P.visits p q l z is (fun _ v _ _ => forecastMean a b F v.px v.py) := by
  induction is generalizing p q l with
  | nil => simp [visits,average]
  | cons i is ih =>
    obtain ⟨hlt,ht⟩ := List.pairwise_cons.mp hs
    have hn : i ∉ is := fun h => lt_irrefl i (hlt i h)
    rw [visits_cons _ _ _ _ _ _ _ hn,visits_cons _ _ _ _ _ _ _ hn]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [observed,node,average_const]
      exact fresh_pair (hp i (by simp)) (hq i (by simp)) (P.f i l) (P.k i l) (hc i i le_rfl l).1
        (hc i i le_rfl l).2 (F (p.map (P.f i l)) (q.map (P.k i l)))
    · apply congrArg (fork p q (P.leftTag l i) (P.rightTag l i))
      funext u v
      refine ih _ _ _ ht ?_ ?_
      · intro j hj
        exact fresh_posterior j (hp j (List.mem_cons_of_mem _ hj)) (P.leftTag l i) (fun x t => by
          simp only [leftTag,Function.comp_apply,(hc i j (hlt j hj).le l).1]) _
      · intro j hj
        exact fresh_posterior j (hq j (List.mem_cons_of_mem _ hj)) (P.rightTag l i) (fun y t => by
          simp only [rightTag,Function.comp_apply,(hc i j (hlt j hj).le l).2]) _
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.causal, ``Policy.observed, ``Policy.forecastMean, ``Policy.causal_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
