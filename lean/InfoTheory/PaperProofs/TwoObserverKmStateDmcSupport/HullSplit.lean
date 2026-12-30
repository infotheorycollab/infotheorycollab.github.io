import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Hull
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.CouplingSplit

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Frontier
variable {G Ω A B C : Type} [Fintype G] [AddCommGroup G] [Fintype Ω]
  [Fintype A] [Fintype B] [Fintype C] {n : ℕ}

lemma given_map (P : ProbDist Ω) (f : Ω → A) (x : A → C) (y : A → B) :
    given (P.map f) x y = given P (x ∘ f) (y ∘ f) := by
  simp only [given,H,map_comp_eq]
  rfl

lemma given_drop (N : ProbDist A) (P : ProbDist Ω) (x : Ω → C) (y : Ω → B) :
    given (N.prod P) (x ∘ Prod.snd) (y ∘ Prod.snd) = given P x y := by
  change shannonEntropy ((N.prod P).map (pair x y ∘ Prod.snd)) - _ = _
  unfold H given
  rw [map_second,map_second];rfl

lemma given_independent (N : ProbDist A) (P : ProbDist Ω) (x : Ω → C) (y : Ω → B) :
    given (N.prod P) (x ∘ Prod.snd) (pair Prod.fst (y ∘ Prod.snd)) =
      given P x y := by
  have h : H (N.prod P) (pair (x ∘ Prod.snd) (pair Prod.fst (y ∘ Prod.snd))) =
      H (N.prod P) (fun z => (z.1, pair x y z.2)) := by
    apply H_eq
    simp [pair,and_left_comm]
  unfold given
  rw [h]
  change shannonEntropy ((N.prod P).map (fun z => (z.1,pair x y z.2))) -
      shannonEntropy ((N.prod P).map (fun z => (z.1,y z.2))) = _
  rw [map_right,map_right,shannonEntropy_prod,shannonEntropy_prod]
  unfold H
  ring

def swap (G A Ω : Type) : G × A × Ω ≃ A × G × Ω where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma head_drop (N : ProbDist G) (R : ProbDist A) (P : ProbDist Ω)
    (x : G × Ω → C) (y : Ω → B) :
    given (N.prod (R.prod P)) (fun z => x (z.1,z.2.2))
      (fun z => (z.2.1,y z.2.2)) = given (N.prod P) x (y ∘ Prod.snd) := by
  have h : (N.prod (R.prod P)).map (swap G A Ω) = R.prod (N.prod P) := by
    refine probDist_eq_of_pmf fun z => ?_
    rw [ShearerGibbsStability.map_equiv_pmf]
    exact mul_left_comm _ _ _
  have e := given_independent R (N.prod P) x (y ∘ Prod.snd)
  rw [← h,given_map] at e
  exact e

def tail (t : Ω → Fin (n+1) → G) (w : Ω) (i : Fin n) := t w i.succ
def head (t : Ω → Fin (n+1) → G) (w : Ω) := t w 0

lemma split_given (P : ProbDist Ω) (t : Ω → Fin (n+1) → G) (b : Ω → B) :
    given P t b = given P (head t) (pair (tail t) b) + given P (tail t) b := by
  rw [← given_chain]
  apply given_factors
  intro i j _
  exact (Coupling.first.injective.eq_iff (a:=t i) (b:=t j)).symm

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.head_drop, ``Frontier.split_given] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
