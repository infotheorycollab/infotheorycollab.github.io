import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapSlice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Shearer
open scoped Classical
abbrev Space (p : Aux X) := p.Q × p.U × p.A × p.B × X
def aa (p : Aux X) (i : Space p) := i.2.2.1
def bb (p : Aux X) (i : Space p) := i.2.2.2.1
def inp (p : Aux X) (i : Space p) := i.2.2.2.2
def base (p : Aux X) (i : Space p) := i.1
def common (p : Aux X) (i : Space p) := i.2.1
def side (p : Aux X) := pair (base p) (common p)

lemma mass_inp (p : Aux X) (c : p.Q × p.U) (x : X) :
    (p.law.map (pair (inp p) (side p))).pmf (x,c) =
    ∑ a, ∑ b, cloud p c.1 c.2 x a b := by
  rcases c with ⟨q,u⟩
  simp [ProbDist.map,Fintype.sum_prod_type,pair,inp,side,base,common,cloud,ite_and]

lemma mass_a (p : Aux X) (c : p.Q × p.U) (a : p.A) (x : X) :
    (p.law.map (pair (pair (aa p) (inp p)) (side p))).pmf ((a,x),c) =
    ∑ b, cloud p c.1 c.2 x a b := by
  rcases c with ⟨q,u⟩
  simp [ProbDist.map,Fintype.sum_prod_type,pair,inp,side,base,common,aa,cloud,ite_and]

lemma mass_b (p : Aux X) (c : p.Q × p.U) (b : p.B) (x : X) :
    (p.law.map (pair (pair (bb p) (inp p)) (side p))).pmf ((b,x),c) =
    ∑ a, cloud p c.1 c.2 x a b := by
  rcases c with ⟨q,u⟩
  simp [ProbDist.map,Fintype.sum_prod_type,pair,inp,side,base,common,bb,cloud,ite_and]

open Lean in
run_cmd do
  for n in #[``mass_inp, ``mass_a, ``mass_b] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
