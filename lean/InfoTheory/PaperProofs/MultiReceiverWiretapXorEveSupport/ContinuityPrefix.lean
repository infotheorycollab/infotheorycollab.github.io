import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityJoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


structure Prefix (X : Type) [Fintype X] where
  n : ℕ
  hn : 0 < n
  U : Type
  [fu : Fintype U]
  law : ProbDist (U × (Fin n → X))

attribute [instance] Prefix.fu

def transmitted (W : DMC X Y) (P : ProbDist (A × X)) : ProbDist (A × Y) :=
  ((lift W Prod.snd).joint P).map fun t => (t.1.1,t.2)

def blockInfo (W : DMC X Y) (p : Prefix X) := mutualInfo (transmitted (W.power p.n) p.law)

variable {K : ℕ} [NeZero K] {D : Fin K → Type} [∀ j, Fintype (D j)]

def blockScore (W : ∀ j, DMC X (D j)) (E : DMC X Z) (p : Prefix X) :=
  ((Finset.univ.inf' Finset.univ_nonempty (fun j => blockInfo (W j) p)) - blockInfo E p) / p.n

/-- The regularized expression in the cited compound wiretap coding theorem. -/
def capacity (W : ∀ j, DMC X (D j)) (E : DMC X Z) :=
  sSup (Set.range (blockScore W E))

lemma block_nonneg (W : DMC X Y) (p : Prefix X) : 0 ≤ blockInfo W p :=
  mutualInfo_nonneg _

open Lean in
run_cmd do
  for n in #[``block_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
