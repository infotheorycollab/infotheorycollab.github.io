import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PrefixEntropy
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ProjectedLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Dialogue
variable {X Y K L : Type} [Fintype X] [Fintype Y] [Fintype K] {u : List Bool}
  (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y) (g : X → K)

/-- The last outgoing symbol is the common description. -/
def physical (x : X) (y : Y) := (c.sent x y).dropLast

def causalPrefix := ∀ x z y, g x = g z → c.physical x y = c.physical z y

def commonCharge := uncertainty p q c.physical g - uncertainty p q c.sent g

theorem combine_charge (h : c.causalPrefix g) :
    prefixEntropy p q c.physical + c.commonCharge p q g = c.disclosure p q g := by
  rw [commonCharge,disclosure,← add_sub_assoc,prefix_chain p q _ g h]
end Dialogue

namespace Xor.Projection
open Dialogue
variable {n : ℕ} {F : Frame n} (T : Projection F)

def causal := F.c.causalPrefix (Prod.map id T.f) ∧ F.c.mirror.causalPrefix (Prod.map id T.g)

def fine₁ := prefixEntropy F.left F.right F.c.physical
def fine₂ := prefixEntropy F.right F.left F.c.mirror.physical
def common₁ := F.c.commonCharge F.left F.right (Prod.map id T.f)
def common₂ := F.c.mirror.commonCharge F.right F.left (Prod.map id T.g)

theorem price₁ (h : T.causal) :
    mutualInfo (F.law₁ T.f T.v) - (fine₁ (F:=F) + T.common₁) = T.net₁ := by
  rw [net₁,fine₁,common₁,combine_charge _ _ _ _ h.1]

theorem price₂ (h : T.causal) :
    mutualInfo (F.law₂ T.g T.w) - (fine₂ (F:=F) + T.common₂) = T.net₂ := by
  rw [net₂,fine₂,common₂,combine_charge _ _ _ _ h.2]
end Xor.Projection
open Lean in
run_cmd do
  for n in #[``Dialogue.physical, ``Dialogue.causalPrefix, ``Dialogue.commonCharge, ``Dialogue.combine_charge, ``Xor.Projection.causal, ``Xor.Projection.fine₁, ``Xor.Projection.fine₂, ``Xor.Projection.common₁, ``Xor.Projection.common₂, ``Xor.Projection.price₁, ``Xor.Projection.price₂] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
