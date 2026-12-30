import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockOccupied
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockOrder
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

def expanded [Nonempty X] (N : Chan X B E) (hn : (N.out 1).PosDef) (d : ℕ) :=
  channel (carry (Slot d) N) (carry_pos N hn)

theorem respects [Nonempty X] (N : Chan X B E) (hn : (N.out 1).PosDef) (d : ℕ) :
    Respects (channel N hn) (expanded N hn d) := fun _ _ => carry_tensor N _ _

def binary_order (N : Chan X B E) (M : Chan X I J) :=
  ∀ (d : ℕ) (ρ : Bit → Op (Slot d × X)), (∀ i, IsState (ρ i)) →
    holevoNat (fun _ : Bit => 1/2) (fun i => (carry (Slot d) N).out (ρ i)) ≤
      holevoNat (fun _ : Bit => 1/2) (fun i => (carry (Slot d) M).out (ρ i))

theorem full_pearson [Nonempty X] [Nonempty B] [Nonempty I]
    (N : Chan X B E) (M : Chan X I J) (hn : (N.out 1).PosDef) (hm : (M.out 1).PosDef)
    (h : binary_order N M) {W D : Op X} (hw : IsState W) (hd : D.IsHermitian) :
    Dominates (M.out W) (M.out D) (N.out W) (N.out D) := by
  intro v hv _ hu
  obtain ⟨G,hg,rfl⟩ := hu
  by_contra! hl
  obtain ⟨A,C,ha,hf,hc,hs⟩ := score_test (M:=channel N hn) (Q:=channel M hm) hw hd hv hg hl
  obtain ⟨m,hm',hgap⟩ := finite_gap hs
  obtain ⟨ρ,hρ,_,he⟩ := midpoint hm' (respects N hn _) (respects M hm _) ha hf hc hgap
  exact he.not_ge (h _ ρ hρ)

end Block
open Lean in
run_cmd do
  for n in #[``Block.expanded, ``Block.respects, ``Block.binary_order, ``Block.full_pearson] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
