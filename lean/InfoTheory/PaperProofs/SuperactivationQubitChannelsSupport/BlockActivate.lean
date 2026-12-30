import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockPerturb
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

theorem activate_rank (c : Filter.Chen) (a : Filter.Axes) (d : Filter.ChoiAD)
    (N : Chan Bit Bit E) (hn : ¬ N.AD) :
    let m := ⌈1/(4 * Filter.margin N.choi)⌉₊
    let l := Nat.clog 2 (16*(m+1))
    ∃ τ : Op (Bit × Word (64*l)), IsState τ ∧ τ.rank = 2 ∧
      0 < (N.tensor (damping.power (64*l))).ic τ := by
  obtain ⟨p,hp,K,W,_,hw,hk,he,_,_,_,hr⟩ := align_pauli c a d N hn
  have h : BranchRule (Pauli p hp) N K W := fun A => congrFun he A
  have ht := (Filter.at_margin c N.choi_state (Filter.not_K d hn)).1
  exact transfer (complete_exact _ _ _ _ h hw (fun j => (hk j).1)) (two_pauli hp ht hr)
end Block
open Lean in
run_cmd do
  for n in #[``Block.activate_rank] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
