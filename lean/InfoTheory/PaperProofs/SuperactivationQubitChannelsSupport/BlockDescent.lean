import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockComparison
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

def Outweighed (N : Chan X B E) (A D : Op (R × X)) :=
  Dominates (N.refEnv A) (N.refEnv D) (N.refOut A) (N.refOut D)

variable {P : Chan X B L} {N : Chan X B E} {K : J → Op X} {W : J → Op B}

theorem branch_bounds (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1)
    (hp : (P.compl.out 1).PosDef) {A : Op (R × X)} (ha : IsState A)
    (D : Op (R × X)) {u : ℝ} (hu : u ∈ upperBounds (scores (P.refEnv A) (P.refEnv D)))
    (H : J → Op (R × E)) (hh : ∀ j, (H j).IsHermitian) :
    ∑ j, score (N.refEnv (act (K j) A)) (N.refEnv (act (K j) D)) (H j) ≤ u := by
  obtain ⟨V,hv,he⟩ := branches_env (R:=R) P N K W h hw hp
  simpa only [he] using instrument hv (P.refEnv_state ha).1 (P.refEnv D) hu hh

theorem descent [Nonempty J] (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1)
    (hp : (P.compl.out 1).PosDef) {A : Op (R × X)} (ha : IsState A)
    (D : Op (R × X)) (hb : ∀ j, Outweighed N (act (K j) A) (act (K j) D)) :
    Outweighed P A D := by
  intro u hu
  rw [branches_out P N K W h A,branches_out P N K W h D]
  exact comparison (fun j => iso_left R (hw j)) hb (branch_bounds h hw hp ha D hu)
end Block
open Lean in
run_cmd do
  for n in #[``Block.Outweighed, ``Block.branch_bounds, ``Block.descent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
