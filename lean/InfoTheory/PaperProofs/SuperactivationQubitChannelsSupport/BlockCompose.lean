import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockDescent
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

theorem compose_rule {M : Chan X B I} {P : Chan X B L} {N : Chan X B E}
    {T : R → Op X} {Z : R → Op B} {K : J → Op X} {W : J → Op B}
    (hm : BranchRule M P T Z) (hp : BranchRule P N K W) :
    BranchRule M N (fun ij : R × J => K ij.2 * T ij.1)
      (fun ij => Z ij.1 * W ij.2) := by
  intro A
  rw [hm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [hp,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_mul,Matrix.mul_assoc]

theorem measured_descent [Nonempty J] {P : Chan X B L} {N : Chan X B E}
    {K : J → Op X} {W : J → Op B} (h : BranchRule P N K W)
    (hw : ∀ j, (W j)ᴴ * W j = 1) (hp : (P.compl.out 1).PosDef)
    {A : Op (R × X)} (ha : IsState A) (C : Op (R × X))
    (hb : ∀ j, MeasuredAt N (act (K j) C) (act (K j) A)) : MeasuredAt P C A := by
  intro u hu
  have hv : ∀ G : J → Op (R × E), (∀ j, (G j).IsHermitian) →
      ∑ j, score (N.refEnv (act (K j) A))
        (N.refEnv (act (K j) C) - N.refEnv (act (K j) A)) (G j) ≤ u := by
    obtain ⟨V,hv,he⟩ := branches_env (R:=R) P N K W h hw hp
    intro G hg
    simpa only [Matrix.mul_sub,Matrix.sub_mul,he] using
      instrument hv (P.refEnv_state ha).1 _ hu hg
  have hend := comparison (fun j => iso_left R (hw j)) hb hv
  rw [branches_out P N K W h A,branches_out P N K W h C,← Finset.sum_sub_distrib]
  simp only [Matrix.mul_sub,Matrix.sub_mul] at hend
  exact hend
end Block
open Lean in
run_cmd do
  for n in #[``Block.compose_rule, ``Block.measured_descent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
