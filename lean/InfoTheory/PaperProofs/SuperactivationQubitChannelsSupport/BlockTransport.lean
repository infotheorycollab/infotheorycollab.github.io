import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockFull
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockRelabel
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockIsometry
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

theorem carry_embed (N : Chan X B E) (M : Chan X I E) {V : Matrix B I ℂ}
    (he : ∀ A, V*M.out A*Vᴴ = N.out A) (A : Op (R × X)) :
    ((1:Op R) ⊗ₖ V)*(carry R M).out A*((1:Op R) ⊗ₖ V)ᴴ = (carry R N).out A := by
  rw [carry_out,carry_out]
  ext ⟨i,b⟩ ⟨j,c⟩
  let Z : Op X := Matrix.of fun x y => A (i,x) (j,y)
  have h := congrArg (fun C : Op B => C b c) (he Z)
  simpa [Chan.refOut,extend,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite,
    Fintype.sum_prod_type,apply_ite star,← Finset.ite_sum_zero,Z] using h

theorem carry_gap (N : Chan X B E) (M : Chan X I E) {V : Matrix B I ℂ}
    (hv : Vᴴ*V = 1) (he : ∀ A, V*M.out A*Vᴴ = N.out A)
    {ρ : Bit → Op (R × X)} (h : ∀ i, IsState (ρ i)) :
    holevoNat (fun _ : Bit => 1/2) (fun i => (carry R N).out (ρ i)) =
    holevoNat (fun _ : Bit => 1/2) (fun i => (carry R M).out (ρ i)) := by
  have hh := holevo_iso (fun i => (carry R M).out_state (h i)) (iso_left R hv)
  simpa only [carry_embed N M he] using hh

theorem general_pearson [Nonempty X] (N : Chan X B E) (M : Chan X I J)
    (h : binary_order N M) {W A : Op X} (hw : IsState W) (ha : IsState A) :
    Dominates (M.out W) (M.out A-M.out W) (N.out W) (N.out A-N.out W) := by
  obtain ⟨F,ft,de,ne,L,V,hv,hl,he⟩ := occupied N
  obtain ⟨G,gt,dg,ng,K,U,hu,hk,hf⟩ := occupied M
  have ho : binary_order L K := by
    intro d ρ hρ
    rw [← carry_gap N L hv he hρ,← carry_gap M K hu hf hρ]
    exact h d ρ hρ
  unfold Dominates
  rw [← hf,← hf A,← he,← he A,iso_difference hu (K.out_state hw).1,
    iso_difference hv (L.out_state hw).1]
  have ht := full_pearson L K hl hk ho hw (ha.1.isHermitian.sub hw.1.isHermitian)
  have hx (O : Type) [Fintype O] (D : Type) [Fintype D] [DecidableEq O] [DecidableEq D] (Z : Chan X O D) :
      Z.out (A-W) = Z.out A - Z.out W := by
    rw [sub_eq_add_neg,← neg_one_smul ℂ W,out_add,out_smul,neg_one_smul,sub_eq_add_neg]
  rw [hx _ _ K,hx _ _ L] at ht
  exact ht

end Block
open Lean in
run_cmd do
  for n in #[``Block.carry_embed, ``Block.carry_gap, ``Block.general_pearson] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
