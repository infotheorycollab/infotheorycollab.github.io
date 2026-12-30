import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Product
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {X B E D Y C F R J : Type} [Fintype X] [Fintype B] [Fintype E] [Fintype D]
  [Fintype Y] [Fintype C] [Fintype F] [Fintype R] [Fintype J]
  [DecidableEq X] [DecidableEq B] [DecidableEq E] [DecidableEq D] [DecidableEq Y]
  [DecidableEq C] [DecidableEq F] [DecidableEq R]
variable (P : Chan X B D) (N : Chan X B E) (K : J → Op X) (W : J → Op B)

def BranchRule : Prop := ∀ ρ, P.out ρ = ∑ j, W j * N.out (K j * ρ * (K j)ᴴ) * (W j)ᴴ

lemma out_sum (ρ : J → Op X) : N.out (∑ j, ρ j) = ∑ j, N.out (ρ j) := by
  ext i k
  simp only [Chan.out,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_apply,trR,Matrix.of_apply]
  exact Finset.sum_comm

lemma kron_parts (ρ : Op (X × Y)) :
    ρ = ∑ p : X × X, Matrix.single p.1 p.2 (1 : ℂ) ⊗ₖ
      ρ.submatrix (fun i => (p.1,i)) (fun j => (p.2,j)) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [Matrix.sum_apply,Matrix.single_apply,Fintype.sum_prod_type,ite_mul,ite_and]

def carry (Y : Type) [DecidableEq Y] (T : J → Op X) := fun j => T j ⊗ₖ (1 : Op Y)

lemma carry_unit (hw : ∀ j, (W j)ᴴ * W j = 1) (j : J) :
    (carry C W j)ᴴ * carry C W j = 1 := by
  rw [carry,conjTranspose_kronecker,← mul_kronecker_mul,hw,conjTranspose_one,Matrix.one_mul,
    one_kronecker_one]

lemma carry_act (ρ : Op X) (τ : Op Y) (j : J) :
    carry Y K j * (ρ ⊗ₖ τ) * (carry Y K j)ᴴ = (K j * ρ * (K j)ᴴ) ⊗ₖ τ := by
  simp only [carry,conjTranspose_kronecker,← mul_kronecker_mul,Matrix.one_mul,
    conjTranspose_one,Matrix.mul_one]

lemma branch_tensor (h : BranchRule P N K W) (L : Chan Y C F) :
    BranchRule (P.tensor L) (N.tensor L) (carry Y K) (carry C W) := by
  have he (ρ : Op X) (τ : Op Y) :
      (P.tensor L).out (ρ ⊗ₖ τ) =
        ∑ j, carry C W j * (N.tensor L).out (carry Y K j * (ρ ⊗ₖ τ) * (carry Y K j)ᴴ) *
          (carry C W j)ᴴ := by
    simp_rw [carry_act,Chan.tensor_out,carry_act, h _]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [kronecker_apply,Matrix.sum_apply,Finset.sum_mul]
  intro ρ
  rw [kron_parts ρ,out_sum]
  simp only [he,Matrix.mul_sum,Matrix.sum_mul,out_sum]
  exact Finset.sum_comm


open Lean in
run_cmd do
  for n in #[``BranchRule, ``out_sum, ``kron_parts, ``carry, ``carry_unit, ``carry_act, ``branch_tensor] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
