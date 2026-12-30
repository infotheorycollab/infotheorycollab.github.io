import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.ConditionalSum
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchTensor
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

def outer (M : Matrix X R ℂ) (i j : R) : Op X :=
  Matrix.of fun x y => M x i * conj (M y j)

lemma outer_mul (V : Matrix B X ℂ) (M : Matrix X R ℂ) (i j : R) :
    outer (V*M) i j = V * outer M i j * Vᴴ := by
  ext b c
  simp only [outer,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma joint_out (M : Matrix X R ℂ) (i j : R) (b c : B) :
    jointR (N.V * M) (i,b) (j,c) = N.out (outer M i j) b c := by
  rw [Chan.out,← outer_mul]
  rfl

lemma joint_pos (M : Matrix (B × E) R ℂ) : (jointR M).PosSemidef := by
  let Q : Matrix (R × B) E ℂ := Matrix.of fun i e => M (i.2,e) i.1
  have he : jointR M = Q * Qᴴ := by
    ext i j; simp [jointR,Q,Matrix.mul_apply,Complex.star_def]
  rw [he]; exact posSemidef_self_mul_conjTranspose _

lemma joint_map (M : Matrix (B × E) R ℂ) (W : Op B) (i j : R) (b c : B) :
    (((1 : Op R) ⊗ₖ W) * jointR M * ((1 : Op R) ⊗ₖ W)ᴴ) (i,b) (j,c) =
      (W * (trR (outer M i j)) * Wᴴ) b c := by
  simp [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite star,
    ← Finset.ite_sum_zero,trR,outer,jointR]

def branchState (M : Matrix X R ℂ) (j : J) :=
  ((1 : Op R) ⊗ₖ W j) * jointR (N.V * (K j * M)) * ((1 : Op R) ⊗ₖ W j)ᴴ

lemma branch_joint (h : BranchRule P N K W) (M : Matrix X R ℂ) :
    jointR (P.V * M) = ∑ j, branchState N K W M j := by
  ext ⟨i,b⟩ ⟨k,c⟩
  rw [joint_out,h,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [branchState,joint_map,outer_mul,outer_mul]
  rfl

lemma branch_ic (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1)
    [Nonempty R] (M : Matrix X R ℂ) :
    P.ic (M*Mᴴ) ≤ ∑ j, N.ic (K j * (M*Mᴴ) * (K j)ᴴ) := by
  have hp (j : J) : (branchState N K W M j).PosSemidef :=
    (joint_pos _).mul_mul_conjTranspose_same _
  rw [Chan.coherent,coh_jointR,branch_joint P N K W h]
  refine (conditional_sum hp).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [branchState,trL_map_iso _ (hw j),
    show K j * (M*Mᴴ) * (K j)ᴴ = (K j*M)*(K j*M)ᴴ by
      simp only [conjTranspose_mul,Matrix.mul_assoc],Chan.coherent,coh_jointR]
  rfl


open Lean in
run_cmd do
  for n in #[``outer, ``outer_mul, ``joint_out, ``joint_pos, ``joint_map, ``branchState, ``branch_joint, ``branch_ic] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
