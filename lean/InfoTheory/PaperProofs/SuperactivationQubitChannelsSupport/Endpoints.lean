import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Mutual
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TwoBranch
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B E X Y : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
  (N : Chan X B E) (M : Matrix (X × Y) A ℂ)

lemma lose_entry (a : A) (b : B) (e : E) (y : Y) :
    post N (loseV Y) M ((b,()),(e,y)) a = ∑ x, N.V (b,e) x * M (x,y) a := by
  simp [post,sideV,loseV,basisMap,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,ite_mul]

lemma send_flip : flipBC (post N (sendV Y) M) = post N.compl (loseV Y) M := by
  ext ⟨⟨b,u⟩,e,y⟩ a
  simp [post,sideV,flipBC,Chan.compl,sendV,loseV,basisMap,Matrix.mul_apply,
    Fintype.sum_prod_type]

lemma lose_joint (i j : A) (b c : B) :
    jointR (post N (loseV Y) M) (i,b,()) (j,c,()) =
      N.refOut (jointR M) (i,b) (j,c) := by
  simp only [jointR, Matrix.of_apply, Fintype.sum_prod_type,lose_entry, Chan.refOut,
    extend,Chan.out,trR]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Matrix.mul_apply, Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,
    map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  simp_rw [mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma coh_lose :
    coh (post N (loseV Y) M) = conditional (N.refOut (jointR M)) := by
  let U : Matrix (B × Unit) B ℂ := basisMap fun b => (b,())
  have h : Uᴴ * U = 1 := basisMap_iso (by intro i j he; exact congrArg Prod.fst he)
  have he : jointR (post N (loseV Y) M) =
      ((1 : Op A) ⊗ₖ U) * N.refOut (jointR M) * ((1 : Op A) ⊗ₖ U)ᴴ := by
    ext ⟨i,b,u⟩ ⟨j,c,v⟩
    cases u; cases v
    rw [lose_joint]
    simp [U,basisMap,Matrix.mul_apply, Matrix.one_apply,Fintype.sum_prod_type,
      ite_mul,mul_ite,apply_ite star,← Finset.ite_sum_zero]
  rw [coh_jointR,he]
  exact trL_map_iso _ h

lemma coh_send :
    coh (post N (sendV Y) M) = -conditional (N.refEnv (jointR M)) := by
  have ht := coh_flip (post N (sendV Y) M)
  rw [send_flip,coh_lose] at ht
  have he : N.compl.out = N.env := by
    funext ρ
    ext i j
    simp [Chan.compl,Chan.out,Chan.env,trL,trR,Matrix.mul_apply]
  rw [Chan.refOut,he] at ht
  exact (neg_eq_iff_eq_neg.mp ht.symm)

lemma refOut_product (ρ : Op A) (τ : Op X) :
    N.refOut (ρ ⊗ₖ τ) = ρ ⊗ₖ N.out τ := by
  ext ⟨a,b⟩ ⟨i,j⟩
  simp only [Chan.refOut, extend,Matrix.of_apply,kronecker_apply,Chan.out,trR,
      Matrix.mul_apply,Finset.mul_sum, Finset.sum_mul]
  simp only [mul_left_comm,mul_assoc,mul_comm]


open Lean in
run_cmd do
  for n in #[``lose_entry, ``send_flip, ``lose_joint, ``coh_lose, ``coh_send, ``refOut_product] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
