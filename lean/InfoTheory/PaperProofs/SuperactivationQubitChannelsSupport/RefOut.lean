import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BinaryCQ
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A X F B E : Type} [Fintype A] [Fintype X] [Fintype F] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq F] [DecidableEq X] [DecidableEq B] [DecidableEq E]
variable (N : Chan X B E)

lemma Chan.refOut_state {ρ : Op (F × X)} (h : IsState ρ) : IsState (N.refOut ρ) := by
  let v := ((1 : Op F) ⊗ₖ N.V).submatrix (Equiv.prodAssoc F B E) id
  have hv : vᴴ * v = 1 := by
    ext i j
    have ht := iso_left F N.iso
    rw [← ht]
    simp only [v,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
    exact (Equiv.prodAssoc F B E).sum_comp (fun z =>
      star (((1 : Op F) ⊗ₖ N.V) z i) * ((1 : Op F) ⊗ₖ N.V) z j)
  have he : N.refOut ρ = trR (v * ρ * vᴴ) := by
    ext ⟨f,b⟩ ⟨g,c⟩
    simp [Chan.refOut,extend,Chan.out,trR,v,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite,
      Fintype.sum_prod_type,apply_ite star,← Finset.ite_sum_zero]
  rw [he]
  exact (h.conj hv).left

lemma Chan.refOut_compl : N.compl.refOut (R:=F) = N.refEnv := by
  have hs : N.compl.out = N.env := by
    funext ρ
    ext i j
    simp [Chan.compl,Chan.out,Chan.env,trL,trR,Matrix.mul_apply]
  funext ρ; rw [Chan.refOut,hs]; rfl

lemma Chan.refEnv_state {ρ : Op (F × X)} (h : IsState ρ) : IsState (N.refEnv ρ) := by
  rw [← N.refOut_compl]; exact N.compl.refOut_state h

lemma refOut_cq (ρ : Bit → Op (F × X)) :
    extend N.refOut (cq ρ) = cq (fun i => N.refOut (ρ i)) := by
  ext ⟨i,f,b⟩ ⟨j,g,c⟩
  rw [cq_entry]
  by_cases hij : i=j
  · subst j
    simp only [extend,Chan.refOut,Chan.out,trR,Matrix.of_apply,Matrix.mul_apply,
      cq_entry,ite_true,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by
      rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)))
  simp [extend,Chan.refOut,Chan.out,trR,Matrix.mul_apply,cq_entry,hij]

lemma refEnv_cq (ρ : Bit → Op (F × X)) :
    extend N.refEnv (cq ρ) = cq (fun i => N.refEnv (ρ i)) := by
  rw [← N.refOut_compl]; exact refOut_cq N.compl ρ


open Lean in
run_cmd do
  for n in #[``Chan.refOut_state, ``Chan.refOut_compl, ``Chan.refEnv_state, ``refOut_cq, ``refEnv_cq] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
