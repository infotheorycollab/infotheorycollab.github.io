import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.DistillChoi
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]

lemma post_mono (K : Op A) {ρ : Op (A × B)} (h : Postselect (alice K ρ)) : Postselect ρ := by
  obtain ⟨n,hn,T,hT⟩ := h
  rw [copies_alice,alice_mul] at hT
  exact ⟨n,hn,T * many K n,hT⟩

lemma post_equiv (K : Op A) (hu : IsUnit K) (ρ : Op (A × B)) :
    Postselect (alice K ρ) ↔ Postselect ρ := by
  refine ⟨post_mono K,fun h => post_mono K⁻¹ ?_⟩
  rw [alice_mul,Matrix.nonsing_inv_mul K ((isUnit_iff_isUnit_det K).mp hu)]
  simpa [alice,one_kronecker_one] using h

def shared (ρ : Op (A × B)) (τ : Op (C × D)) : Op ((A × C) × (B × D)) :=
  (ρ ⊗ₖ τ).submatrix (Equiv.prodProdProdComm A C B D) (Equiv.prodProdProdComm A C B D)

lemma shared_state {ρ : Op (A × B)} {τ : Op (C × D)} (h : IsState ρ) (k : IsState τ) :
    IsState (shared ρ τ) := by
  refine ⟨(h.kron k).1.submatrix _,?_⟩
  exact ((Equiv.prodProdProdComm A C B D).sum_comp (fun p => (ρ ⊗ₖ τ) p p)).trans (h.kron k).2

lemma shared_choi (N : Chan X B E) (L : Chan Y C F) :
    shared N.choi L.choi = (N.tensor L).choi := by
  ext ⟨⟨x,y⟩,b,c⟩ ⟨⟨z,w⟩,d,f⟩
  simp only [shared,Matrix.submatrix_apply,Equiv.prodProdProdComm,Equiv.coe_fn_mk,
    kronecker_apply,Chan.choi,Chan.tensor,Matrix.of_apply,map_mul,Fintype.card_prod,
    Nat.cast_mul,Fintype.sum_prod_type,div_mul_div_comm,Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma shared_alice (K : Op A) (ρ : Op (A × B)) (τ : Op (C × D)) :
    shared (alice K ρ) τ = alice (K ⊗ₖ (1 : Op C)) (shared ρ τ) := by
  ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨x,z⟩,y,w⟩
  rw [alice_entry]
  simp [shared,alice_entry,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite,
    apply_ite (conj : ℂ → ℂ),← Finset.ite_sum_zero,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))


open Lean in
run_cmd do
  for n in #[``post_mono, ``post_equiv, ``shared, ``shared_state, ``shared_choi, ``shared_alice] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
