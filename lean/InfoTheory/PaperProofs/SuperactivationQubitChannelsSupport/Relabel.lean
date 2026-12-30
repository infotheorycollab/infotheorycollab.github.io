import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Parallel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

variable {N : Chan X A B} {L : Chan Y C D} {J : Matrix Y X ℂ}
    {P : Matrix C A ℂ} {Q : Matrix D B ℂ}

lemma Simulation.left {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W]
    (h : Simulation N L J P Q) (R : Chan U V W) :
    Simulation (R.tensor N) (R.tensor L) ((1 : Op U) ⊗ₖ J)
      ((1 : Op V) ⊗ₖ P) ((1 : Op W) ⊗ₖ Q) := by
  constructor
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul,h.input,conjTranspose_one,
      Matrix.one_mul,one_kronecker_one]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul,h.receiver,conjTranspose_one,
      Matrix.one_mul,one_kronecker_one]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul,h.environment,conjTranspose_one,
      Matrix.one_mul,one_kronecker_one]
  ext ⟨⟨v,c⟩,w,d⟩ ⟨u,x⟩
  have hh := congrArg (fun M => M (c,d) x) h.amplitudes
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply] at hh
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    Chan.tensor,Matrix.of_apply,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [show (∑ y, R.V (v,w) u * L.V (c,d) y * J y x) =
    R.V (v,w) u * (∑ y, L.V (c,d) y * J y x) by simp_rw [mul_assoc,Finset.mul_sum],hh]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma relabel (e : X ≃ Y) (p : A ≃ C) (q : B ≃ D)
    (h : ∀ a b x, L.V (p a,q b) (e x) = N.V (a,b) x) :
    Simulation N L (basisMap e) (basisMap p) (basisMap q) := by
  refine ⟨basisMap_iso e.injective,basisMap_iso p.injective,basisMap_iso q.injective,?_⟩
  ext ⟨c,d⟩ x
  obtain ⟨a,rfl⟩ := p.surjective c
  obtain ⟨b,rfl⟩ := q.surjective d
  rw [basisMap_right,h,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [basisMap,ite_mul,← Finset.ite_sum_zero]

lemma Q1_eq [Nonempty X] [Nonempty Y] (e : X ≃ Y) (p : A ≃ C) (q : B ≃ D)
    (h : ∀ a b x, L.V (p a,q b) (e x) = N.V (a,b) x) : N.Q1 = L.Q1 := by
  apply le_antisymm (relabel e p q h).Q1
  apply (relabel e.symm p.symm q.symm (N:=L) (L:=N) ?_).Q1
  intro c d y
  simpa using (h (p.symm c) (q.symm d) (e.symm y)).symm


open Lean in
run_cmd do
  for n in #[``Simulation.left, ``relabel, ``Q1_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
