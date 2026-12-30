import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Relabel
import Mathlib.Data.Fin.Tuple.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y] (N : Chan X A B) (L : Chan Y C D)

lemma Chan.Q1_comm : (N.tensor L).Q1 = (L.tensor N).Q1 := by
  apply Q1_eq (Equiv.prodComm _ _) (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  intro a b x
  exact mul_comm _ _

lemma Chan.Q1_assoc {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W] [Nonempty U]
    (R : Chan U V W) :
    ((N.tensor L).tensor R).Q1 = (N.tensor (L.tensor R)).Q1 := by
  apply Q1_eq (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
  intro a b x
  exact (mul_assoc _ _ _).symm

lemma Chan.Q1_power_succ (n : ℕ) : (N.power (n+1)).Q1 = (N.tensor (N.power n)).Q1 := by
  symm
  apply Q1_eq (Fin.consEquiv (fun _ => X)) (Fin.consEquiv (fun _ => A))
    (Fin.consEquiv (fun _ => B))
  intro a b x
  simp [Chan.power,Chan.tensor,Fin.consEquiv, Fin.prod_univ_succ]

lemma Chan.Q1_tensor_succ (n : ℕ) : ((N.power (n+1)).tensor L).Q1 =
    ((N.tensor (N.power n)).tensor L).Q1 := by
  symm
  apply Q1_eq (Equiv.prodCongr (Fin.consEquiv (fun _ => X)) (Equiv.refl Y))
    (Equiv.prodCongr (Fin.consEquiv (fun _ => A)) (Equiv.refl C))
    (Equiv.prodCongr (Fin.consEquiv (fun _ => B)) (Equiv.refl D))
  intro a b x
  simp [Chan.power,Chan.tensor,Fin.consEquiv, Fin.prod_univ_succ]

def separate (n : ℕ) (X Y : Type) : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

lemma Chan.Q1_parallel (n : ℕ) :
    ((N.tensor L).power n).Q1 = ((N.power n).tensor (L.power n)).Q1 := by
  apply Q1_eq (separate n X Y) (separate n A C) (separate n B D)
  intro a b x
  simp [separate,Chan.power,Chan.tensor,Finset.prod_mul_distrib]

def groupBlocks (m n : ℕ) (X : Type) : (Fin (n*m) → X) ≃ (Fin n → Fin m → X) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl X)).trans (Equiv.curry _ _ _)

lemma Chan.Q1_blocks (m n : ℕ) :
    (N.power (n*m)).Q1 = ((N.power m).power n).Q1 := by
  apply Q1_eq (groupBlocks m n X) (groupBlocks m n A) (groupBlocks m n B)
  intro a b x
  simp only [Chan.power,Matrix.of_apply]
  rw [← Equiv.prod_comp (finProdFinEquiv (m:=n) (n:=m)),Fintype.prod_prod_type]
  rfl


open Lean in
run_cmd do
  for n in #[``Chan.Q1_comm, ``Chan.Q1_assoc, ``Chan.Q1_power_succ, ``Chan.Q1_tensor_succ, ``separate, ``Chan.Q1_parallel, ``groupBlocks, ``Chan.Q1_blocks] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
