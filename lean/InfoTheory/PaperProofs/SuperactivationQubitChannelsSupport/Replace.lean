import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Product
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y] (N : Chan X A B) (L : Chan Y C D)

/-- Ordering of optimized coherent information with arbitrary auxiliary channel. -/
def Dom : Prop :=
  ∀ {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W] [Nonempty U]
    (R : Chan U V W), (N.tensor R).Q1 ≤ (L.tensor R).Q1

lemma Chan.interchange {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W] [Nonempty U]
    (R : Chan U V W) :
    (N.tensor (L.tensor R)).Q1 = (L.tensor (R.tensor N)).Q1 := by
  rw [N.Q1_comm,Chan.Q1_assoc]

def emptyFunEquiv (X Y : Type) : (Fin 0 → X) ≃ (Fin 0 → Y) where
  toFun _ := Fin.elim0
  invFun _ := Fin.elim0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

variable {N L}

lemma Dom.power (h : Dom N L) (n : ℕ) : Dom (N.power n) (L.power n) := by
  induction n with
  | zero =>
    intro U V W _ _ _ _ _ _ _ R
    apply le_of_eq
    apply Q1_eq (Equiv.prodCongr (emptyFunEquiv X Y) (Equiv.refl U))
      (Equiv.prodCongr (emptyFunEquiv A C) (Equiv.refl V))
      (Equiv.prodCongr (emptyFunEquiv B D) (Equiv.refl W))
    intro a b x
    simp [Chan.tensor,Chan.power]
  | succ n ih =>
    intro U V W _ _ _ _ _ _ _ R
    rw [N.Q1_tensor_succ,L.Q1_tensor_succ,N.Q1_assoc,L.Q1_assoc]
    apply le_trans (h _)
    rw [L.interchange,L.interchange]
    exact ih _

lemma Dom.capacity (h : Dom N L) : N.Q ≤ L.Q := by
  apply N.Q_le
  intro n hn
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (L.block_le_Q hn)
  cases n with
  | zero => exact False.elim (by omega)
  | succ n =>
    rw [N.Q1_power_succ,L.Q1_power_succ]
    apply le_trans (h _)
    rw [L.Q1_comm,L.Q1_comm]
    exact h.power n _

lemma Dom.tensor (h : Dom N L) {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W] [Nonempty U]
    (R : Chan U V W) : Dom (N.tensor R) (L.tensor R) := by
  intro Z P Q _ _ _ _ _ _ _ M
  rw [Chan.Q1_assoc, Chan.Q1_assoc]
  exact h _

lemma Dom.left (h : Dom N L) {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W] [Nonempty U]
    (R : Chan U V W) : Dom (R.tensor N) (R.tensor L) := by
  intro Z P Q _ _ _ _ _ _ _ M
  rw [Chan.Q1_assoc,Chan.Q1_assoc,R.interchange,R.interchange]
  exact h _

lemma Chan.append_dom (N : Chan X A B) (L : Chan Y C D) : Dom N (N.tensor L) := by
  intro Z P Q _ _ _ _ _ _ _ R
  rw [Chan.Q1_assoc,N.interchange,L.Q1_comm,N.Q1_comm R]
  exact (R.tensor N).append L


open Lean in
run_cmd do
  for n in #[``Dom, ``Chan.interchange, ``emptyFunEquiv, ``Dom.power, ``Dom.capacity, ``Dom.tensor, ``Dom.left, ``Chan.append_dom] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
