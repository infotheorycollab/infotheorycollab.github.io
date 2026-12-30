import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Replace
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y]

lemma Q_eq {N : Chan X A B} {L : Chan Y C D} (e : X ≃ Y) (p : A ≃ C) (q : B ≃ D)
    (h : ∀ a b x, L.V (p a,q b) (e x) = N.V (a,b) x) : N.Q = L.Q := by
  apply le_antisymm (relabel e p q h).capacity
  apply (relabel e.symm p.symm q.symm (N:=L) (L:=N) ?_).capacity
  intro c d y
  simpa using (h (p.symm c) (q.symm d) (e.symm y)).symm

variable (N : Chan X A B) (L : Chan Y C D)

def constOne (X : Type) : X ≃ (Fin 1 → X) where
  toFun x _ := x
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by ext i; rw [Subsingleton.elim i 0]

lemma Chan.Q1_le_Q : N.Q1 ≤ N.Q := by
  have he : N.Q1 = (N.power 1).Q1 := by
    apply Q1_eq (constOne X) (constOne A) (constOne B)
    intro a b x
    simp [Chan.power,constOne]
  simpa [← he] using N.block_le_Q (by decide : 0 < 1)

lemma Chan.Q_comm : (N.tensor L).Q = (L.tensor N).Q := by
  apply Q_eq (Equiv.prodComm _ _) (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  intro a b x
  exact mul_comm _ _

lemma Chan.Q_parallel (n : ℕ) :
    ((N.tensor L).power n).Q = ((N.power n).tensor (L.power n)).Q := by
  apply Q_eq (separate n X Y) (separate n A C) (separate n B D)
  intro a b x
  simp [separate,Chan.power,Chan.tensor,Finset.prod_mul_distrib]

lemma Chan.dom_power {n : ℕ} (hn : 0 < n) : Dom N (N.power n) := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ n =>
    intro U V W _ _ _ _ _ _ _ R
    rw [Chan.Q1_tensor_succ]
    exact N.append_dom _ _

lemma Chan.Q_power_le {m : ℕ} (hm : 0 < m) : (N.power m).Q ≤ N.Q * m := by
  apply Chan.Q_le
  intro k hk
  have he := N.block_le_Q (Nat.mul_pos hk hm)
  rw [Chan.Q1_blocks, Nat.cast_mul, div_mul_eq_div_div] at he
  exact (div_le_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mp he

lemma Chan.pad_right {m : ℕ} (hm : 0 < m) :
    (N.tensor (L.power m)).Q ≤ (N.tensor L).Q * m := by
  apply le_trans (Dom.capacity (Dom.tensor (N.dom_power hm) (L.power m)))
  rw [← Chan.Q_parallel]
  exact Chan.Q_power_le _ hm

lemma Chan.pad_left {n : ℕ} (hn : 0 < n) :
    ((N.power n).tensor L).Q ≤ (N.tensor L).Q * n := by
  apply le_trans (Dom.capacity (Dom.left (L.dom_power hn) (N.power n)))
  rw [← Chan.Q_parallel]
  exact Chan.Q_power_le _ hn

lemma Chan.padded_ic {m : ℕ} (hm : 0 < m) {ρ : Op (X × (Fin m → Y))} (h : IsState ρ) :
    (N.tensor (L.power m)).ic ρ / (m:ℝ) ≤ (N.tensor L).Q := by
  apply (div_le_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mpr
  exact ((Chan.ic_le_Q1 _ h).trans (Chan.Q1_le_Q _)).trans (N.pad_right L hm)


open Lean in
run_cmd do
  for n in #[``Q_eq, ``constOne, ``Chan.Q1_le_Q, ``Chan.Q_comm, ``Chan.Q_parallel, ``Chan.dom_power, ``Chan.Q_power_le, ``Chan.pad_right, ``Chan.pad_left, ``Chan.padded_ic] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
