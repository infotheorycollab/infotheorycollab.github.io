import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TwirlEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]
variable (N : Chan X B E)

lemma carry_alice (K : Op F) (ρ : Op (F × X)) :
    (Block.carry F N).out (alice K ρ) = alice K ((Block.carry F N).out ρ) := by
  have he {Y : Type} [Fintype Y] [DecidableEq Y] (A : Op F) (B : Op Y) :
      alice K (A ⊗ₖ B) = (K * A * Kᴴ) ⊗ₖ B := by
    simp only [alice,conjTranspose_kronecker,← mul_kronecker_mul,Matrix.one_mul,
      conjTranspose_one,Matrix.mul_one]
  have hs {Y J : Type} [Fintype Y] [DecidableEq Y] [Fintype J] (T : J → Op (F × Y)) :
      alice K (∑ j, T j) = ∑ j, alice K (T j) := by
    simp only [alice,Matrix.mul_sum,Matrix.sum_mul]
  rw [kron_parts ρ]
  simp only [hs,he,out_sum,Block.carry_tensor]

lemma conditional_dpi {n : ℕ} [NeZero n] [Nonempty E] {ρ : Op (Fin n × X)} (h : IsState ρ) :
    conditional (N.refOut ρ) ≤ conditional ρ := by
  have he := (Block.carry (Fin n) N).loss (ensembleRotate ρ) (rotate_state ρ h)
  have hx (k : Key n) :
      (Block.carry (Fin n) N).out (ensembleRotate ρ k) = ensembleRotate (N.refOut ρ) k := by
    rw [ensembleRotate,carry_alice,Block.carry_out]; rfl
  simp only [hx] at he
  rw [rotate_info _ h,rotate_info _ (N.refOut_state h)] at he
  exact le_of_add_le_add_left (le_of_mul_le_mul_left (le_of_add_le_add_right he)
    (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) 2))

lemma amplified_conditional {n : ℕ} [NeZero n] [Nonempty E] {ρ : Op (Fin n × (F × X))}
    (h : IsState ρ) : conditional (extend N.refOut ρ) ≤ conditional ρ := by
  have he : (Block.carry F N).out = N.refOut := funext (Block.carry_out N)
  have hd := conditional_dpi (Block.carry F N) h
  rw [Chan.refOut,he] at hd
  exact hd


open Lean in
run_cmd do
  for n in #[``carry_alice, ``conditional_dpi, ``amplified_conditional] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
