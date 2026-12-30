import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockComplete
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BinaryPath
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

set_option maxHeartbeats 800000 in
theorem lifted [Nonempty R] [Nonempty X] [Nonempty E] [Nonempty B] (N : Chan X B E)
    (hn : (N.out 1).PosDef) (hp : (N.compl.out 1).PosDef)
    {m : ℕ} (hm : 0 < m) {W D : Op (R × X)} (hw : IsState W)
    (hf : W.PosDef) (hd : D.IsHermitian)
    (hg : (4*m+1:ℝ)*fisher (N.refEnv W) (N.refEnv D) (1/2) <
      4*m*fisher (N.refOut W) (N.refOut D) (1/2)) :
    ∃ ρ : Bit → Op ((Slot (2*m) × R) × X), (∀ i, IsState (ρ i)) ∧
      holevoNat (fun _ : Bit => 1/2) (fun i => N.refEnv (ρ i)) <
      holevoNat (fun _ : Bit => 1/2) (fun i => N.refOut (ρ i)) := by
  have hg' : (4*m+1:ℝ)*fisher ((carry R N.compl).out W) ((carry R N.compl).out D) (1/2) <
      4*m*fisher ((carry R N).out W) ((carry R N).out D) (1/2) := by
    rw [carry_out,carry_out,carry_out,carry_out,N.refOut_compl]; exact hg
  obtain ⟨ρ,hρ,_,he⟩ := midpoint hm
    (respects (carry R N) (carry_pos N hn) (2*m))
    (respects (carry R N.compl) (carry_pos N.compl hp) (2*m))
    hw ⟨hf.posSemidef,hf.eigenvalues_pos⟩ hd hg'
  refine ⟨fun i => assoc (ρ i),fun i => assoc_state (hρ i),?_⟩
  rw [← N.refOut_compl,carry_information N hρ,carry_information N.compl hρ]
  exact he

theorem helper [Nonempty R] [Nonempty X] [Nonempty E] [Nonempty B] (N : Chan X B E)
    (hr : Fintype.card R = 2) (hx : Fintype.card X = 2)
    (hn : (N.out 1).PosDef) (hp : (N.compl.out 1).PosDef)
    {m : ℕ} (hm : 0 < m) {W D : Op (R × X)} (hw : IsState W)
    (hf : W.PosDef) (hd : D.IsHermitian)
    (hg : (4*m+1:ℝ)*fisher (N.refEnv W) (N.refEnv D) (1/2) <
      4*m*fisher (N.refOut W) (N.refOut D) (1/2)) :
    let l := Nat.clog 2 (16*(m+1))
    ∃ τ : Op (X × Word (64*l)), IsState τ ∧ τ.rank = 2 ∧
      0 < (N.tensor (damping.power (64*l))).ic τ := by
  intro l
  have hl : 16*(m+1) ≤ 2^l := Nat.le_pow_clog (by decide) _
  obtain ⟨ρ,hρ,he⟩ := lifted N hn hp hm hw hf hd hg
  refine binary_path N ρ hρ he ?_ ?_ ?_
  · by_contra! h
    rw [show l = 0 by omega,pow_zero] at hl
    omega
  · rw [Fintype.card_prod,size]
    simp only [hr,hx]
    omega
  · rw [Fintype.card_prod,size]
    simp only [hr,hx]
    omega
end Block
open Lean in
run_cmd do
  for n in #[``Block.lifted, ``Block.helper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
