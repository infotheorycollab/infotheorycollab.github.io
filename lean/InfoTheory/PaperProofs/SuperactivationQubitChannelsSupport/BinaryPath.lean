import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RefOut
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BinaryNat
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
variable {A X F B E : Type} [Fintype A] [Fintype X] [Fintype F] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq F] [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem binary_path (N : Chan X B E) (ρ : Bit → Op (F × X)) (hρ : ∀ i, IsState (ρ i))
    (hg : holevoNat (fun _ : Bit => 1/2) (fun i => N.refEnv (ρ i)) <
      holevoNat (fun _ : Bit => 1/2) (fun i => N.refOut (ρ i))) {l : ℕ} (hl : 0 < l)
    (hf : Fintype.card F ≤ 2^l) (hr : 2 * (Fintype.card F * Fintype.card X) ≤ 2^l) :
    ∃ τ : Op (X × Word (64*l)), IsState τ ∧ τ.rank = 2 ∧
      0 < (N.tensor (damping.power (64*l))).ic τ := by
  obtain ⟨τ,hτ,he⟩ := path_raw N (purified ρ) (purified_pure hρ) hl hf
    (by simpa [Bit,Fintype.card_prod] using hr) (n:=64*l) (Nat.sub_le _ _)
  refine ⟨τ,hτ.1,hτ.2.1,?_⟩
  rw [he,gap_eq,purified_state hρ,refOut_cq,refEnv_cq]
  apply mul_pos (by positivity)
  rw [binary_holevo (ρ:=fun i => N.refEnv (ρ i)) (fun i => N.refEnv_state (hρ i)),
    binary_holevo (ρ:=fun i => N.refOut (ρ i)) (fun i => N.refOut_state (hρ i))] at hg
  exact sub_pos.mpr (lt_of_add_lt_add_right
    (lt_of_mul_lt_mul_left hg (Real.log_pos (by norm_num : (1:ℝ)<2)).le))


open Lean in
run_cmd do
  for n in #[``binary_path] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
