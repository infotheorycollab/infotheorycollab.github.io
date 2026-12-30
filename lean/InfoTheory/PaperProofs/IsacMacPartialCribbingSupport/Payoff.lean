import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Mesh
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Xor

theorem mesh_protocol {N : ℕ} (hN : 0 < N) :
    protocol andLoss andLoss (2*N) fair fair (payoff N/2,payoff N/2,0,0) := by
  obtain ⟨l,r,s,hl,ht,he⟩ := tail_rounds hN (Nat.zero_le _)
  have hz : param hN (Nat.zero_le _) = (⟨1/2,by constructor <;> norm_num⟩ : Param) :=
    Subtype.ext (first_node N)
  rw [hz] at ht he
  have hh : r+s = payoff N := by
    unfold payoff
    rw [Finset.range_eq_Ico]
    change r+s = 4*(1/2:ℝ)^2 * _ at he
    rw [show (4:ℝ)*(1/2)^2=1 by norm_num,one_mul] at he
    exact he
  have hp := symmetrize ht
  rw [hl,Nat.sub_zero,hh] at hp
  exact hp

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.mesh_protocol] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
