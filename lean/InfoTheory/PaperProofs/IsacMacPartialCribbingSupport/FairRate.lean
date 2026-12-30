import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FairInput
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorConverse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

theorem attain {t : ℕ} {r : ℝ} (hr : 0 ≤ r) (hu : r+r ≤ 1)
    (h : protocol andLoss andLoss t fair fair (r,r,0,0)) :
    (r,r,0,0) ∈ C.region t := by
  refine ⟨_,h,independent,hr,hr,le_rfl,le_rfl,0,0,⟨le_rfl,hr⟩,⟨le_rfl,hr⟩,?_⟩
  have hf : shannonEntropy C.a = 1 := fair_entropy
  have hg : shannonEntropy C.b = 1 := fair_entropy
  rw [hf,hg,budget.1,budget.2,cut_zero first_inj,cut_zero second_inj,
    cut_zero tag_inj,joint_bit]
  simp only [total]
  exact ⟨by linarith,by linarith,le_rfl,le_rfl,by norm_num,hu⟩

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.attain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
