import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Separation
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MeshLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

theorem operational_region (hs : Sensing.sourceCoding C.a C.b C.d C.e) :
    C.capacity = C.separated := by
  apply C.separation hs (show (0:ℝ) ≤ 1 by norm_num)
  · intro a b w
    change andLoss a b w ∈ Icc (0:ℝ) 1
    unfold andLoss
    split <;> simp
  · intro a b w
    change andLoss a b w ∈ Icc (0:ℝ) 1
    unfold andLoss
    split <;> simp

theorem exact_capacity (hs : Sensing.sourceCoding C.a C.b C.d C.e) :
    (starRate/2,starRate/2,0,0) ∈ C.capacity ∧
      IsGreatest {s : ℝ | ∃ a b, (a,b,0,0) ∈ C.capacity ∧ s = a+b} starRate := by
  rw [operational_region hs]
  refine ⟨symmetric,⟨_,_,symmetric,by ring⟩,?_⟩
  rintro _ ⟨a,b,h,rfl⟩
  exact unbounded_turns h
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.operational_region, ``Xor.exact_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
