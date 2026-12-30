import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CloudSupport
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Set
variable {A B X Y G H O D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [Fintype G] [Fintype H] [Fintype O]
namespace Channel
variable (C : Channel A B X Y G H O D E) (U : Cloud X Y)

theorem bounded {z x : Point} (h : C.feasible U z x) :
    ∃ V : Cloud X Y, V.n ≤ Fintype.card X * Fintype.card Y + 4 ∧ C.feasible V z x := by
  obtain ⟨V,hn,hl,h₁,h₂,ha,hb,hc⟩ := C.support U
  obtain ⟨hx,hy,hd,he,r,s,hr,hs,hu,hv,hi,hj,hk,ht⟩ := h
  refine ⟨V,hn,hx,hy,hd,he,r,s,hr,hs,h₁.symm ▸ hu,h₂.symm ▸ hv,
    ha.symm ▸ hi,hb.symm ▸ hj,hk.trans hc,?_⟩
  simpa only [joint,hl] using ht

theorem region_bounded (t : ℕ) :
    C.region t = {x | ∃ z, protocol C.d C.e t C.a C.b z ∧ ∃ V : Cloud X Y,
      V.n ≤ Fintype.card X * Fintype.card Y + 4 ∧ C.feasible V z x} := by
  ext x
  constructor
  · rintro ⟨z,hz,V,hv⟩
    exact ⟨z,hz,C.bounded V hv⟩
  · rintro ⟨z,hz,V,_,hv⟩
    exact ⟨z,hz,V,hv⟩
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.bounded, ``Channel.region_bounded] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
