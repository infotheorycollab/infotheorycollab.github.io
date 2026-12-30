import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockNoise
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
variable [Nonempty I] [Nonempty J] [Nonempty L]

/-- A reference already incorporated in I is left in place. The additional
register is untouched by both maps. Output spaces are the occupied supports. -/
def LessNoisyExtensions (M : FaithfulChannelMap I J) (Q : FaithfulChannelMap I L) :=
  ∀ d : ℕ, ∃ (N : FaithfulChannelMap (Slot d × I) (Slot d × J))
    (P : FaithfulChannelMap (Slot d × I) (Slot d × L)),
      Respects M N ∧ Respects Q P ∧ IsLessNoisy N P

theorem measured {M : FaithfulChannelMap I J} {Q : FaithfulChannelMap I L}
    (h : LessNoisyExtensions M Q) {W D : Op I} (hw : IsState W) (hd : D.IsHermitian) :
    Dominates (Q.toFun W) (Q.toFun D) (M.toFun W) (M.toFun D) := by
  intro v hv u hu
  obtain ⟨G,hg,rfl⟩ := hu
  by_contra! hl
  obtain ⟨A,B,ha,hf,hb,hg⟩ := score_test (M:=M) (Q:=Q) hw hd hv hg hl
  obtain ⟨m,hm,hgap⟩ := finite_gap hg
  obtain ⟨N,P,hn,hp,hln⟩ := h (2*m)
  obtain ⟨ρ,hρ,_,hs⟩ := midpoint hm hn hp ha hf hb hgap
  exact hs.not_ge (hln 2 (fun _ => 1/2) ρ (fun _ => by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) hρ)

theorem pearson {M : FaithfulChannelMap I J} {Q : FaithfulChannelMap I L}
    (h : LessNoisyExtensions M Q) {W R : Op I} (hw : IsState W) (hr : IsState R) :
    Dominates (Q.toFun W) (Q.toFun R-Q.toFun W)
      (M.toFun W) (M.toFun R-M.toFun W) := by
  rw [← M.map_sub,← Q.map_sub]
  exact measured h hw (hr.1.isHermitian.sub hw.1.isHermitian)

end Block
open Lean in
run_cmd do
  for n in #[``Block.measured, ``Block.pearson] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
