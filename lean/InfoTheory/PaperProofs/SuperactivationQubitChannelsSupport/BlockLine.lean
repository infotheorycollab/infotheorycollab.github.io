import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockNormalize
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockQubitGain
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

theorem ref_line (N : Chan X B E) (A D : Op (R × X)) (t : ℝ) :
    N.refOut (A + (t:ℂ) • D) - N.refOut A = (t:ℂ) • N.refOut D := by
  rw [← carry_out,← carry_out,← carry_out,out_add,out_smul,add_sub_cancel_left]

theorem measured_line [Nonempty X] [Nonempty R] (N : Chan X B E)
    (hn : (N.out 1).PosDef) (hp : (N.compl.out 1).PosDef)
    {A D : Op (R × X)} (ha : A.PosDef) (hd : D.IsHermitian) {t : ℝ}
    (ht : 0 < t) (h : MeasuredAt N (A + (t:ℂ) • D) A) :
    recF N A D ≤ envF N A D := by
  rw [MeasuredAt,← N.refOut_compl,ref_line,ref_line] at h
  have he : ((t:ℂ) • D).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hd.eq]
  have hh := h (by
    simpa only [← N.refOut_compl,ref_scale] using
      (ref_max N.compl hp ha he).2 :
        fisher (N.compl.refOut A) ((t:ℂ) • N.compl.refOut D) (1/2) ∈
        upperBounds (scores (N.compl.refOut A) ((t:ℂ) • N.compl.refOut D)))
    (by simpa only [ref_scale] using (ref_max N hn ha he).1 :
      fisher (N.refOut A) ((t:ℂ) • N.refOut D) (1/2) ∈
        scores (N.refOut A) ((t:ℂ) • N.refOut D))
  rw [N.refOut_compl,square_scale,square_scale] at hh
  exact le_of_mul_le_mul_left hh (by positivity : 0 < t^2)
end Block
open Lean in
run_cmd do
  for n in #[``Block.ref_line, ``Block.measured_line] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
