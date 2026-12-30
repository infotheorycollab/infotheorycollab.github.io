import InfoTheory.Bridge.WiretapCoding
import InfoTheory.Known.Channels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Known Bridge Finset
namespace Binary
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    (P : ProbDist A) (K : DMC A X) (W : DMC X Y)

theorem composed_mean (f : X → ℝ) :
    ∑ x, (K.joint P).snd.pmf x * f x =
      ∑ a, P.pmf a * ∑ x, (dmcRow K a).pmf x * f x := by
  simp only [joint_snd_pmf,dmcRow,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem composed_output :
    ((dmcComp K W).joint P).snd = (W.joint (K.joint P).snd).snd := by
  have eq (u v : ProbDist Y) (h : u.pmf = v.pmf) : u = v := by
    cases u; cases v; cases h; rfl
  apply eq
  funext y
  exact (composed_mean P K (fun x => W.trans x y)).symm

theorem prefix_information :
    (dmcComp K W).mutualInfo P = W.mutualInfo (K.joint P).snd -
      ∑ a, P.pmf a * W.mutualInfo (dmcRow K a) := by
  simp only [mutualInfo_eq_entropy_output_sub,composed_output,mul_sub,sum_sub_distrib]
  rw [composed_mean P K (fun x => ∑ y, negPLogP (W.trans x y))]
  have he (a : A) : shannonEntropy (W.joint (dmcRow K a)).snd =
      ∑ y, negPLogP ((dmcComp K W).trans a y) := rfl
  simp_rw [he]
  ring

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.composed_mean, ``Binary.composed_output, ``Binary.prefix_information] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
