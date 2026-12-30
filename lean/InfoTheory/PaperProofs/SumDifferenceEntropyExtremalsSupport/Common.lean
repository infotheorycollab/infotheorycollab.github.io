import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Blocks
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Decomposition
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem reflect_conv (P Q : GroupPMF G) :
    reflect (P.conv Q) = (reflect P).conv (reflect Q) := by
  apply GroupPMF.ext
  intro z
  change (P.conv Q).pmf (-z) = _
  rw [conv_pmf_eq,conv_pmf_eq,← (Equiv.neg G).tsum_eq]
  apply tsum_congr
  intro x
  simp [reflect,sub_eq_add_neg,add_comm]

def common (d : Weight) (B A : GroupPMF G) :=
  mix (single d) (B.conv B) (B.conv (mix half A (reflect A)))

theorem difference_mix (d : Weight) {B : GroupPMF G} (A : GroupPMF G)
    (hs : reflect B = B) :
    (mix d B A).conv (reflect (mix d B A)) =
    mix (both d) (common d B A) (A.conv (reflect A)) := by
  unfold common
  rw [reflect_mix,hs,mix_conv,conv_mix,conv_mix,conv_mix,conv_comm A B]
  apply GroupPMF.ext
  intro x
  simp only [mix,single,both,half]
  have h : 0 < 1+d.val := by linarith [d.property.1]
  field_simp
  ring

theorem sum_mix (d : Weight) {B : GroupPMF G} (A : GroupPMF G)
    (hs : reflect B = B) :
    mix half ((mix d B A).conv (mix d B A)) (reflect ((mix d B A).conv (mix d B A))) =
    mix (both d) (common d B A) (mix half (A.conv A) (reflect (A.conv A))) := by
  unfold common
  simp only [reflect_conv,reflect_mix,hs,mix_conv,conv_mix,conv_comm A B,conv_comm (reflect A) B]
  apply GroupPMF.ext
  intro x
  simp only [mix,single,both,half]
  have h : 0 < 1+d.val := by linarith [d.property.1]
  field_simp
  ring

open Lean in
run_cmd do
  for n in #[``reflect_conv, ``common, ``difference_mix, ``sum_mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
