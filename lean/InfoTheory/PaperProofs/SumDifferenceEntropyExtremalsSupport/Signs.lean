import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.MixEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]


def reflect (P : GroupPMF G) : GroupPMF G where
  pmf x := P.pmf (-x)
  nonneg _ := P.nonneg _
  summable := (Equiv.neg G).summable_iff.mpr P.summable
  tsum_one := ((Equiv.neg G).tsum_eq P.pmf).trans P.tsum_one

theorem reflect_finite {P : GroupPMF G} (h : P.HasFiniteEntropy) :
    (reflect P).HasFiniteEntropy :=
  (Equiv.neg G).summable_iff.mpr (show Summable (fun x => entTerm (P.pmf x)) from h)

theorem reflect_entropy (P : GroupPMF G) : (reflect P).entropy = P.entropy :=
  (Equiv.neg G).tsum_eq (fun x => entTerm (P.pmf x))

theorem mix_conv (t : Weight) (P Q R : GroupPMF G) :
    (mix t P Q).conv R = mix t (P.conv R) (Q.conv R) := by
  apply GroupPMF.ext
  intro z
  have s (A : GroupPMF G) : Summable (fun x => A.pmf x * R.pmf (z-x)) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (A.nonneg _) (R.nonneg _))
      (fun x => mul_le_of_le_one_right (A.nonneg _) (R.le_one _)) A.summable
  simp only [mix,conv_pmf_eq,add_mul,mul_assoc]
  rw [((s P).mul_left _).tsum_add ((s Q).mul_left _),tsum_mul_left,tsum_mul_left]

theorem conv_mix (t : Weight) (P Q R : GroupPMF G) :
    R.conv (mix t P Q) = mix t (R.conv P) (R.conv Q) := by
  rw [conv_comm,mix_conv,conv_comm P,conv_comm Q]

open Lean in
run_cmd do
  for n in #[``reflect, ``reflect_finite, ``reflect_entropy, ``mix_conv, ``conv_mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
