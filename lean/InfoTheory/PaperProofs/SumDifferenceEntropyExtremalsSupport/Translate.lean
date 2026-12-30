import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def shift (a : G) (P : GroupPMF G) : GroupPMF G where
  pmf x := P.pmf (x+a)
  nonneg x := P.nonneg _
  summable := (Equiv.addRight a).summable_iff.mpr P.summable
  tsum_one := ((Equiv.addRight a).tsum_eq P.pmf).trans P.tsum_one

theorem shift_entropy (a : G) (P : GroupPMF G) : (shift a P).entropy = P.entropy :=
  (Equiv.addRight a).tsum_eq (fun x => entTerm (P.pmf x))

theorem shift_finite (a : G) {P : GroupPMF G} (hp : P.HasFiniteEntropy) :
    (shift a P).HasFiniteEntropy :=
  (Equiv.addRight a).summable_iff.mpr (show Summable (fun x => entTerm (P.pmf x)) from hp)

theorem shift_conv (a b : G) (P Q : GroupPMF G) :
    (shift a P).conv (shift b Q) = shift (a+b) (P.conv Q) := by
  apply GroupPMF.ext
  intro z
  change _ = (P.conv Q).pmf (z+(a+b))
  rw [conv_pmf_eq,conv_pmf_eq,← (Equiv.addRight a).tsum_eq (fun x => P.pmf x *
    Q.pmf (z+(a+b)-x))]
  apply tsum_congr
  intro x
  change P.pmf (x+a) * Q.pmf (z-x+b) = P.pmf (x+a) * Q.pmf (z+(a+b)-(x+a))
  rw [show z+(a+b)-(x+a) = z-x+b by abel]

theorem reflect_shift (a : G) (P : GroupPMF G) :
    reflect (shift a P) = shift (-a) (reflect P) := by
  apply GroupPMF.ext
  intro z
  simp [shift,reflect,add_comm]

theorem shift_ratio (a : G) (P : GroupPMF G) : rho (shift a P) = rho P := by
  unfold rho plus minus
  rw [reflect_shift,shift_conv,shift_conv,shift_entropy,shift_entropy,shift_entropy]

open Lean in
run_cmd do
  for n in #[``shift, ``shift_entropy, ``shift_finite, ``shift_conv, ``reflect_shift, ``shift_ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
