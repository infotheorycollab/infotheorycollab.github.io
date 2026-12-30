import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OneDebit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.InnerTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Xor
/-- The subfamily with independent fair public inputs Uⱼ = Xⱼ,
constant private auxiliaries and a state description at each encoder.
Given the public inputs there is no residual input information.
Given additionally the CSI output, each echo is deterministic. -/
def echoTests (s t : Split fair) (d : Fin s.n → Bool → Pair)
    (e : Fin t.n → Bool → Pair) : Tests where
  crib₁ := leftRoom (fair.prod fair) - mutualInfo (description s)
  crib₂ := rightRoom (fair.prod fair) - mutualInfo (description t)
  own₁ := 0
  own₂ := 0
  both := 0
  outputRoom := shannonEntropy ((fair.prod fair).map output)
  loss₁ := ∑ j, t.w.pmf j * risk fair (t.row j) andLoss (e j)
  loss₂ := ∑ j, s.w.pmf j * risk fair (s.row j) andLoss (d j)

def exposeBit : Split fair where
  n := 2
  w := ProbDist.uniform
  row := ![coin lo,coin hi]
  mean := by
    intro x
    cases x <;> norm_num [Fin.sum_univ_two,ProbDist.uniform,coin,lo,hi,fair,ProbDist.bernoulli]

def readBit : Fin exposeBit.n → Bool → Pair := ![fun b => (b,false),fun b => (b,true)]

theorem exposed_info : mutualInfo (description exposeBit) = 1 := by
  rw [description_info]
  rw [sub_eq_self]
  apply Finset.sum_eq_zero
  intro j _
  change Fin 2 at j
  fin_cases j <;> unfold exposeBit <;>
    norm_num [Fin.sum_univ_two,shannonEntropy,negPLogP,log2,coin,lo,hi,
    ProbDist.bernoulli,Fintype.sum_bool]

theorem exposed_loss :
    (∑ j, exposeBit.w.pmf j * risk fair (exposeBit.row j) andLoss (readBit j)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  change Fin 2 at j
  fin_cases j <;> unfold readBit exposeBit <;>
    norm_num [Fin.sum_univ_two,risk,Fintype.sum_bool,coin,lo,hi,
    ProbDist.bernoulli,andLoss]

theorem echo_origin :
    (echoTests exposeBit exposeBit readBit readBit).admits (0,0,0,0) := by
  have hf := fair_project Prod.fst (.inl rfl)
  have hg := fair_project Prod.snd (.inr (.inl rfl))
  have hu := fair_project output (.inr (.inr rfl))
  norm_num [Tests.admits,echoTests,exposed_loss,exposed_info,leftRoom,rightRoom,
    hf,hg,hu,Bridge.shannonEntropy_prod,fair_entropy,total]
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.echoTests, ``Xor.exposeBit, ``Xor.readBit, ``Xor.exposed_info, ``Xor.exposed_loss, ``Xor.echo_origin] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
