import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Activation
import InfoTheory.Bridge.ChannelCoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge Known.Operational
namespace Xor

def posteriorChannel (s : Split fair) : DMC (Fin s.n) Bool where
  trans j := (s.row j).pmf
  nonneg j := (s.row j).nonneg
  sum_one j := (s.row j).sum_one

def description (s : Split fair) := (posteriorChannel s).joint s.w

theorem description_law (s : Split fair) (a : Bool) (j : Fin s.n) :
    (description s).pmf (j,a) = fair.pmf a * (s.kernel a).pmf j :=
  (s.bayes a j).symm

theorem description_info (s : Split fair) :
    mutualInfo (description s) =
      1 - ∑ j, s.w.pmf j * shannonEntropy (s.row j) := by
  have hf : (description s).fst = s.w := by
    apply probDist_eq_of_pmf
    intro j
    change ∑ a, s.w.pmf j * (s.row j).pmf a = _
    rw [← mul_sum,(s.row j).sum_one,mul_one]
  have hs : (description s).snd = fair := by
    apply probDist_eq_of_pmf
    exact s.mean
  rw [mutualInfo,hf,hs,fair_entropy,description,dmc_joint_shannonEntropy]
  change shannonEntropy s.w + 1 - (shannonEntropy s.w +
    ∑ j, s.w.pmf j * shannonEntropy (s.row j)) = _
  ring

variable {I : Type} [Fintype I] (w : ProbDist I) (s : I → Split fair)

def commonDebit := ∑ i, w.pmf i * mutualInfo (description (s i))

theorem debit_eq : commonDebit w s = 1 - remainder w s := by
  simp only [commonDebit,description_info,mul_sub,mul_one,sum_sub_distrib,w.sum_one,remainder]

/-- In one use the outgoing physical input is the strategy itself.
Subtract its entropy in the cribbing term and bound the positive
receiver information by the same entropy. -/
theorem one_debit_bound (d : ∀ i, Fin (s i).n → Bool → Pair)
    {r D coarse strategy receiver privateCost : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hc : coarse ≤ 1) (hm : receiver ≤ strategy) (hp : 0 ≤ privateCost)
    (hu : r ≤ coarse - strategy - commonDebit w s + receiver - privateCost)
    (hv : activeRisk w s d ≤ D) : localBound r D := by
  apply active_bound w s d hr hd _ hv
  rw [debit_eq] at hu
  linarith only [hu,hc,hm,hp]
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.posteriorChannel, ``Xor.description, ``Xor.description_law, ``Xor.description_info, ``Xor.commonDebit, ``Xor.debit_eq, ``Xor.one_debit_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
