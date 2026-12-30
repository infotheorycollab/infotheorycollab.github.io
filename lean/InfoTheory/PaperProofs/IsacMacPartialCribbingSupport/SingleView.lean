import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OneDebit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ProjectedLaw
import InfoTheory.Known.Entropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Xor
/-- One direction of a single-use strategy. The two public indices
enumerate F₀ and W₀, respectively. The receiver law jointly records
the input bit and all side information in the first branch. -/
structure SingleView where
  coarse : WordLaw 1
  j : ℕ
  k : ℕ
  u : ProbDist (Fin j)
  law : Fin j → ProbDist (Bool × Fin k)
  l : ℕ
  w : ProbDist (Fin l)
  s : Fin l → Split fair
  d : ∀ i, Fin (s i).n → Bool → Pair
  cost : ℝ
  pos : 0 ≤ cost

namespace SingleView
variable (V : SingleView)

def fine := ∑ i, V.u.pmf i * shannonEntropy (V.law i).fst
def crib := V.coarse.bits - V.fine - commonDebit V.w V.s
def own := (∑ i, V.u.pmf i * mutualInfo (V.law i)) - V.cost
def loss := activeRisk V.w V.s V.d

theorem bound {r D : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ D)
    (h : r ≤ V.crib + V.own) (hl : V.loss ≤ D) : localBound r D := by
  have hc : V.coarse.bits ≤ 1 := by simpa using V.coarse.bound
  have hm : (∑ i, V.u.pmf i * mutualInfo (V.law i)) ≤ V.fine :=
    sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Known.mutualInfo_le_entropy_fst _) (V.u.nonneg _)
  apply one_debit_bound V.w V.s V.d hr hd hc hm V.pos _ hl
  unfold crib own at h
  linarith only [h]
end SingleView
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.SingleView.fine, ``Xor.SingleView.crib, ``Xor.SingleView.own, ``Xor.SingleView.loss, ``Xor.SingleView.bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
