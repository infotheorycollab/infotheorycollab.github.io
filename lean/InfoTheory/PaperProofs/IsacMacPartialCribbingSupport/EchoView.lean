import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SingleTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational Bridge
namespace Xor

/-- For a public input bit the conditional input entropy and the
receiver gain both vanish. A single deterministic row represents
these two numbers for every public realization. -/
def echoView (s : Split fair) (d : Fin s.n → Bool → Pair) : SingleView where
  coarse := ⟨1,ProbDist.uniform,fun _ => iidDist fair 1⟩
  j := 1
  k := 1
  u := ProbDist.uniform
  law := fun _ => diracDist (false,0)
  l := 1
  w := ProbDist.uniform
  s := fun _ => s
  d := fun _ => d
  cost := 0
  pos := le_rfl

theorem fixed_row :
    shannonEntropy (diracDist (false,(0 : Fin 1))).fst = 0 ∧
    mutualInfo (diracDist (false,(0 : Fin 1))) = 0 := by
  simp only [mutualInfo,shannonEntropy,ProbDist.fst,ProbDist.snd,diracDist,
    Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_one]
  norm_num [negPLogP,log2]

theorem echo_single (s t : Split fair) (d : Fin s.n → Bool → Pair)
    (e : Fin t.n → Bool → Pair) : (echoTests s t d e).single := by
  refine ⟨echoView s d,echoView t e,?_⟩
  have hf := fair_project Prod.fst (.inl rfl)
  have hg := fair_project Prod.snd (.inr (.inl rfl))
  simp! only [echoTests,SingleView.crib,SingleView.own,SingleView.loss,SingleView.fine,
    WordLaw.bits,activeRisk,commonDebit,echoView,shannonEntropy_iidDist,
    leftRoom,rightRoom,hf,hg,shannonEntropy_prod,fair_entropy,fixed_row.1,fixed_row.2,
    ← sum_mul,ProbDist.sum_one]
  norm_num
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.echoView, ``Xor.fixed_row, ``Xor.echo_single] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
