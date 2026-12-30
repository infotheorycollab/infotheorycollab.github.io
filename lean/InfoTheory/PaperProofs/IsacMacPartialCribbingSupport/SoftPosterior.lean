import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LogMean
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SideEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge Known.Operational
open scoped Classical
namespace Strategy
variable {K O X : Type} [Fintype K] [Fintype O] [Fintype X] [Nonempty K]

def guess (P : ProbDist (K × O)) (y : O) : ProbDist K :=
  if h : 0 < P.snd.pmf y then
    { pmf := fun k => P.pmf (k,y)/P.snd.pmf y
      nonneg := fun k => div_nonneg (P.nonneg _) h.le
      sum_one := by
        rw [← sum_div]
        exact div_self h.ne' }
  else ProbDist.uniform

theorem guess_pos (P : ProbDist (K × O)) (v : K × O) (h : 0 < P.pmf v) :
    0 < (guess P v.2).pmf v.1 := by
  have hy := h.trans_le (side_lower P Prod.snd v)
  rw [map_snd_eq_snd] at hy
  rw [guess,dif_pos hy]
  exact div_pos h hy

theorem guess_identity (P : ProbDist (K × O)) :
    mutualInfo P = shannonEntropy P.fst -
      ∑ v, P.pmf v * (-log2 ((guess P v.2).pmf v.1)) := by
  have e : (∑ v, P.pmf v * (-log2 ((guess P v.2).pmf v.1))) =
      ∑ v, (P.pmf v * log2 (P.snd.pmf v.2) - P.pmf v * log2 (P.pmf v)) := by
    refine sum_congr rfl fun v _ => ?_
    rcases (P.nonneg v).eq_or_lt with hv|hv
    · simp [← hv]
    have hy := hv.trans_le (side_lower P Prod.snd v)
    rw [map_snd_eq_snd] at hy
    rw [guess,dif_pos hy]
    dsimp only
    simp only [Prod.mk.eta,log2,Real.log_div hv.ne' hy.ne']
    ring
  rw [e,sum_sub_distrib,← project_mean P Prod.snd (fun y => log2 (P.snd.pmf y)),
    map_snd_eq_snd,entropy_log,entropy_log,mutualInfo]
  ring

theorem predict_identity (p : ProbDist X) (f : X → K) (v : X → O) :
    let P := p.map fun x => (f x,v x)
    mutualInfo P = shannonEntropy (p.map f) -
      ∑ x, p.pmf x * (-log2 ((guess P (v x)).pmf (f x))) := by
  intro P
  have he : P.fst = p.map f := by
    rw [← map_fst_eq_fst]
    unfold P
    rw [map_comp_eq]
    rfl
  rw [guess_identity,he]
  exact congrArg (shannonEntropy (p.map f) - ·)
    (project_mean p (fun x => (f x,v x)) (fun z => -log2 ((guess P z.2).pmf z.1)))
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.guess, ``Strategy.guess_pos, ``Strategy.guess_identity, ``Strategy.predict_identity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
