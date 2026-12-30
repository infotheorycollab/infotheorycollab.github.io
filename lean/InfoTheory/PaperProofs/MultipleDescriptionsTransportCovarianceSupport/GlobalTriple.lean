import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalOptimize
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Single
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


lemma bool_entropy (P : ProbDist Bool) :
    shannonEntropy P = binaryEntropy (P.pmf true) := by
  have h := P.sum_one
  rw [Fintype.sum_bool] at h
  rw [shannonEntropy,Fintype.sum_bool,binaryEntropy,show P.pmf false = 1-P.pmf true by linarith]

lemma pair_info (P : ProbDist (Bool × Bool)) :
    mutualInfo P = info (P.pmf (false,false)) (P.pmf (false,true))
      (P.pmf (true,false)) (P.pmf (true,true)) := by
  rw [mutualInfo,bool_entropy,bool_entropy,shannonEntropy]
  simp only [ProbDist.fst,ProbDist.snd,Fintype.sum_prod_type,Fintype.sum_bool,info]
  ring

def bias (P : ProbDist Triple) := min (P.fst.pmf true) (P.fst.pmf false)

lemma bias_le (P : ProbDist Triple) : bias P ≤ 1/2 := by
  have h := P.fst.sum_one
  rw [Fintype.sum_bool] at h
  unfold bias
  by_cases he : P.fst.pmf true ≤ 1/2
  · exact (min_le_left ..).trans he
  exact (min_le_right ..).trans (by linarith)

lemma bias_entropy (P : ProbDist Triple) : shannonEntropy P.fst = binaryEntropy (bias P) := by
  rw [bool_entropy,bias]
  have h := P.fst.sum_one
  rw [Fintype.sum_bool] at h
  rcases le_total (P.fst.pmf true) (P.fst.pmf false) with k|k
  · rw [min_eq_left k]
  rw [min_eq_right k,Known.binaryEntropy_symm,show 1-P.fst.pmf true = P.fst.pmf false by linarith]

lemma cost_range (P : ProbDist Triple) : cost P / 2 ∈ Icc (0:ℝ) 1 := by
  have h := P.sum_one
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at h
  unfold cost
  constructor <;> linarith [P.nonneg (false,false,false),P.nonneg (false,false,true),
    P.nonneg (false,true,false),P.nonneg (false,true,true),P.nonneg (true,false,false),
    P.nonneg (true,false,true),P.nonneg (true,true,false),P.nonneg (true,true,true)]

theorem lower (P : ProbDist Triple) {d : ℝ} (hd : cost P / 2 ≤ d)
    (hq : d < (bias P-d)*(1-(bias P-d))) :
    balanced (bias P-d) d ≤ mutualInfo P.snd := by
  rw [pair_info]
  have hs := P.snd.sum_one
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at hs
  apply optimize (P.snd.nonneg _) (P.snd.nonneg _) (P.snd.nonneg _) (P.snd.nonneg _)
    (by linarith) _ _ _ hq
  all_goals
    have ht := min_le_left (P.fst.pmf true) (P.fst.pmf false)
    have hf := min_le_right (P.fst.pmf true) (P.fst.pmf false)
    change bias P ≤ _ at ht hf
    simp only [cost,ProbDist.snd,ProbDist.fst,Fintype.sum_prod_type,Fintype.sum_bool] at hd ht hf ⊢
    linarith only [hd,ht,hf,P.nonneg (true,false,false),P.nonneg (false,true,true),
      P.nonneg (true,false,true),P.nonneg (true,true,false),
      P.nonneg (false,false,true),P.nonneg (false,true,false)]

open Lean in
run_cmd do
  for n in #[``bool_entropy, ``pair_info, ``bias, ``bias_le, ``bias_entropy, ``cost_range, ``lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
