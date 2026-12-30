import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalTriple
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalCrossing
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.EgCurve
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


open Parametric

lemma bias_half (P : ProbDist Triple) (h : P.fst.pmf true = 1/2) : bias P = 1/2 := by
  have k := P.fst.sum_one
  rw [Fintype.sum_bool] at k
  rw [bias,h,show P.fst.pmf false = 1/2 by linarith,min_self]

lemma eg_balanced (d : ℝ) : EgCurve.psi d = balanced (1/2-d) d := by
  rw [balanced_eq,show 1-(1/2-d)-d=1/2 by ring,show 1/2-d-d=1/2-2*d by ring]
  rfl

lemma fair_lower (P : ProbDist Triple) (h : P.fst.pmf true = 1/2) :
    EgCurve.psi (min (cost P/2) threshold) ≤ mutualInfo P.snd := by
  rcases lt_or_ge (cost P/2) threshold with hd|hd
  · rw [min_eq_left hd.le,eg_balanced,← bias_half P h]
    apply lower P le_rfl
    rw [bias_half P h]
    exact half_pos (cost_range P).1 hd
  rw [min_eq_right hd,EgCurve.psi_end]
  exact Bridge.mutualInfo_nonneg _

lemma balanced_zero (m : ℝ) : balanced m 0 = binaryEntropy m := by
  have h : negPLogP 0 = 0 := by simp [negPLogP]
  rw [balanced_eq,sub_zero,sub_zero,h,binaryEntropy]
  ring

open ZbCurve in
theorem zb_lower (P : ProbDist Triple) {d : ℝ} (hd : cost P / 2 ≤ d) :
    curve d ≤ 2 - binaryEntropy (bias P) + mutualInfo P.snd := by
  have h0 := (cost_range P).1.trans hd
  have ha : 0 ≤ bias P := le_min (P.fst.nonneg _) (P.fst.nonneg _)
  have hb := bias_le P
  have hI := Bridge.mutualInfo_nonneg P.snd
  rcases lt_or_ge d threshold with ht|ht
  · rcases h0.eq_or_lt with e|hp
    · subst d
      rw [curve_zero]
      rcases ha.eq_or_lt with he|he
      · rw [← he,show binaryEntropy 0 = 0 by norm_num [binaryEntropy,negPLogP,log2]]
        linarith
      have k := lower P hd (by rw [sub_zero]; exact mul_pos he (by linarith))
      rw [sub_zero,balanced_zero] at k
      linarith
    rcases lt_or_ge d ((bias P-d)*(1-(bias P-d))) with hq|hq
    · have hx : 2*d ≤ bias P := by nlinarith [sq_nonneg (bias P-d)]
      obtain ⟨t,ht',rfl⟩ := D_surj (show d ∈ Ioo 0 threshold from ⟨hp,ht⟩)
      rw [curve_D ht']
      refine (minimum ht' ⟨hx,hb⟩).trans ?_
      rw [rate_eq]
      exact add_le_add_right (lower P hd hq) _
    exact (product_lower hp ht ha hb hq).trans (le_add_of_nonneg_right hI)
  rw [curve_high ht]
  linarith [Known.binaryEntropy_le_one ha (show bias P ≤ 1 by linarith)]

open Lean in
run_cmd do
  for n in #[``bias_half, ``eg_balanced, ``fair_lower, ``balanced_zero, ``zb_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
