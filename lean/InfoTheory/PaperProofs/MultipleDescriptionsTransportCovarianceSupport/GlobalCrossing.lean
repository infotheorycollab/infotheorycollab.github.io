import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalCells
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.ZbCurveMinimum
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.EgCurveBase
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


open Parametric ZbCurve

lemma half_pos {d : ℝ} (hd : 0 ≤ d) (hd' : d < threshold) :
    d < (1/2-d)*(1-(1/2-d)) := by
  nlinarith [EgCurve.threshold_sq, mul_nonneg (sub_nonneg.mpr hd'.le)
    (add_nonneg EgCurve.threshold_pos.le hd)]

lemma entropy_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    binaryEntropy a ≤ binaryEntropy b := by
  rw [Known.binaryEntropy_eq_binEntropy ha (by linarith),
    Known.binaryEntropy_eq_binEntropy (ha.trans hab) (by linarith)]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ha,by linarith⟩ ⟨ha.trans hab,by linarith⟩ hab

lemma cross {a d : ℝ} (hd : 0 ≤ d) (hd' : d < threshold) (ha : a ≤ 1/2)
    (hq : (a-d)*(1-(a-d)) ≤ d) :
    ∃ b ∈ Icc (2*d) (1/2), a ≤ b ∧ (b-d)*(1-(b-d)) = d := by
  let f := fun x : ℝ => (x-d)*(1-(x-d))
  have h : max a (2*d) ≤ 1/2 := max_le ha (by linarith [EgCurve.threshold_lt])
  have h1 : f (max a (2*d)) ≤ d := by
    rcases le_total a (2*d) with k|k
    · rw [max_eq_right k]
      unfold f
      nlinarith [sq_nonneg d]
    rw [max_eq_left k]
    exact hq
  obtain ⟨b,⟨hl,hr⟩,he⟩ := intermediate_value_Icc h
    (show ContinuousOn f (Icc (max a (2*d)) (1/2)) by unfold f;fun_prop)
    (show d ∈ Icc _ _ from ⟨h1,(half_pos hd hd').le⟩)
  exact ⟨b,⟨(le_max_right ..).trans hl,hr⟩,(le_max_left ..).trans hl,he⟩

lemma rate_eq (x d : ℝ) : rate x d = 2 - binaryEntropy x + balanced (x-d) d := by
  rw [rate, balanced_eq,show 1-(x-d)-d=1-x by ring,show x-d-d=x-2*d by ring]
  ring

lemma bal_product {m : ℝ} (h : 0 ≤ m) (h' : m ≤ 1) : balanced m (m*(1-m)) = 0 := by
  have k := sub_nonneg.mpr h'
  rw [balanced_eq,show 1-m-m*(1-m)=(1-m)*(1-m) by ring,show m-m*(1-m)=m*m by ring,
    Bridge.negPLogP_mul k k,Bridge.negPLogP_mul h k,Bridge.negPLogP_mul h h,binaryEntropy]
  ring

theorem product_lower {a d : ℝ} (hd : 0 < d) (hd' : d < threshold)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hq : (a-d)*(1-(a-d)) ≤ d) :
    curve d ≤ 2 - binaryEntropy a := by
  obtain ⟨b,hb,h,e⟩ := cross hd.le hd' ha' hq
  have hm := bal_product (m := b-d) (by linarith [hb.1]) (by linarith [hb.2])
  rw [e] at hm
  obtain ⟨t,ht,rfl⟩ := D_surj (show d ∈ Ioo 0 threshold from ⟨hd,hd'⟩)
  rw [curve_D ht]
  refine (minimum ht hb).trans ?_
  rw [rate_eq,hm,add_zero]
  exact sub_le_sub_left (entropy_mono ha h hb.2) _

open Lean in
run_cmd do
  for n in #[``half_pos, ``entropy_mono, ``cross, ``rate_eq, ``bal_product, ``product_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
