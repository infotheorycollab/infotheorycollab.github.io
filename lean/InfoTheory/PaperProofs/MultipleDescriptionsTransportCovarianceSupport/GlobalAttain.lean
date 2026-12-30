import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.OrLaw
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.EgCurve
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.ZbCurveShape
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


open Structure Parametric

lemma half_rate (d : ℝ) : ZbCurve.rate (1/2) d = 1 + EgCurve.psi d := by
  rw [ZbCurve.rate,Known.binaryEntropy_half,EgCurve.psi,show 1-(1:ℝ)/2=1/2 by norm_num]
  ring

lemma achieve_half {d : ℝ} (hd : 0 ≤ d) (eg : Bool) :
    sym (EgCurve.curve d) 0 (min d threshold) ∈ raw dHam fair eg := by
  rw [EgCurve.curve,← half_rate]
  exact or_achieve (by linarith [min_le_right d threshold, EgCurve.threshold_lt])
    le_rfl (EgCurve.clipped hd).1 eg (fun _ => rfl)

lemma achieve_zb {d : ℝ} (hd : 0 ≤ d) :
    sym (ZbCurve.curve d) 0 (min d threshold) ∈ raw dHam fair false := by
  rcases lt_or_ge d threshold with h|h
  · rcases hd.eq_or_lt with e|hp
    · subst d
      rw [ZbCurve.curve_zero]
      have k := achieve_half (d := 0) le_rfl false
      rw [min_eq_left h.le]
      rwa [EgCurve.curve,min_eq_left h.le,EgCurve.psi_zero,show (1:ℝ)+1=2 by norm_num] at k
    obtain ⟨t,ht,rfl⟩ := ZbCurve.D_surj (show d ∈ Ioo 0 threshold from ⟨hp,h⟩)
    rw [ZbCurve.curve_D ht,min_eq_left h.le]
    exact or_achieve (ZbCurve.bounds ht).1.le (ZbCurve.bounds ht).2.le hp.le false (by simp)
  have e : ZbCurve.curve d = EgCurve.curve d := by
    rw [ZbCurve.curve_high h, EgCurve.curve,min_eq_right h, EgCurve.psi_end,add_zero]
  rw [e]
  exact achieve_half hd false

def candidates (eg : Bool) (d : ℝ) : Set ℝ :=
  {r | ∃ u v a b, caps u v 0 a b ∈ raw dHam fair eg ∧ (a+b)/2 ≤ d ∧ r = u+v}

lemma attained {eg : Bool} {s d : ℝ}
    (h : sym s 0 (min d threshold) ∈ raw dHam fair eg) : s ∈ candidates eg d :=
  ⟨s/2,s/2,min d threshold,min d threshold,h,by linarith [min_le_left d threshold],by ring⟩

open Lean in
run_cmd do
  for n in #[``half_rate, ``achieve_half, ``achieve_zb, ``candidates, ``attained] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
