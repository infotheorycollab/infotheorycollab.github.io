import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalSplit
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalBalance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


lemma balanced_symm (m w : ℝ) : balanced m w = balanced (1-m) w := by
  rw [balanced_eq,balanced_eq,sub_sub_cancel,Known.binaryEntropy_symm m]
  ring

lemma optimize {u z r v a d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (he : u+v+z+r=1)
    (hw : (z+r)/2 ≤ d) (hm : a ≤ v+(z+r)/2) (hm' : a ≤ u+(z+r)/2)
    (hq : d < a*(1-a)) :
    balanced a d ≤ info u z r v := by
  let w := (z+r)/2
  let m := v+w
  let b := min m (1-m)
  have h0 : 0 ≤ w := by unfold w; positivity
  have h1 : a ≤ b := le_min hm (by unfold m w;linarith)
  have h2 : b ≤ 1/2 := by
    unfold b
    rcases le_total m (1-m) with h|h
    · rw [min_eq_left h];linarith
    · rw [min_eq_right h];linarith
  have hb : b*(1-b) = m*(1-m) := by
    unfold b
    rcases le_total m (1-m) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h, sub_sub_cancel,mul_comm]
  have hp : a*(1-a) ≤ m*(1-m) := by
    rw [← hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1-b-a by linarith)]
  have hk : 1-m-w = u := by unfold m w;linarith
  have hk' : m-w = v := by unfold m; ring
  have hq' : w^2 < u*v := by
    rw [← hk,← hk']
    change w ≤ d at hw
    nlinarith
  have hs : balanced b w = balanced m w := by
    unfold b
    rcases le_total m (1-m) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h, ← balanced_symm m]
  refine (spread h0 hw (h1.trans h2) hq).trans ((marginal h1 h2 h0 (hw.trans_lt hq)).trans ?_)
  rw [hs, balanced, hk, hk']
  exact split_min (by nlinarith) (by nlinarith) he hz hr hq'.le

open Lean in
run_cmd do
  for n in #[``balanced_symm, ``optimize] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
