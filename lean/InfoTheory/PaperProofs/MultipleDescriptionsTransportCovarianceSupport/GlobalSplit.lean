import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalCells
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


lemma split_right {u v w z : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u+v+2*w=1)
    (hq : w^2 ≤ u*v) (hz : w ≤ z) (hz' : z ≤ 2*w) :
    info u w w v ≤ info u z (2*w-z) v := by
  let f := fun t => info u t (2*w-t) v
  suffices f w ≤ f z by simpa [f,show 2*w-w=w by ring] using this
  apply increasing hz
  · have h := mass_cont
    unfold f info binaryEntropy
    fun_prop
  intro x hx
  let r := 2*w-x
  have hr : 0 < r := by unfold r; linarith [hx.2]
  have hp : 0 < x := by linarith [hx.1]
  have ha : 1-(v+x)=u+r := by unfold r; linarith
  have hb : 1-(v+r)=u+x := by unfold r; linarith
  have dx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
  have dr := dx.const_sub (2*w)
  have dz := (bin_der (dx.const_add v) (show 0 < v+x by positivity) (by linarith)).add
    (bin_der (dr.const_add v) (show 0 < v+r by positivity) (show v+r<1 by linarith))
  refine ⟨_,dz.sub ((((hasDerivAt_const x (negPLogP u)).add (mass_der dx hp)).add
    (mass_der dr hr)).add_const (negPLogP v)), ?_⟩
  have km : r*x ≤ w^2 := by unfold r; nlinarith [sq_nonneg (x-w)]
  have kg : r*(u+x)*(v+x) ≤ x*(u+r)*(v+r) := by
    have h := mul_nonneg (show 0 ≤ x-r by unfold r;linarith [hx.1]) (sub_nonneg.mpr (km.trans hq))
    linarith only [h]
  have kl := Real.log_le_log (by positivity) kg
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at kl
  simp only [← show r = 2*w-x from rfl]
  rw [ha,hb]
  field_simp [Real.log_pos (by norm_num : (1:ℝ)<2)]
  linarith

lemma split_min {u v z r : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u+v+z+r=1)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (hq : ((z+r)/2)^2 ≤ u*v) :
    info u ((z+r)/2) ((z+r)/2) v ≤ info u z r v := by
  rcases le_total r z with h|h
  · simpa only [show 2*((z+r)/2)-z=r by ring] using
      split_right (z := z) hu hv (by linarith) hq (by linarith) (by linarith)
  have hs : info u z r v = info u r z v := by unfold info;ring
  rw [hs]
  simpa only [show 2*((z+r)/2)-r=z by ring] using
    split_right (z := r) hu hv (by linarith) hq (by linarith) (by linarith)

open Lean in
run_cmd do
  for n in #[``split_right, ``split_min] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
