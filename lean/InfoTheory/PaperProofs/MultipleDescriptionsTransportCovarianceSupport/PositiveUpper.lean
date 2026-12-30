import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveCoefficient
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalSymmetry

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

open Path

theorem upper (eg : Bool) {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) : Upper eg d := by
  intro ε hε
  have hm : ∀ᶠ v in 𝓝 (0:ℝ), q+v*U eg d ∈ Ioo (0:ℝ) 1 := by
    have hc : Continuous (fun v : ℝ => q+v*U eg d) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      simp only [zero_mul,add_zero];exact ⟨q_pos,by linarith [q_lt]⟩))
  have he : ∀ᶠ v in 𝓝 (0:ℝ), F eg d v < gamma eg*K+ε :=
    (F_cont hd hd' eg).eventually (gt_mem_nhds (by rw [F_zero hd hd']; linarith))
  have hlocal : ∀ᶠ v in 𝓝 (0:ℝ),
      sym (1-binaryEntropy d+(gamma eg*K+ε)*v^2) d (star d-v) ∈ raw dHam Global.fair eg := by
    filter_upwards [hm,he,feasible eg hd hd'] with v hmv hev hv
    obtain ⟨P,hP⟩ := hv
    have h : PathLaw eg d v P := hP
    apply Global.symmetric eg (atom P)
    · intro heq
      rw [x_fair,h.x_eq hd',heq]
      simp [T,weight]
    · rw [center_cost d,h.central,add_zero]
    · rw [side_cost d,h.gain hd hd']
    have ht := slack_eq hd hd' P
    rw [slack,center_cost d,h.central,h.identity hd hd' hmv] at ht
    linarith [mul_le_mul_of_nonneg_right hev.le (sq_nonneg v)]
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hlocal
  exact ⟨δ,hδ,fun v hv => h (by simpa [Real.dist_eq,abs_of_pos hv.1] using hv.2)⟩

open Lean in
run_cmd do
  for n in #[``upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
