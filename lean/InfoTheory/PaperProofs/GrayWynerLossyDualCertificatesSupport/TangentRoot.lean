import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Tangency
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Topology
namespace Binary

variable {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
include hp

theorem tangent_limit : Tendsto (tangent p) (𝓝[>] 0) atBot := by
  let a := fun x => slope (mix p x)*(1-2*p) - log (1-x)
  have h₀ : mix p 0 ≠ 0 := by simpa [mix] using hp.1.ne'
  have h₁ : 1-mix p 0 ≠ 0 := by simp [mix]; linarith [hp.2]
  have ha : ContinuousAt a 0 := by
    unfold a slope
    have hm : ContinuousAt (mix p) 0 := by unfold mix; fun_prop
    exact ((((continuousAt_const.sub hm).log h₁).sub (hm.log h₀)).mul continuousAt_const).sub
      (((continuousAt_const (y := (1:ℝ))).sub (continuousAt_id' (0:ℝ))).log (by norm_num))
  have hd : Tendsto (dg p) (𝓝[>] 0) atBot := by
    apply (ha.continuousWithinAt.tendsto.add_atBot tendsto_log_nhdsGT_zero).congr'
    filter_upwards with x
    unfold a dg slope
    ring
  have hs : Tendsto (fun x : ℝ => p-x) (𝓝[>] 0) (𝓝 p) := by
    have hc : ContinuousWithinAt (fun x : ℝ => p-x) (Ioi 0) 0 := by fun_prop
    simpa using hc.tendsto
  have hg : Continuous (g p) := by unfold g mix; fun_prop
  exact (hs.pos_mul_atBot hp.1 hd).atBot_add hg.continuousWithinAt.tendsto

theorem tangent_end : 0 < tangent p p := by
  have hh : p < mix p p := lt_add_of_pos_right _ (mul_pos (by linarith [hp.2]) hp.1)
  have hk : mix p p ≤ 2⁻¹ := by unfold mix; nlinarith [sq_nonneg (p-1/2)]
  simpa [tangent,g] using sub_pos.mpr (binEntropy_strictMonoOn
    ⟨hp.1.le,hh.le.trans hk⟩ ⟨hp.1.le.trans hh.le,hk⟩ hh)

theorem root : ∃! x, x ∈ Ioo 0 p ∧ tangent p x = 0 := by
  obtain ⟨a,ha,ht⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 p from Ioo_mem_nhdsGT hp.1).and
    ((tangent_limit hp).eventually (eventually_lt_atBot 0))).exists
  have hu : Icc a p ⊆ Ioc 0 p := fun _ hx => ⟨ha.1.trans_le hx.1,hx.2⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo ha.2.le ((tangent_cont hp).mono hu)
    (show (0:ℝ) ∈ Ioo (tangent p a) (tangent p p) from ⟨ht,tangent_end hp⟩)
  have h : x ∈ Ioo 0 p := ⟨ha.1.trans hx.1,hx.2⟩
  exact ⟨x,⟨h,he⟩,fun _ hy => (increasing hp).injOn hy.1 h (hy.2.trans he.symm)⟩

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.tangent_limit, ``Binary.tangent_end, ``Binary.root] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
