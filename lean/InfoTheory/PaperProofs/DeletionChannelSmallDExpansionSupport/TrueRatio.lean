import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ZoomEstimate

/-! The normalized output run coefficients converge uniformly to the affine model on the entire rescaled disk. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology

variable {B : ℝ} {T : ℂ → ℂ}

theorem true_ratio (hp : 0 < B) (ha : AnalyticAt ℂ T 0) (hz : T 0 = 0)
    (hd : HasDerivAt T (B:ℂ) 0) : RatioLimit T B := by
  obtain ⟨a,b,h⟩ := disk_exists ha hz (by norm_num : (1:ℝ) < 3/2) (by norm_num)
  have hu : DifferentiableAt ℂ (emptyRun T) 0 :=
    (h.raw_diff center 0).differentiableAt (show region a ∈ 𝓝 0 from
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using h.rad))
  have hv : emptyRun T 0 = 0 := raw_at_zero _ _
  obtain ⟨M,hm,hM⟩ := linear_bound ha.differentiableAt hz
  obtain ⟨N,hn,hN⟩ := linear_bound hu hv
  have hh : ∀ᶠ z in 𝓝 0, ‖emptyRun T z‖ ≤ 1/2 :=
    hu.continuousAt.norm.eventually (ge_mem_nhds (by norm_num [hv]))
  intro ε he
  have hw : ∀ᶠ δ : ℝ in 𝓝 0, N*δ*capRatio B M ≤ 1/4 ∧ zoomLoss B M N * δ ≤ ε := by
    have hf : ContinuousAt (fun x => N*x*capRatio B M) 0 := by fun_prop
    have hg : ContinuousAt (fun x => zoomLoss B M N * x) 0 := by fun_prop
    exact (hf.eventually (ge_mem_nhds (by norm_num))).and
      (hg.eventually (ge_mem_nhds (by simpa using he)))
  obtain ⟨δ,hδ,hc,hl,hr⟩ := (show ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ N*δ*capRatio B M ≤ 1/4 ∧ zoomLoss B M N * δ ≤ ε ∧ δ ≤ 1/2 by
    filter_upwards [self_mem_nhdsWithin,hw.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with δ hδ hj hk
    exact ⟨hδ,hj.1,hj.2,hk⟩).exists
  filter_upwards [zoom_budget hp hδ,on_zoom hp hM,on_zoom hp hN,on_zoom hp hh,
    on_zoom hp (slope_error hd hδ)] with k hk ht hy hx hs w hW
  exact ((hk w hW).estimate hp hδ.le hr hm.le hn.le (ht w hW) hz (hs w hW)
    (hy w hW) (hx w hW) hc).trans hl

open Lean in
run_cmd do
  for nm in #[``true_ratio] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
