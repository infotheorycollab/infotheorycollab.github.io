import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputWeighted

/-! For every spatial radius strictly between one and two, choose a common parameter disk valid for all run lengths. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding Filter
open scoped Topology

variable {T : ℂ → ℂ} {δ R b : ℝ}

theorem disk_exists (ht : AnalyticAt ℂ T 0) (hz : T 0 = 0) (hr : 1 < R) (hu : R < 2) :
    ∃ δ b, DiskPath T δ R b := by
  let b := (R+2)/4
  have hp : R < 2*b := by unfold b; linarith
  have hc : ContinuousAt (fun z : ℂ => ‖1-z‖*R+‖z‖) 0 := by fun_prop
  have hm : ∀ᶠ z : ℂ in 𝓝 0, ‖1-z‖*R+‖z‖ < 2*b :=
    hc.eventually (gt_mem_nhds (by simpa using hp))
  have hs : ∀ᶠ z : ℂ in 𝓝 0, ‖T z‖ < 1 :=
    ht.continuousAt.norm.eventually (gt_mem_nhds (by simp [hz]))
  obtain ⟨r,hr',he⟩ := Metric.mem_nhds_iff.mp (ht.eventually_analyticAt.and (hs.and hm))
  have hk (z : ℂ) (h : z ∈ region r) := he (show z ∈ Metric.ball (0:ℂ) r by
    simpa using (show ‖z‖ < r from h))
  exact ⟨r,b,hr',hr,by unfold b; linarith,by unfold b; linarith,
    fun z h => (hk z h).1.differentiableAt.differentiableWithinAt,
    fun z h => (hk z h).2.1.le,fun z h => (hk z h).2.2.le⟩

theorem raw_at_zero (a : ℝ) (t : ℂ) : rawC a t 0 0 = 0 := by
  simp [rawC,rawCTerm]

theorem DiskPath.shrink (a : ℝ) (h : DiskPath T δ R b) : ∃ r, SafePath a T r R b := by
  have hc := ((h.raw_diff a 0).differentiableAt (show region δ ∈ 𝓝 0 from
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using h.rad))).continuousAt.norm
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), ‖rawC a (T z) z 0‖ < 1/2 :=
    hc.eventually (gt_mem_nhds (by norm_num [raw_at_zero]))
  have hm : ∀ᶠ z in 𝓝 (0:ℂ), ‖rawC a (T z) z 0‖ * size a b < 1/4 :=
    (hc.mul continuousAt_const).eventually (gt_mem_nhds (by norm_num [raw_at_zero]))
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hs.and hm)
  have hk (z : ℂ) (hz : z ∈ region (min r δ)) := he (show z ∈ Metric.ball (0:ℂ) r by
    simpa using (lt_min_iff.mp (show ‖z‖ < min r δ from hz)).1)
  have hu : region (min r δ) ⊆ region δ :=
    fun _ hz => (lt_min_iff.mp (show _ < min r δ from hz)).2
  exact ⟨min r δ,⟨lt_min hr h.rad,h.lower,h.pos,h.upper,h.analytic.mono hu,
    fun z hz => h.small z (hu hz),fun z hz => h.target z (hu hz)⟩,
    fun z hz => (hk z hz).1.le,fun z hz => (hk z hz).2.le⟩

open Lean in
run_cmd do
  for nm in #[``disk_exists,``raw_at_zero,``DiskPath.shrink] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
