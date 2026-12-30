import Mathlib.Analysis.Complex.OpenMapping
import Lean.Util.CollectAxioms

/-! A holomorphic bijection onto the disk has a continuous interior
inverse, and its modulus tends to one at every domain boundary point. -/

open Complex Filter Metric Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem barrier_disk_inverse_continuousOn {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hm : MapsTo g (ball 0 1) Ω)
    (hl : LeftInvOn g f Ω) (hr : RightInvOn g f (ball 0 1)) :
    ContinuousOn g (ball 0 1) := by
  have hO := (hf.analyticOnNhd ho).is_constant_or_isOpen hc
  have hn : ¬ ∃ w, ∀ z ∈ Ω, f z = w := by
    rintro ⟨w,hw⟩
    have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
    have h1 : ((1/2 : ℝ) : ℂ) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff,Complex.norm_real]
      norm_num
    have h := ((hr h0).symm.trans (hw (g 0) (hm h0))).trans
      ((hw (g ((1/2 : ℝ) : ℂ)) (hm h1)).symm.trans (hr h1))
    have he := congrArg Complex.re h
    norm_num at he
  have hopen := hO.resolve_left hn
  apply continuousOn_of_forall_continuousAt
  intro y hy
  apply tendsto_def.2
  intro V hV
  obtain ⟨T,hTV,hTo,hgy⟩ := _root_.mem_nhds_iff.mp hV
  have hU := hopen (T∩Ω) inter_subset_right (hTo.inter ho)
  have hyU : y ∈ f '' (T∩Ω) := ⟨g y,⟨hgy,hm hy⟩,hr hy⟩
  refine mem_of_superset (hU.mem_nhds hyU) ?_
  rintro z ⟨w,hw,rfl⟩
  change g (f w) ∈ V
  rw [hl hw.2]
  exact hTV hw.1

/-- Compactness of the inverse images of smaller closed disks is enough
to force the modulus limit; no boundary continuity is assumed. -/
theorem barrier_riemann_modulus_tendsto_frontier {Ω : Set ℂ} (ho : IsOpen Ω)
    {f g : ℂ → ℂ} (hfm : MapsTo f Ω (ball 0 1)) (hgm : MapsTo g (ball 0 1) Ω)
    (hgc : ContinuousOn g (ball 0 1)) (hleft : LeftInvOn g f Ω)
    {z : ℂ} (hz : z ∈ frontier Ω) :
    Tendsto (fun x => ‖f x‖) (𝓝[Ω] z) (𝓝 (1 : ℝ)) := by
  rw [tendsto_order]
  have hzΩ : z ∉ Ω := by
    rw [frontier,ho.interior_eq] at hz
    exact hz.2
  constructor
  · intro r hr
    let K := g '' closedBall (0 : ℂ) r
    have hkball : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
    have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hgc.mono hkball)
    have hKsub : K ⊆ Ω := image_subset_iff.mpr (hgm.mono_left hkball)
    have hnz : z ∉ K := fun h => hzΩ (hKsub h)
    have hout : ∀ᶠ w in 𝓝[Ω] z, w ∈ Kᶜ :=
      nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hnz)
    filter_upwards [hout,eventually_mem_nhdsWithin] with w hw hwΩ
    by_contra! h
    exact hw ⟨f w,mem_closedBall_zero_iff.mpr h,hleft hwΩ⟩
  · intro r hr
    exact eventually_mem_nhdsWithin.mono fun _ hx => (mem_ball_zero_iff.mp (hfm hx)).trans hr

open Lean Elab Command in
run_cmd do
  for n in [``barrier_disk_inverse_continuousOn, ``barrier_riemann_modulus_tendsto_frontier] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
