import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierClosedRiemannChart
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierClosureSymmetry
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierNormalizedRiemannChart
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveLocalDiskMap

/-! The normalized smooth conformal chart on any bounded, simply
connected symmetric domain with actual analytic straightening charts. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Metric Set Params3
open scoped Topology

theorem barrier_smooth_symmetric_chart {Ω : Set ℂ} (ho : IsOpen Ω)
    (hs : IsSimplyConnected Ω) (hb : Bornology.IsBounded Ω)
    (hSym : MapsTo (starRingEnd ℂ) Ω Ω) {a : ℝ} (ha : (a : ℂ) ∈ Ω)
    (hlocal : ∀ x ∈ frontier Ω, Nonempty (HolomorphicBoundaryStraightening Ω x)) :
    ∃ G F : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 1) ∧ DifferentiableOn ℂ F Ω ∧
      BijOn F Ω (ball 0 1) ∧ BijOn F (closure Ω) (closedBall 0 1) ∧
      MapsTo F (frontier Ω) (sphere 0 1) ∧ MapsTo G (sphere 0 1) (frontier Ω) ∧
      MapsTo G (ball 0 1) Ω ∧ MapsTo G (closedBall 0 1) (closure Ω) ∧
      LeftInvOn G F (closure Ω) ∧ RightInvOn G F (closedBall 0 1) ∧
      ContDiffOn ℝ ⊤ G (closedBall 0 1) ∧ ContDiffOn ℝ ⊤ F (closure Ω) ∧
      G 0 = (a : ℂ) ∧ F a = 0 ∧ 0 < (deriv G 0).re ∧
      (∀ z ∈ closure Ω, F (starRingEnd ℂ z) = starRingEnd ℂ (F z)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, G (starRingEnd ℂ z) = starRingEnd ℂ (G z)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∃ V : ℂ → ℂ, AnalyticAt ℂ V z ∧
        V =ᶠ[𝓝[closedBall (0 : ℂ) 1] z] G) := by
  obtain ⟨g, f, hgd, hfd, hgm, hfm, hL, hR, hga, hfa, hgPos, _, hgs, hfs⟩ :=
    barrier_normalized_bounded_riemann_chart ho hs hb hSym ha (ofReal_im a)
  have hBij : BijOn f Ω (ball 0 1) :=
    ⟨hfm, (show LeftInvOn g f Ω from hR).injOn,
      (show RightInvOn g f (ball 0 1) from hL).surjOn hgm⟩
  obtain ⟨F, G, hFf, hGg, hFb, hFbd, hGc, hGL, hGR, hFs, hGs, _, hGlocal⟩ :=
    barrier_extend_riemann_chart ho hb.isCompact_closure hfd hBij hR (fun x hx => by
      obtain ⟨p⟩ := hlocal x hx
      exact p.extend_disk_coordinate_of_boundary_modulus ho hfd hfm
        (fun y hy => barrier_riemann_modulus_tendsto_frontier ho hfm hgm
          hgd.continuousOn hR hy))
  have hBdG : MapsTo G (sphere (0 : ℂ) 1) (frontier Ω) := by
    intro z hz
    have hzC : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    rw [ho.frontier_eq]
    refine ⟨hGc hzC, ?_⟩
    intro h
    have hm := hfm h
    rw [← hFf h, hGR hzC] at hm
    exact (mem_ball_zero_iff.mp hm).ne ((by simpa [mem_sphere, dist_zero_right] using hz) : ‖z‖ = 1)
  have hzD : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hdc : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hdSym : MapsTo (starRingEnd ℂ) (ball (0 : ℂ) 1) (ball 0 1) := by
    intro z hz
    simpa only [mem_ball_zero_iff, Complex.norm_conj] using hz
  have hGsym := barrier_conjugate_on_closure hdSym
    (show ContinuousOn G (closure (ball (0 : ℂ) 1)) from hdc.symm ▸ hGs.continuousOn) hGg hgs
  have hdG : deriv G 0 = deriv g 0 := by
    have hEq : G =ᶠ[𝓝 (0 : ℂ)] g :=
      (IsOpen.eventually_mem isOpen_ball hzD).mono fun z hz => hGg hz
    exact hEq.deriv_eq
  refine ⟨G, F, hgd.congr hGg, hfd.congr hFf, ?_, hFb, hFbd, hBdG,
    fun z hz => hGg hz ▸ hgm hz, hGc, hGL, hGR, hGs, hFs,
    (hGg hzD).trans hga, (hFf ha).trans hfa, ?_,
    barrier_conjugate_on_closure hSym hFs.continuousOn hFf hfs, ?_, hGlocal⟩
  · refine ⟨fun z hz => hFf hz ▸ hfm hz, hFb.injOn.mono subset_closure, ?_⟩
    intro z hz
    obtain ⟨x, hx, he⟩ := hBij.surjOn hz
    exact ⟨x, hx, (hFf hx).trans he⟩
  · rw [hdG]
    exact hgPos
  · intro z hz
    exact hGsym z (by rwa [hdc])

open Lean Elab Command in
run_cmd do
  let n := ``barrier_smooth_symmetric_chart
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
