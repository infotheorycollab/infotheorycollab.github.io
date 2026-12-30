import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierClosedChartBijection
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierClosedChartInverse
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierGlueClosedChart
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierUnivalentDerivative

/-! Assemble the interior map and the nonsingular local boundary
extensions into inverse smooth charts on the closed domains. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Metric Set
open scoped Topology

theorem barrier_extend_riemann_chart {Ω : Set ℂ} (ho : IsOpen Ω)
    (hK : IsCompact (closure Ω)) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hbij : BijOn f Ω (ball 0 1))
    (hl : LeftInvOn g f Ω)
    (hlocal : ∀ x ∈ frontier Ω, ∃ F : ℂ → ℂ,
      AnalyticAt ℂ F x ∧ deriv F x ≠ 0 ∧ ‖F x‖ = 1 ∧ F =ᶠ[𝓝[Ω] x] f ∧
        𝓝[ball (0 : ℂ) 1] (F x) ≤ map F (𝓝[Ω] x)) :
    ∃ F G : ℂ → ℂ, EqOn F f Ω ∧ EqOn G g (ball 0 1) ∧
      BijOn F (closure Ω) (closedBall 0 1) ∧ MapsTo F (frontier Ω) (sphere 0 1) ∧
      MapsTo G (closedBall 0 1) (closure Ω) ∧
      LeftInvOn G F (closure Ω) ∧ RightInvOn G F (closedBall 0 1) ∧
      ContDiffOn ℝ ⊤ F (closure Ω) ∧ ContDiffOn ℝ ⊤ G (closedBall 0 1) ∧
      (∀ x ∈ closure Ω, ∃ U : ℂ → ℂ, AnalyticAt ℂ U x ∧ deriv U x ≠ 0 ∧
        U =ᶠ[𝓝[closure Ω] x] F) ∧
      (∀ y ∈ closedBall (0 : ℂ) 1, ∃ V : ℂ → ℂ, AnalyticAt ℂ V y ∧
        V =ᶠ[𝓝[closedBall (0 : ℂ) 1] y] G) := by
  have hloc (x : ℂ) (hx : x ∈ closure Ω) :
      ∃ U : ℂ → ℂ, AnalyticAt ℂ U x ∧ deriv U x ≠ 0 ∧ U =ᶠ[𝓝[Ω] x] f := by
    by_cases h : x ∈ Ω
    · exact ⟨f, hf.analyticOnNhd ho x h,
        barrier_deriv_ne_of_holomorphic_injOn ho h hf hbij.injOn, EventuallyEq.rfl⟩
    · obtain ⟨U, hu, hd, _, he, _⟩ := hlocal x ⟨hx, fun hi => h (interior_subset hi)⟩
      exact ⟨U, hu, hd, he⟩
  obtain ⟨F, hF, hFs, hext⟩ := barrier_glue_closed_chart fun x hx => by
    obtain ⟨U, hu, _, he⟩ := hloc x hx
    exact ⟨U, hu, he⟩
  have hFd (x : ℂ) (hx : x ∈ frontier Ω) :
      ‖F x‖ = 1 ∧ 𝓝[ball (0 : ℂ) 1] (F x) ≤ map F (𝓝[Ω] x) := by
    obtain ⟨U, hu, _, hnorm, he, hopen⟩ := hlocal x hx
    have hcl := frontier_subset_closure hx
    have hEq := hext x hcl U hu he
    have hUx := Filter.Eventually.self_of_nhdsWithin (p := fun t => U t = F t) hEq hcl
    rw [hUx, Filter.map_congr (hEq.filter_mono (nhdsWithin_mono x subset_closure))] at hopen
    exact ⟨hUx ▸ hnorm, hopen⟩
  obtain ⟨hFbij, hFbd⟩ := barrier_closed_disk_chart_bijective ho hK hbij hFs.continuousOn hF
    (fun x hx => (hFd x hx).1) (fun x hx => (hFd x hx).2)
  have hFloc (x : ℂ) (hx : x ∈ closure Ω) :
      ∃ U : ℂ → ℂ, AnalyticAt ℂ U x ∧ deriv U x ≠ 0 ∧
        U =ᶠ[𝓝[closure Ω] x] F := by
    obtain ⟨U, hu, hd, he⟩ := hloc x hx
    exact ⟨U, hu, hd, hext x hx U hu he⟩
  obtain ⟨G, hGm, hGl, hGr, hGs, hGa⟩ :=
    barrier_smooth_inverse_on_compact hK hFs.continuousOn hFbij hFloc
  refine ⟨F, G, hF, ?_, hFbij, hFbd, hGm, hGl, hGr, hFs, hGs, hFloc, hGa⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hbij.surjOn hy
  rw [← hxy, ← hF hx, hGl (subset_closure hx), hF hx, hl hx]

open Lean Elab Command in
run_cmd do
  let n := ``barrier_extend_riemann_chart
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
