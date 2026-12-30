import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierSmoothSymmetricChart
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierAnalyticPhase
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierTransportDiskWeight
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierWeightReflection

/-! A positive-real coefficient with local holomorphic extensions
gives the smooth canonical weight on an analytic symmetric contour. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Metric Set Params3
open scoped Topology

theorem barrier_analytic_contour_weight {Ω : Set ℂ} (ho : IsOpen Ω)
    (hsim : IsSimplyConnected Ω) (hb : Bornology.IsBounded Ω)
    (hsym : MapsTo (starRingEnd ℂ) Ω Ω) {b a : ℝ}
    (hb0 : (b : ℂ) ∈ Ω) (ha : (a : ℂ) ∈ closure Ω)
    (hcharts : ∀ z ∈ frontier Ω, Nonempty (HolomorphicBoundaryStraightening Ω z))
    {c : ℂ → ℂ}
    (hcP : ∀ z ∈ frontier Ω, 0 < (c z).re)
    (hcS : ∀ z ∈ frontier Ω, c (starRingEnd ℂ z) = starRingEnd ℂ (c z))
    (hcExt : ∀ z ∈ frontier Ω, ∃ D : ℂ → ℂ, AnalyticAt ℂ D z ∧
      D =ᶠ[𝓝[frontier Ω] z] c) :
    ∃ W : ℂ → ℂ,
      DifferentiableOn ℂ W Ω ∧ ContDiffOn ℝ ⊤ W (closure Ω) ∧
      ContinuousOn W (closure Ω) ∧ (∀ z ∈ closure Ω, W z ≠ 0) ∧ W a = 1 ∧
      (∀ t : ℝ, (t : ℂ) ∈ closure Ω → ∃ s : ℝ, 0 < s ∧ W t = s) ∧
      (∀ z ∈ frontier Ω, ∃ s : ℝ, 0 < s ∧ W z = (s : ℂ) * c z) := by
  obtain ⟨F, G, _, hGd, hGb, hGC, hGfront, hFfront, _, _, hFG, _, _, hGc, _, _, _,
    hGsym, hFsym, hFlocal⟩ := barrier_smooth_symmetric_chart ho hsim hb hsym hb0 hcharts
  let E : ℂ → ℂ := fun z => exp (2 * (Real.pi : ℂ) * I * z)
  have hE (t : ℝ) : E t = fourier 1 (t : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_apply]
    simp [E]
  have hnorm (t : ℝ) : ‖E t‖ = 1 := by rw [hE, fourier_one]; exact Circle.norm_coe _
  have hFront (t : ℝ) : E t ∈ sphere (0 : ℂ) 1 := by
    simpa only [mem_sphere, dist_zero_right] using hnorm t
  have hDisk (t : ℝ) : E t ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (hFront t)
  have hEa (z : ℂ) : AnalyticAt ℂ E z := analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)
  let c₀ : ℝ → ℂ := fun t => c (F (E t))
  have hFtrace (t : ℝ) : F (E t) ∈ frontier Ω := hFfront (hFront t)
  have hcl (t : ℝ) : ∃ H : ℂ → ℂ, AnalyticAt ℂ H t ∧
      (fun u : ℝ => H (u : ℂ)) =ᶠ[𝓝 t] c₀ := by
    obtain ⟨F₀, hF₀a, hF₀e⟩ := hFlocal (E t) (hDisk t)
    obtain ⟨D, hDa, hDe⟩ := hcExt (F (E t)) (hFtrace t)
    have hF₀t : F₀ (E t) = F (E t) :=
      Filter.Eventually.self_of_nhdsWithin (p := fun z => F₀ z = F z) hF₀e (hDisk t)
    have hEt : Tendsto (fun u : ℝ => E (u : ℂ)) (𝓝 t)
        (𝓝[closedBall (0 : ℂ) 1] (E t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hEa t).continuousAt.tendsto.comp
        (continuous_ofReal.continuousAt (x := t)).tendsto, Eventually.of_forall hDisk⟩
    have hFt : Tendsto (fun u : ℝ => F (E (u : ℂ))) (𝓝 t) (𝓝[frontier Ω] (F (E t))) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall hFtrace⟩
      have hct := (hF₀a.continuousAt.tendsto.comp (hEt.mono_right nhdsWithin_le_nhds))
      rw [hF₀t] at hct
      exact hct.congr' (hEt.eventually hF₀e)
    refine ⟨D ∘ F₀ ∘ E, ?_, ?_⟩
    · have hInner : AnalyticAt ℂ (F₀ ∘ E) (t : ℂ) := hF₀a.comp (hEa t)
      have hOuter : AnalyticAt ℂ D ((F₀ ∘ E) (t : ℂ)) := by
        simpa only [Function.comp_apply, hF₀t] using hDa
      exact hOuter.comp hInner
    · filter_upwards [hEt.eventually hF₀e, hFt.eventually hDe] with u hu hv
      change D (F₀ (E u)) = c (F (E u))
      rwa [hu]
  have hphase := barrier_phase_contDiff_of_local_analytic (fun t => hcP _ (hFtrace t)) hcl
  simp only [c₀, hE] at hphase
  obtain ⟨W, hWd, hWc, hWn, hWa, hWr, hWb⟩ :=
    barrier_transport_disk_weight hGd hGc.continuousOn hGb.mapsTo hGC.mapsTo hGfront
      hFfront hFG (fun w hw => hFsym w (sphere_subset_closedBall hw)) hcS hcP
      (barrier_real_chart_on_closure hGsym) ha hphase
  refine ⟨W, hWd, ?_, hWc, hWn, hWa, hWr, hWb⟩
  intro z hz
  by_cases hzΩ : z ∈ Ω
  · exact ((hWd.analyticOnNhd ho z hzΩ).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  · have hzF : z ∈ frontier Ω := ⟨hz, fun h => hzΩ (interior_subset h)⟩
    obtain ⟨p⟩ := hcharts z hzF
    obtain ⟨D, hDa, hDe⟩ := hcExt z hzF
    have hpa := p.analytic 0 (mem_ball_self p.radius_pos)
    have hca : AnalyticAt ℂ (D ∘ p.f) 0 :=
      (show AnalyticAt ℂ D (p.f 0) by rw [p.value]; exact hDa).comp hpa
    have hD0 := Filter.Eventually.self_of_nhdsWithin (p := fun w => D w = c w) hDe hzF
    have hc0 : (D ∘ p.f) 0 ≠ 0 := by
      change D (p.f 0) ≠ 0
      rw [p.value, hD0]
      intro h
      simpa [h] using hcP z hzF
    have hpT : Tendsto p.f (𝓝[{w : ℂ | w.im = 0}] 0) (𝓝[frontier Ω] z) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hpt : Tendsto p.f (𝓝[{w : ℂ | w.im = 0}] (0 : ℂ)) (𝓝 (p.f 0)) :=
          hpa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [p.value] using hpt
      · filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := {w : ℂ | w.im = 0}),
          nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) p.radius_pos)] with w hwi hwb
        exact p.on_boundary ⟨hwb, hwi⟩
    have htrace : ∀ᶠ w in 𝓝 (0 : ℂ), w.im = 0 → (D ∘ p.f) w = c (p.f w) :=
      eventually_nhdsWithin_iff.mp (hpT.eventually hDe)
    obtain ⟨W₀, hW₀a, hW₀e⟩ := p.extend_weight hWd hWc hWb hca hc0 htrace
    exact (hW₀a.contDiffAt.restrict_scalars ℝ).contDiffWithinAt.congr_of_eventuallyEq
      hW₀e.symm (Filter.Eventually.self_of_nhdsWithin (p := fun w => W w = W₀ w) hW₀e.symm hz)

open Lean Elab Command in
run_cmd do
  let n := ``barrier_analytic_contour_weight
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
