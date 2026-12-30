import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveAnalyticCoefficient
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierAnalyticPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A smooth phase on the disk boundary from the local analytic
extensions of its inverse conformal map and the exact kernel coefficient. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Metric Set
open scoped Topology

theorem curve_disk_phase_smooth (P : Params3) (law : ArrivalLaw) {f : ℂ → ℂ}
    (hPos : ∀ w ∈ sphere (0 : ℂ) 1, 0 < (P.radialBoundaryCoefficient law (f w)).re)
    (hloc : ∀ w ∈ sphere (0 : ℂ) 1, ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧
      G =ᶠ[𝓝[closedBall (0 : ℂ) 1] w] f)
    (hrad : ∀ w ∈ sphere (0 : ℂ) 1, ∃ y : ℝ,
      0 < Complex.normSq (f w) ∧ 0 < y ∧ P.coeffA law y ≠ 0 ∧
      Complex.normSq (f w) = P.coeffC law y / P.coeffA law y ∧
      (P.c : ℂ) * ((y : ℂ)⁻¹ - 1) - (P.s2 : ℂ) * ((f w)⁻¹ - 1) ≠ 0) :
    ContDiff ℝ 2 (fun t : ℝ =>
      (Complex.arg (P.radialBoundaryCoefficient law (f (fourier 1 (t : AddCircle (1 : ℝ))))) : ℂ)) := by
  let E : ℂ → ℂ := fun z => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
  have hE (t : ℝ) : E t = fourier 1 (t : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_apply]
    simp [E]
  have hnorm (t : ℝ) : ‖E t‖ = 1 := by
    rw [hE, fourier_one]
    exact Circle.norm_coe _
  have hs (t : ℝ) : E t ∈ sphere (0 : ℂ) 1 := by
    simpa only [mem_sphere, dist_zero_right] using hnorm t
  have hb (t : ℝ) : E t ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (hnorm t).le
  have hEa (z : ℂ) : AnalyticAt ℂ E z := analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)
  let c : ℝ → ℂ := fun t => P.radialBoundaryCoefficient law (f (E t))
  have hcp (t : ℝ) : 0 < (c t).re := hPos (E t) (hs t)
  have hcl (t : ℝ) : ∃ H : ℂ → ℂ, AnalyticAt ℂ H (t : ℂ) ∧
      (fun u : ℝ => H (u : ℂ)) =ᶠ[𝓝 t] c := by
    obtain ⟨G, hGa, hGf⟩ := hloc (E t) (hs t)
    obtain ⟨y, hyN, hy, hyA, hye, hyd⟩ := hrad (E t) (hs t)
    have hGt := Filter.Eventually.self_of_nhdsWithin (p := fun w => G w = f w) hGf (hb t)
    have hJ : AnalyticAt ℂ (G ∘ E) (t : ℂ) := hGa.comp (hEa t)
    obtain ⟨H, hHa, _, hH⟩ := P.curve_analytic_coefficient_along_chart law hJ
      (by simpa only [Function.comp_apply, hGt] using hyN) hy hyA
      (by simpa only [Function.comp_apply, hGt] using hye)
      (by simpa only [Function.comp_apply, hGt] using hyd)
    have ht : Tendsto (fun u : ℝ => E (u : ℂ)) (𝓝 t) (𝓝[closedBall (0 : ℂ) 1] (E t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hEa t).continuousAt.tendsto.comp
        (continuous_ofReal.continuousAt (x := t)).tendsto, Eventually.of_forall hb⟩
    refine ⟨H, hHa, ?_⟩
    filter_upwards [ht.eventually hGf] with u hu
    exact (hH u).trans (congrArg (P.radialBoundaryCoefficient law) hu)
  simpa only [c, hE] using barrier_phase_contDiff_of_local_analytic hcp hcl

open Lean Elab Command in
run_cmd do
  let n := ``curve_disk_phase_smooth
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
