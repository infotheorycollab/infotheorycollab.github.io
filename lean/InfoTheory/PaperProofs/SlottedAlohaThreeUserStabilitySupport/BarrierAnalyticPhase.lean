import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierCanonicalDiskPhase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The argument of a locally analytic boundary coefficient with positive
real part is a smooth real function of its parameter. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter
open scoped Topology

theorem barrier_phase_contDiff_of_local_analytic {c : ℝ → ℂ}
    (hpos : ∀ t : ℝ, 0 < (c t).re)
    (hlocal : ∀ t : ℝ, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (t : ℂ) ∧
      (fun u : ℝ => H (u : ℂ)) =ᶠ[𝓝 t] c) :
    ContDiff ℝ 2 (fun t : ℝ => (Complex.arg (c t) : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨H, hHa, he⟩ := hlocal t
  have hC : ContDiffAt ℝ 2 (fun u : ℝ => H (u : ℂ)) t :=
    (hHa.contDiffAt.restrict_scalars ℝ).comp t Complex.ofRealCLM.contDiff.contDiffAt
  have hR := Complex.reCLM.contDiff.contDiffAt.comp t hC
  have hI := Complex.imCLM.contDiff.contDiffAt.comp t hC
  have he' : H (t : ℂ) = c t := he.self_of_nhds
  have hRe : 0 < (H (t : ℂ)).re := by rw [he']; exact hpos t
  have hQ : ContDiffAt ℝ 2 (fun u : ℝ => (H (u : ℂ)).im / (H (u : ℂ)).re) t :=
    hI.div hR hRe.ne'
  have hA : ContDiffAt ℝ 2
      (fun u : ℝ => (Real.arctan ((H (u : ℂ)).im / (H (u : ℂ)).re) : ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t (Real.contDiff_arctan.contDiffAt.comp t hQ)
  refine hA.congr_of_eventuallyEq ?_
  filter_upwards [he] with u hu
  simp only [hu, barrier_arg_of_positive_real_part (hpos u)]

open Lean Elab Command in
run_cmd do
  let n := ``barrier_phase_contDiff_of_local_analytic
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
