import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Lean.Util.CollectAxioms

/-! Analytic continuation from a real unit interval and continuity to the
unit-circle boundary. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- Equality on the positive real unit interval determines a holomorphic
function on the disk and a continuous extension to its closure. -/
theorem unit_disk_eq_of_real {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hfc : ContinuousOn f (closedBall 0 1)) (hgc : ContinuousOn g (closedBall 0 1))
    (hreal : ∀ r ∈ Ioo (0 : ℝ) 1, f (r : ℂ) = g (r : ℂ)) :
    EqOn f g (closedBall 0 1) := by
  have h₀ : (0 : ℂ) ∈ closure ({z | f z = g z} \ {0}) := by
    have himage : Complex.ofReal '' Ioo (0 : ℝ) 1 ⊆ ({z | f z = g z} \ {0}) := by
      rintro _ ⟨r,hr,rfl⟩
      exact ⟨hreal r hr, fun h => hr.1.ne' (Complex.ofReal_eq_zero.mp h)⟩
    have h₀r : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl,zero_le_one⟩
    have h₀c := image_closure_subset_closure_image Complex.continuous_ofReal (mem_image_of_mem _ h₀r)
    simpa only [Complex.ofReal_zero] using closure_mono himage h₀c
  have hop := (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected (by simp) h₀
  have hc : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ (by norm_num)
  exact hop.of_subset_closure hfc hgc ball_subset_closedBall (by rw [hc])

open Lean Elab Command in
run_cmd do
  let n := ``unit_disk_eq_of_real
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
