import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.Basic
import Lean.Util.CollectAxioms

/-! Local holomorphic continuations from an open set agree on overlaps
along its closure. The glued map is smooth on the closed domain. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Set
open scoped Topology

/-- Locally analytic boundary extensions have a unique global restriction
to the closed domain. Every chosen local extension remains valid there. -/
theorem barrier_glue_closed_chart {Ω : Set ℂ} {f : ℂ → ℂ}
    (hloc : ∀ x ∈ closure Ω, ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ F =ᶠ[𝓝[Ω] x] f) :
    ∃ g : ℂ → ℂ, EqOn g f Ω ∧ ContDiffOn ℝ ⊤ g (closure Ω) ∧
      (∀ x ∈ closure Ω, ∀ F : ℂ → ℂ,
        AnalyticAt ℂ F x → F =ᶠ[𝓝[Ω] x] f → F =ᶠ[𝓝[closure Ω] x] g) := by
  classical
  choose F hFa hF using hloc
  let g : ℂ → ℂ := fun x => if hx : x ∈ closure Ω then F x hx x else f x
  have hmatch (x : ℂ) (hx : x ∈ closure Ω) (G : ℂ → ℂ)
      (hG : ContinuousAt G x) (he : G =ᶠ[𝓝[Ω] x] f) : G x = g x := by
    letI : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hg := (hFa x hx).continuousAt.continuousWithinAt (s := Ω)
    have hfg := he.trans (hF x hx).symm
    have heq := tendsto_nhds_unique
      (hG.continuousWithinAt (s := Ω)) (hg.congr' hfg.symm)
    simpa only [g, dif_pos hx] using heq
  have hΩ : EqOn g f Ω := by
    intro x hx
    have hxc := subset_closure hx
    have he : F x hxc x = f x := Filter.Eventually.self_of_nhdsWithin (p := fun t => F x hxc t = f t) (hF x hxc) hx
    simpa only [g, dif_pos hxc] using he
  have hagree (x : ℂ) (hx : x ∈ closure Ω) (G : ℂ → ℂ)
      (hG : AnalyticAt ℂ G x) (he : G =ᶠ[𝓝[Ω] x] f) :
      G =ᶠ[𝓝[closure Ω] x] g := by
    obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hxU),
      nhdsWithin_le_nhds hG.eventually_analyticAt,
      eventually_mem_nhdsWithin (a := x) (s := closure Ω)] with y hyU hyA hycl
    apply hmatch y hycl G hyA.continuousAt
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hyU),
      eventually_mem_nhdsWithin (a := y) (s := Ω)] with z hzU hzΩ
    exact hU hzU hzΩ
  refine ⟨g, hΩ, ?_, hagree⟩
  intro x hx
  have hA := hFa x hx
  have hR : ContDiffAt ℝ ⊤ (F x hx) x := hA.contDiffAt.restrict_scalars ℝ
  exact hR.contDiffWithinAt.congr_of_eventuallyEq (hagree x hx (F x hx) hA (hF x hx)).symm
    (hmatch x hx (F x hx) hA.continuousAt (hF x hx)).symm

open Lean Elab Command in
run_cmd do
  let n := ``barrier_glue_closed_chart
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
