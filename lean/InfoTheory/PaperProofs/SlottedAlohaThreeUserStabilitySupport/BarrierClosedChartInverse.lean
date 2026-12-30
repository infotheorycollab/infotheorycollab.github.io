import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Lean.Util.CollectAxioms

/-! The inverse of a compact bijective chart is smooth up to the
boundary whenever the chart has nonsingular local analytic extensions. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Set
open scoped Topology

theorem barrier_smooth_inverse_on_compact {K L : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : ContinuousOn f K) (hbij : BijOn f K L)
    (hloc : ∀ x ∈ K, ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ deriv F x ≠ 0 ∧
      F =ᶠ[𝓝[K] x] f) :
    ∃ g : ℂ → ℂ, MapsTo g L K ∧ LeftInvOn g f K ∧ RightInvOn g f L ∧
      ContDiffOn ℝ ⊤ g L ∧
      ∀ y ∈ L, ∃ G : ℂ → ℂ, AnalyticAt ℂ G y ∧ G =ᶠ[𝓝[L] y] g := by
  let g := Function.invFunOn f K
  have hG : MapsTo g L K := hbij.surjOn.mapsTo_invFunOn
  have hl : LeftInvOn g f K := hbij.injOn.leftInvOn_invFunOn
  have hr : RightInvOn g f L := hbij.surjOn.rightInvOn_invFunOn
  have hc : ContinuousOn g L := by
    intro y hy
    change Tendsto g (𝓝[L] y) (𝓝 (g y))
    intro U hU
    obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.mp hU
    let A := K ∩ Vᶜ
    have hA : IsCompact A := hK.inter_right hVo.isClosed_compl
    have hi : IsClosed (f '' A) :=
      (hA.image_of_continuousOn (hf.mono inter_subset_left)).isClosed
    have hnot : y ∉ f '' A := by
      rintro ⟨z, ⟨hzK, hzV⟩, hz⟩
      exact hzV ((hbij.injOn (hG hy) hzK ((hr hy).trans hz.symm)) ▸ hyV)
    change ∀ᶠ t in 𝓝[L] y, g t ∈ U
    filter_upwards [nhdsWithin_le_nhds (hi.isOpen_compl.mem_nhds hnot),
      eventually_mem_nhdsWithin (a := y) (s := L)] with t ht htL
    apply hVU
    by_contra htV
    exact ht ⟨g t, ⟨hG htL, htV⟩, hr htL⟩
  have hInv (y : ℂ) (hy : y ∈ L) :
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G y ∧ G y = g y ∧ G =ᶠ[𝓝[L] y] g := by
    let x := g y
    have hx := hG hy
    obtain ⟨F, hA, hD, he⟩ := hloc x hx
    let G := hA.hasStrictDerivAt.localInverse _ _ _ hD
    have hFx : F x = y := (he.self_of_nhdsWithin hx).trans (hr hy)
    have hGa : AnalyticAt ℂ G y := hFx ▸ hA.analyticAt_localInverse hD
    have hGl : ∀ᶠ z in 𝓝 x, G (F z) = z := hA.hasStrictDerivAt.eventually_left_inverse hD
    have hGc : G y = g y := by
      change G y = x
      exact hFx ▸ hGl.self_of_nhds
    refine ⟨G, hGa, hGc, ?_⟩
    have hGK : Tendsto g (𝓝[L] y) (𝓝[K] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc y hy, eventually_mem_nhdsWithin.mono fun _ hz => hG hz⟩
    filter_upwards [(hc y hy).eventually hGl, hGK.eventually he,
      eventually_mem_nhdsWithin (a := y) (s := L)] with t ht ht' htL
    rw [show F (g t) = t from ht'.trans (hr htL)] at ht
    exact ht
  refine ⟨g, hG, hl, hr, ?_, fun y hy => ?_⟩
  · intro y hy
    obtain ⟨G, hA, hg, he⟩ := hInv y hy
    have hS : ContDiffAt ℝ ⊤ G y := hA.contDiffAt.restrict_scalars ℝ
    exact hS.contDiffWithinAt.congr_of_eventuallyEq he.symm hg.symm
  · obtain ⟨G, ha, _, he⟩ := hInv y hy
    exact ⟨G, ha, he⟩

open Lean Elab Command in
run_cmd do
  let n := ``barrier_smooth_inverse_on_compact
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
