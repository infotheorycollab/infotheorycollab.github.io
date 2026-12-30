import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierRiemannMap
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierRiemannBoundaryModulus
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierUnivalentDerivative
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Lean.Util.CollectAxioms

/-! The inverse of the normalized interior Riemann bijection is
holomorphic. Boundary extension is treated separately. -/

open Complex Filter Metric Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem barrier_bounded_riemann_biholomorphic {Ω : Set ℂ} (ho : IsOpen Ω)
    (hs : IsSimplyConnected Ω) (hb : Bornology.IsBounded Ω)
    {a : ℂ} (ha : a ∈ Ω) :
    ∃ f g : ℂ → ℂ,
      DifferentiableOn ℂ f Ω ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      MapsTo f Ω (ball 0 1) ∧ MapsTo g (ball 0 1) Ω ∧
      LeftInvOn g f Ω ∧ RightInvOn g f (ball 0 1) ∧ f a = 0 ∧ g 0 = a := by
  obtain ⟨f,hf,hbij,hfa⟩ := barrier_bounded_riemann_map ho hs hb ha
  let g := Function.invFunOn f Ω
  have hgm := hbij.surjOn.mapsTo_invFunOn
  have hL : LeftInvOn g f Ω := hbij.injOn.leftInvOn_invFunOn
  have hR : RightInvOn g f (ball 0 1) := hbij.surjOn.rightInvOn_invFunOn
  have hd : ContinuousOn g (ball 0 1) :=
    barrier_disk_inverse_continuousOn ho hs.isPathConnected.isConnected.isPreconnected hf hgm hL hR
  have hga : g 0 = a := by simpa only [hfa] using hL ha
  refine ⟨f,g,hf,?_,hbij.mapsTo,hgm,hL,hR,hfa,hga⟩
  intro y hy
  let x := g y
  have hx : x ∈ Ω := hgm hy
  have hfx : f x = y := hR hy
  have hne := barrier_deriv_ne_of_holomorphic_injOn ho hx hf hbij.injOn
  have hD : HasDerivAt f (deriv f x) x := (hf.differentiableAt (ho.mem_nhds hx)).hasDerivAt
  have hC : ContDiffAt ℂ 1 f x := (hf.analyticOnNhd ho x hx).contDiffAt
  have hS := hC.hasStrictDerivAt hD (by norm_num)
  let inv := hS.localInverse _ _ _ hne
  have hInv : DifferentiableAt ℂ inv y := by
    rw [← hfx]
    exact (hS.to_localInverse hne).hasDerivAt.differentiableAt
  have hcont := (hd y hy).continuousAt (isOpen_ball.mem_nhds hy)
  have hBall : ∀ᶠ t in 𝓝 y, t ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hy
  have heq : g =ᶠ[𝓝 y] inv := by
    have hInvLeft := hcont.tendsto.eventually (hS.eventually_left_inverse hne)
    filter_upwards [hInvLeft,hBall] with t htL htB
    change inv (f (g t)) = g t at htL
    rw [hR htB] at htL
    exact htL.symm
  exact (hInv.congr_of_eventuallyEq heq).differentiableWithinAt

open Lean Elab Command in
run_cmd do
  let n := ``barrier_bounded_riemann_biholomorphic
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
