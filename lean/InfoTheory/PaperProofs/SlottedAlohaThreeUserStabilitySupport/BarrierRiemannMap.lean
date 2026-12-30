import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierExtremalMap
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierBetterDiskMap
import Lean.Util.CollectAxioms

/-! The normalized Riemann map for bounded domains. Boundedness
supplies the initial affine map, so no reduction from unbounded
domains is needed. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- A bounded simply connected open complex domain admits a holomorphic
bijection to the disk, sending any chosen point to zero. -/
theorem barrier_bounded_riemann_map {Ω : Set ℂ} (ho : IsOpen Ω)
    (hs : IsSimplyConnected Ω) (hb : Bornology.IsBounded Ω)
    {a : ℂ} (ha : a ∈ Ω) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ BijOn f Ω (ball 0 1) ∧ f a = 0 := by
  obtain ⟨r,hr⟩ := hb.subset_ball a
  have hr0 : 0 < r := nonempty_ball.mp ⟨a,hr ha⟩
  let q := fun z : ℂ => (z-a)/(r : ℂ)
  have hq (z : ℂ) : HasDerivAt q (1/(r : ℂ)) z :=
    ((hasDerivAt_id z).sub_const a).div_const _
  have hmap : MapsTo q Ω (ball 0 1) := by
    intro z hz
    have hdist := mem_ball.mp (hr hz)
    rw [dist_eq_norm] at hdist
    rw [mem_ball_zero_iff]
    dsimp only [q]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact (div_lt_one hr0).mpr hdist
  have hinj : InjOn q Ω := by
    intro x _ y _ hxy
    dsimp only [q] at hxy
    have h := (div_left_inj₀ (Complex.ofReal_ne_zero.mpr hr0.ne')).mp hxy
    exact sub_left_inj.mp h
  have hqn : deriv q a ≠ 0 := by
    rw [(hq a).deriv]
    exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne')
  have hinit : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (ball 0 1) ∧
      InjOn f Ω ∧ f a = 0 ∧ deriv f a ≠ 0 :=
    ⟨q,fun z _ => (hq z).differentiableAt.differentiableWithinAt,
      hmap,hinj,by simp [q],hqn⟩
  obtain ⟨f,hfd,hfm,hfi,hfa,hfn,hmax⟩ :=
    barrier_extremal_disk_injection ho hs.isPathConnected.isConnected.isPreconnected ha hinit
  refine ⟨f,hfd,⟨hfm,hfi,?_⟩,hfa⟩
  intro w hw
  by_contra hneg
  have he : ∀ z ∈ Ω, f z ≠ w := fun z hz h => hneg ⟨z,hz,h⟩
  obtain ⟨g,hgd,hgm,hgi,hga,hgt⟩ := barrier_increase_disk_derivative
    ho hs ha hfd hfm hfi hfa hfn hw he
  exact hgt.not_ge (hmax g hgd hgm hgi hga)

open Lean Elab Command in
run_cmd do
  let n := ``barrier_bounded_riemann_map
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
