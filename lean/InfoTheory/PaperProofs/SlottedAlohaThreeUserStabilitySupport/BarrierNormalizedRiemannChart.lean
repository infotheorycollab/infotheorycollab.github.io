import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierRiemannInverse
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierDiskUniqueness

/-! Positive derivative normalization and conjugation symmetry of the
interior chart on a bounded simply connected symmetric domain. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Metric Set
open scoped Topology

theorem barrier_normalized_bounded_riemann_chart {Ω : Set ℂ} (ho : IsOpen Ω)
    (hs : IsSimplyConnected Ω) (hb : Bornology.IsBounded Ω)
    (hsym : MapsTo (starRingEnd ℂ) Ω Ω) {a : ℂ} (ha : a ∈ Ω) (hareal : a.im = 0) :
    ∃ g f : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 1) ∧ DifferentiableOn ℂ f Ω ∧
      MapsTo g (ball 0 1) Ω ∧ MapsTo f Ω (ball 0 1) ∧
      LeftInvOn f g (ball 0 1) ∧ RightInvOn f g Ω ∧
      g 0 = a ∧ f a = 0 ∧
      0 < (deriv g 0).re ∧ (deriv g 0).im = 0 ∧
      (∀ z ∈ ball 0 1, g (starRingEnd ℂ z) = starRingEnd ℂ (g z)) ∧
      (∀ z ∈ Ω, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) := by
  obtain ⟨f₀, g₀, hf₀, hg₀, hfm, hgm, hL, hR, hfzero, hgz⟩ :=
    barrier_bounded_riemann_biholomorphic ho hs hb ha
  let d := deriv g₀ 0
  have hb0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hgInj : InjOn g₀ (ball 0 1) := (show LeftInvOn f₀ g₀ (ball 0 1) from hR).injOn
  have hd0 : d ≠ 0 := barrier_deriv_ne_of_holomorphic_injOn isOpen_ball hb0 hg₀ hgInj
  let u := (‖d‖ : ℂ) / d
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg d)]
    exact div_self (norm_ne_zero_iff.mpr hd0)
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu
  have huinv : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  have huD : d * u = (‖d‖ : ℂ) := by
    dsimp only [u]
    field_simp [hd0]
  have huMaps : MapsTo (fun z : ℂ => u * z) (ball 0 1) (ball 0 1) := by
    intro z hz
    simpa only [mem_ball_zero_iff, norm_mul, hu, one_mul] using hz
  have hvMaps : MapsTo (fun z : ℂ => u⁻¹ * z) (ball 0 1) (ball 0 1) := by
    intro z hz
    simpa only [mem_ball_zero_iff, norm_mul, huinv, one_mul] using hz
  let g := fun z => g₀ (u * z)
  let f := fun z => u⁻¹ * f₀ z
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    hg₀.comp (((differentiable_const u).mul differentiable_id).differentiableOn) huMaps
  have hf : DifferentiableOn ℂ f Ω := (differentiableOn_const u⁻¹).mul hf₀
  have hG : MapsTo g (ball 0 1) Ω := hgm.comp huMaps
  have hF : MapsTo f Ω (ball 0 1) := hvMaps.comp hfm
  have hleft : LeftInvOn f g (ball 0 1) := by
    intro z hz
    change u⁻¹ * f₀ (g₀ (u * z)) = z
    rw [hR (huMaps hz), ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  have hright : RightInvOn f g Ω := by
    intro z hz
    change g₀ (u * (u⁻¹ * f₀ z)) = z
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul, hL hz]
  have hga : g 0 = a := by simpa [g] using hgz
  have hfa : f a = 0 := by simp [f, hfzero]
  have hgD : deriv g 0 = (‖d‖ : ℂ) := by
    have hd : HasDerivAt g₀ d (u * 0) := by
      simp only [mul_zero]
      exact (hg₀.differentiableAt (isOpen_ball.mem_nhds hb0)).hasDerivAt
    have hl : HasDerivAt (fun z : ℂ => u * z) u 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul u
    rw [← huD]
    exact (hd.comp 0 hl).deriv
  have hgi : (deriv g 0).im = 0 := by rw [hgD, ofReal_im]
  have hgR : 0 < (deriv g 0).re := by rw [hgD, ofReal_re]; exact norm_pos_iff.mpr hd0
  have haC : starRingEnd ℂ a = a := Complex.ext (by simp) (by simp [hareal])
  let Ω' := (fun z : ℂ => z + a) ⁻¹' Ω
  let g' := fun z => g z - a
  let f' := fun z => f (z + a)
  have ho' : IsOpen Ω' := ho.preimage (continuous_id.add continuous_const)
  have hs' : MapsTo (starRingEnd ℂ) Ω' Ω' := by
    intro z hz
    change z + a ∈ Ω at hz
    change starRingEnd ℂ z + a ∈ Ω
    simpa only [map_add, haC] using hsym hz
  have hg' : DifferentiableOn ℂ g' (ball 0 1) := hg.sub (differentiableOn_const a)
  have hf' : DifferentiableOn ℂ f' Ω' :=
    hf.comp ((differentiable_id.add (differentiable_const a)).differentiableOn)
      (mapsTo_preimage _ _)
  have hG' : MapsTo g' (ball 0 1) Ω' := by
    intro z hz
    change g z - a + a ∈ Ω
    simpa only [sub_add_cancel] using hG hz
  have hF' : MapsTo f' Ω' (ball 0 1) := fun _ hz => hF hz
  have hl' : LeftInvOn f' g' (ball 0 1) := by
    intro z hz
    simpa only [f', g', sub_add_cancel] using hleft hz
  have hr' : RightInvOn f' g' Ω' := by
    intro z hz
    change g (f (z + a)) - a = z
    rw [hright hz, add_sub_cancel_right]
  have hgz' : g' 0 = 0 := by simp [g', hga]
  have hgd' : (deriv g' 0).im = 0 := by
    rw [show deriv g' 0 = deriv g 0 from
      ((hg.differentiableAt (isOpen_ball.mem_nhds hb0)).hasDerivAt.sub_const a).deriv]
    exact hgi
  have hgSym := barrier_normalized_disk_chart_conj ho' hs' hg' hf' hG' hF' hl' hr' hgz' hgd'
  have hgs (z : ℂ) (hz : z ∈ ball 0 1) : g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := by
    have he := hgSym z hz
    simp only [g', map_sub, haC] at he
    exact sub_left_inj.mp he
  refine ⟨g, f, hg, hf, hG, hF, hleft, hright, hga, hfa, hgR, hgi, hgs, ?_⟩
  intro z hz
  have hball : starRingEnd ℂ (f z) ∈ ball 0 1 := by
    simpa only [mem_ball_zero_iff, norm_conj] using hF hz
  have he := hleft hball
  rw [hgs (f z) (hF hz), hright hz] at he
  exact he

open Lean Elab Command in
run_cmd do
  let n := ``barrier_normalized_bounded_riemann_chart
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
