import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Star
import Lean.Util.CollectAxioms

/-! Uniqueness and reflection symmetry of the normalized disk chart.
These conclusions follow from the Schwarz equality case. -/

open Complex Filter Metric Set
open scoped Topology ComplexConjugate

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem barrier_pointed_disk_bijection_rotation {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hfm : MapsTo f (ball 0 1) (ball 0 1)) (hgm : MapsTo g (ball 0 1) (ball 0 1))
    (hleft : LeftInvOn g f (ball 0 1)) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn f (fun z => u*z) (ball 0 1) := by
  have hcloseF : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [hf0]
    exact fun z hz => ball_subset_closedBall (hfm hz)
  have hcloseG : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    rw [hg0]
    exact fun z hz => ball_subset_closedBall (hgm hz)
  have hderiv : ‖deriv f 0‖ = 1 := by
    have hD := Complex.norm_deriv_le_one_of_mapsTo_ball hf hcloseF zero_lt_one
    have hD' := Complex.norm_deriv_le_one_of_mapsTo_ball hg hcloseG zero_lt_one
    have hfd := (hf.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)).hasDerivAt
    have hgd := (hg.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)).hasDerivAt
    have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ zero_lt_one
    have hc : g ∘ f =ᶠ[𝓝 (0 : ℂ)] id := hball.mono fun z hz => hleft hz
    have hd := (show HasDerivAt g (deriv g 0) (f 0) by simpa only [hf0] using hgd).comp 0 hfd
    have he := (hd.congr_of_eventuallyEq hc.symm).unique (hasDerivAt_id (0 : ℂ))
    have hn := congrArg norm he
    rw [norm_mul,norm_one] at hn
    have hlo : 1 ≤ ‖deriv f 0‖ := by
      rw [← hn]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD' (norm_nonneg _)
    exact le_antisymm hD hlo
  have hslope : ‖dslope f (0 : ℂ) 0‖ = (1 : ℝ) / 1 := by
    simpa [dslope_same] using hderiv
  have heqF := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf hcloseF
    (mem_ball_self (zero_lt_one : (0 : ℝ) < 1)) hslope
  exact ⟨deriv f 0,hderiv,fun z hz => by
    simpa [hf0,dslope_same,smul_eq_mul,mul_comm] using heqF hz⟩

theorem barrier_normalized_disk_chart_conj {Ω : Set ℂ} (ho : IsOpen Ω)
    (hsym : MapsTo (starRingEnd ℂ) Ω Ω)
    {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g Ω)
    (hfm : MapsTo f (ball 0 1) Ω) (hgm : MapsTo g Ω (ball 0 1))
    (hl : LeftInvOn g f (ball 0 1)) (hr : RightInvOn g f Ω)
    (hf0 : f 0 = 0) (hReal : (deriv f 0).im = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  let fc := (starRingEnd ℂ) ∘ f ∘ (starRingEnd ℂ)
  let gc := (starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ)
  have hsB : MapsTo (starRingEnd ℂ) (ball 0 1) (ball 0 1) := by
    intro z hz
    simpa only [mem_ball_zero_iff,Complex.norm_conj] using hz
  have hF : MapsTo fc (ball 0 1) Ω := hsym.comp (hfm.comp hsB)
  have hG : MapsTo gc Ω (ball 0 1) := hsB.comp (hgm.comp hsym)
  have hgd : DifferentiableOn ℂ gc Ω := by
    intro z hz
    exact (differentiableAt_conj_conj_iff.mpr
      (hg.differentiableAt (ho.mem_nhds (hsym hz)))).differentiableWithinAt
  have hc : DifferentiableOn ℂ fc (ball 0 1) := by
    intro z hz
    exact (differentiableAt_conj_conj_iff.mpr
      (hf.differentiableAt (isOpen_ball.mem_nhds (hsB hz)))).differentiableWithinAt
  have hB : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hg0 : g 0 = 0 := by simpa only [hf0] using hl hB
  let k := g ∘ fc
  let l := gc ∘ f
  have hk0 : k 0 = 0 := by simp [k,fc,hf0,hg0]
  have hl0 : l 0 = 0 := by simp [l,gc,hf0,hg0]
  have hinv : LeftInvOn l k (ball 0 1) := by
    intro z hz
    have hz' := hsB hz
    have hFC := hF hz
    change (starRingEnd ℂ) (g ((starRingEnd ℂ)
      (f (g ((starRingEnd ℂ) (f ((starRingEnd ℂ) z))))))) = z
    have hright := hr hFC
    dsimp only [fc,Function.comp_apply] at hright
    rw [hright,Complex.conj_conj,hl hz',Complex.conj_conj]
  obtain ⟨u,hu,he⟩ := barrier_pointed_disk_bijection_rotation (hg.comp hc hF)
    (hgd.comp hf hfm) (hgm.comp hF) (hG.comp hfm) hinv hk0 hl0
  have hD₁ := (hf.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)).hasDerivAt
  have hD₂ := (hg.differentiableAt (ho.mem_nhds (hf0 ▸ hfm hB))).hasDerivAt
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ zero_lt_one
  have hcomp : g ∘ f =ᶠ[𝓝 (0 : ℂ)] id := hball.mono fun z hz => hl hz
  have hD₂' : HasDerivAt g (deriv g 0) (f 0) := by simpa only [hf0] using hD₂
  have hprod : deriv g 0 * deriv f 0 = 1 :=
    ((hD₂'.comp 0 hD₁).congr_of_eventuallyEq hcomp.symm).unique (hasDerivAt_id 0)
  have hdfc : deriv fc 0 = deriv f 0 := by
    dsimp only [fc]
    simp only [deriv_conj_conj,Function.comp_apply,map_zero]
    apply Complex.ext <;> simp [hReal]
  have hkderiv : deriv k 0 = 1 := by
    have hfc0 : fc 0 = 0 := by simp [fc,hf0]
    rw [← hprod,← hdfc]
    exact ((show HasDerivAt g (deriv g 0) (fc 0) by simpa only [hfc0] using hD₂).comp 0
      ((hc.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)).hasDerivAt)).deriv
  have hu1 : u = 1 := by
    have heq : k =ᶠ[𝓝 (0 : ℂ)] fun z => u*z :=
      hball.mono fun z hz => he hz
    have hd := heq.deriv_eq
    have hp : HasDerivAt (fun z : ℂ => u*z) u 0 := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul u
    rw [hkderiv,hp.deriv] at hd
    exact hd.symm
  intro z hz
  have hz' := he hz
  simp only [hu1,one_mul,Function.comp_apply] at hz'
  have h := congrArg f hz'
  have hfc : fc z = f z := (hr (hF hz)).symm.trans h
  simpa [fc] using congrArg (starRingEnd ℂ) hfc

open Lean Elab Command in
run_cmd do
  for n in [``barrier_pointed_disk_bijection_rotation, ``barrier_normalized_disk_chart_conj] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
