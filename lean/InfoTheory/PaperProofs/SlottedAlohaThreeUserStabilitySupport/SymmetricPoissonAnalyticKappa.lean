import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonAnalyticBoundary
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBoundaryStraightening
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricGraphExterior

/-! Holomorphic extensions of the real boundary ratio in the original
complex coordinates of the symmetric Poisson contour. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set Params3
open scoped Topology

theorem symmetric_poisson_graph_straightening {lam s : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) :
    let Ω := symmetricGraphDomain (symmetricPoissonGraphHeight lam s)
    ∀ z ∈ frontier Ω, Nonempty (HolomorphicBoundaryStraightening Ω z) := by
  dsimp only
  obtain ⟨hY, h0, h1, hp, hO, _⟩ := symmetric_poisson_graph_domain hl hls hl1
  intro z hz
  obtain ⟨p, _⟩ := symmetric_poisson_graph_holomorphic_boundary hl hls hl1 z hz
  exact p.straighten hO hz (symmetric_graph_frontier_exterior hY h0 h1 hp hz)

/-- The Poisson boundary ratio extends holomorphically at every point
of the actual contour. -/
theorem symmetric_poisson_graph_kappa_ambient_analytic {lam s : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) :
    let Ω := symmetricGraphDomain (symmetricPoissonGraphHeight lam s)
    ∀ z ∈ frontier Ω, ∃ K : ℂ → ℂ, AnalyticAt ℂ K z ∧
      K =ᶠ[𝓝[frontier Ω] z] (fun w => (symmetricPoissonBoundaryKappa w : ℂ)) := by
  dsimp only
  intro z hz
  obtain ⟨p, hp⟩ := symmetric_poisson_graph_holomorphic_boundary hl hls hl1 z hz
  let Γ := frontier (symmetricGraphDomain (symmetricPoissonGraphHeight lam s))
  let X : ℝ → ℂ := fun t => (symmetricPoissonBoundaryKappa (p.f (t : ℂ)) : ℂ)
  have hX : AnalyticAt ℝ X p.t := (Complex.ofRealCLM.analyticAt _).comp hp
  obtain ⟨F, hF, hEq, _⟩ := aloha_real_analytic_complexification hX
  let t : ℂ := p.t
  let f := p.f
  have hP : AnalyticAt ℂ f t := p.analyticAt
  have hD : deriv f t ≠ 0 := p.deriv_ne
  let G := hP.hasStrictDerivAt.localInverse f (deriv f t) t hD
  have hGL : ∀ᶠ w in 𝓝 t, G (f w) = w :=
    HasStrictDerivAt.eventually_left_inverse hP.hasStrictDerivAt hD
  have hPz : f t = z := p.value
  have hGz : G z = t := by rw [← hPz]; exact hGL.self_of_nhds
  have hGA : AnalyticAt ℂ G z := by
    simpa only [hPz] using hP.analyticAt_localInverse hD
  refine ⟨F ∘ G, hF.comp_of_eq hGA hGz, ?_⟩
  let V : Set ℝ := {r | F (r : ℂ) = X r ∧ G (f (r : ℂ)) = (r : ℂ)}
  have hV : V ∈ 𝓝 p.t := hEq.and (Complex.continuous_ofReal.continuousAt.tendsto.eventually hGL)
  have he : ∀ᶠ w in 𝓝 z, w ∈ Γ → ∃ r ∈ V, f (r : ℂ) = w := p.parameter_near V hV
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [he] with w hw hwΓ
  obtain ⟨r, hr, heq⟩ := hw hwΓ
  change F (G w) = (symmetricPoissonBoundaryKappa w : ℂ)
  rw [← heq, hr.2, hr.1]

/-- Coefficient whose imaginary pairing gives the symmetric Poisson
oblique boundary relation. -/
def symmetricPoissonObliqueCoefficient (p : ℝ) (z : ℂ) : ℂ :=
  1 + (((2 * p - 1) * symmetricPoissonBoundaryKappa z : ℝ) : ℂ) * I

theorem symmetric_poisson_oblique_coeff_re (p : ℝ) (z : ℂ) :
    (symmetricPoissonObliqueCoefficient p z).re = 1 := by
  simp [symmetricPoissonObliqueCoefficient, Complex.mul_re]

theorem symmetric_poisson_oblique_coeff_conj (p : ℝ) (z : ℂ) :
    symmetricPoissonObliqueCoefficient p (starRingEnd ℂ z) =
      starRingEnd ℂ (symmetricPoissonObliqueCoefficient p z) := by
  apply Complex.ext
  · simp only [Complex.conj_re, symmetric_poisson_oblique_coeff_re]
  · rw [Complex.conj_im]
    simp [symmetricPoissonObliqueCoefficient, Complex.mul_im, symmetric_poisson_boundary_kappa_conj,
      mul_neg]

theorem symmetric_poisson_oblique_coeff_analytic {lam s : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) (p : ℝ) :
    let Ω := symmetricGraphDomain (symmetricPoissonGraphHeight lam s)
    ∀ z ∈ frontier Ω, ∃ C : ℂ → ℂ, AnalyticAt ℂ C z ∧
      C =ᶠ[𝓝[frontier Ω] z] symmetricPoissonObliqueCoefficient p := by
  dsimp only
  intro z hz
  obtain ⟨K, hK, hEq⟩ := symmetric_poisson_graph_kappa_ambient_analytic hl hls hl1 z hz
  let C := fun w => 1 + (((2 * p - 1 : ℝ) : ℂ) * K w) * I
  refine ⟨C, analyticAt_const.add ((analyticAt_const.mul hK).mul analyticAt_const), ?_⟩
  filter_upwards [hEq] with w hw
  simp only [C, symmetricPoissonObliqueCoefficient, hw, Complex.ofReal_mul]

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_poisson_graph_straightening,
      ``symmetric_poisson_graph_kappa_ambient_analytic, ``symmetric_poisson_oblique_coeff_re,
      ``symmetric_poisson_oblique_coeff_conj, ``symmetric_poisson_oblique_coeff_analytic] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
