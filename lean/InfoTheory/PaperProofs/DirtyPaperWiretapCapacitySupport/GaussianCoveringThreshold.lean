import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodMean
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCoveringMeasure

/-! Gaussian soft covering with the explicit information threshold. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The Gaussian likelihood has integral one as a function of the output
under its reference marginal, for every fixed input word. -/
theorem gaussian_covering_normalization {a b ρ c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hr : c^2 = 1-ρ^2) {n : ℕ} (x : Fin n → ℝ) :
    let ν := books (normalSD b) n
    let L := fun y => exp (blockLog (gaussianIota a b ρ c) (y,x))
    Integrable L ν ∧ (∫ y, L y ∂ν) = 1 := by
  intro ν L
  have h := gaussianPacking_normalized (a := b) (b := a) hb hc hr x
  have hSwap (z y : ℝ) : gaussianIota a b ρ c (y,z) = gaussianIota b a ρ c (z,y) := by
    unfold gaussianIota
    generalize y / b = s
    generalize z / a = t
    field_simp
    rw [hr]
    ring
  simp_rw [blockLog, ← hSwap] at h
  change (∫ y, L y ∂ν) = 1 at h
  refine ⟨?_,h⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

/-- The average total variation to the Gaussian marginal decays
exponentially at every bin rate above the actual information in nats. -/
theorem gaussian_covering_threshold {a b ρ c R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : c^2 = 1-ρ^2) (hR : -log c < R) :
    ∃ β > 0, ∀ n : ℕ,
      let m := ⌊exp (n*R)⌋₊
      let μ := books (normalSD a) n
      let ν := books (normalSD b) n
      let L := fun p : (Fin n → ℝ) × (Fin n → ℝ) => exp (blockLog (gaussianIota a b ρ c) p)
      (∫ w : Fin m → (Fin n → ℝ), tvDist (coveredOutput ν L w) ν / 2 ∂books μ m)
        ≤ 2 * exp (-(n:ℝ)*β) := by
  let f := gaussianIota a b ρ c
  have hf : Measurable f := by unfold f gaussianIota; fun_prop
  have hp : ∀ y, (∫ x, exp (f (y,x)) ∂normalSD a) = 1 := by
    intro y
    have h := gaussianPacking_normalized (b := b) ha hc hr (fun _ : Fin 1 => y)
    unfold blockLog books at h
    simp_rw [Real.exp_sum] at h
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin 1 => ℝ)
      (fun _ u => exp (gaussianIota a b ρ c (y,u)))] at h
    simpa [f] using h
  have ht : (∫ p, f p * exp (f p) ∂(normalSD b).prod (normalSD a)) < R := by
    rw [show f = gaussianIota a b ρ c from rfl, gaussian_likelihood_mean ha hb hc hr]
    exact hR
  obtain ⟨β,hβ,h⟩ := iid_soft_covering hf hp (gaussian_tilt ha hb hc hr) ht
  refine ⟨β,hβ,?_⟩
  intro n m μ ν L
  have hi (x : Fin n → ℝ) : Integrable (fun y => L (y,x)) ν :=
    (gaussian_covering_normalization (a := a) hb hc hr x).1
  rw [← expectedTV_eq_coveredOutput_distance μ ν L hi (fun _ _ => (exp_pos _).le)]
  exact h n

open Lean in
run_cmd do
  for decl in #[``gaussian_covering_normalization, ``gaussian_covering_threshold] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
