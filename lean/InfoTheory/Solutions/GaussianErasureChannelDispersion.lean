import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Erasure

/-!
# Dispersion of the Gaussian erasure channel

Proof of the catalog statement in the wording of 2026-12-23, with the dispersion of Polyanskiy and
Verdú (ISIT 2011), eq. (27), at survival probability one half.  The coding theorem behind it is
`Fading.second_order`; the passage to the erasure channel is in `Fading.erasure_backoff`.
-/

namespace InfoTheory.Solutions.GaussianErasureChannelDispersion

open InfoTheory.PaperProofs.GaussianErasureFadingDispersion

/-- Under the block power constraint alone, the normalized second-order backoff of the Gaussian
erasure channel tends to the square root of the published dispersion. -/
theorem proof : InfoTheory.Problems.GaussianErasureChannelDispersion.Statement := by
  intro P hP ε e0 e1
  rw [← Fading.erasureV_half hP]
  exact Fading.erasure_backoff hP e0 e1

run_cmd do
  let decl := ``proof
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.GaussianErasureChannelDispersion
