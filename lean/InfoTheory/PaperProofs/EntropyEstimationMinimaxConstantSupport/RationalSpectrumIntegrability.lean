import Mathlib.Analysis.Analytic.Polynomial
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BandSignedDensity
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SpectrumEndpoints

/-! Integrability of actual rational lower-certificate inverse functions. -/
open MeasureTheory Real Set Polynomial
open scoped ContDiff
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Endpoint cancellation alone suffices for inverse-band integrability:
the required derivative bounds follow from compactness of the finite band. -/
theorem bandInverse_integrable_of_endpoint_jets {l u : ℝ} (hlu : l ≤ u)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (he : ∀ j : ℕ, j < 6 → iteratedDeriv j f l = 0 ∧ iteratedDeriv j f u = 0) :
    Integrable (bandInverse l u f) := by
  let S (x : ℝ) := ∑ j ∈ Finset.range 7, |iteratedDeriv j f x|
  have hc : Continuous S := by
    apply continuous_finsetSum
    intro j _
    exact (hf.continuous_iteratedDeriv j (by simp)).abs
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := l) (b := u)).exists_bound_of_continuousOn hc.continuousOn
  let ε := |M|+1
  have hε : 0 < ε := by unfold ε; positivity
  have hb (j : ℕ) (hj : j ≤ 6) (x : ℝ) (hx : x ∈ Icc l u) : |iteratedDeriv j f x| ≤ ε := by
    have hj' := Finset.single_le_sum (f := fun i => |iteratedDeriv i f x|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (show j < 7 by omega))
    have hm := hM x hx
    rw [Real.norm_eq_abs] at hm
    change |iteratedDeriv j f x| ≤ _ at hj'
    exact hj'.trans (((le_abs_self _).trans hm).trans (by unfold ε; linarith [le_abs_self M]))
  exact bandInverse_integrable hlu f hf he hε hb

/-- The inverse cosine integral of every rational polynomial certificate is
integrable on the whole real line. -/
theorem computableSpectrumInverse_integrable {l u : ℚ} (hlu : l ≤ u) (q : ℚ[X]) :
    Integrable (computableSpectrumInverse l u q) := by
  let p := (computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)
  have hf : ContDiff ℝ ∞ (fun x => p.eval x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p x (mem_univ _)).contDiffAt
  have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  change Integrable (bandInverse (l : ℝ) (u : ℝ) (fun x => p.eval x))
  exact bandInverse_integrable_of_endpoint_jets hlu' _ hf (spectrum_endpoints l u q)

run_cmd do
  for declaration in #[``bandInverse_integrable_of_endpoint_jets, ``computableSpectrumInverse_integrable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
