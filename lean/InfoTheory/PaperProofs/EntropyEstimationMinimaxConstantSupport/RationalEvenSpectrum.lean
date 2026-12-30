import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SpectrumEndpoints
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Order.DenselyOrdered

/-! The actual even, compact spectrum of a rational lower certificate. -/
open MeasureTheory Real Set Polynomial
open scoped ContDiff
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Extend the positive polynomial band evenly and by zero outside its band. -/
noncomputable def rationalEvenSpectrum (l u : ℚ) (q : ℚ[X]) (s : ℝ) : ℝ :=
  (Icc (l : ℝ) (u : ℝ)).indicator
    (fun x => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval x) |s|

theorem rationalEvenSpectrum_even (l u : ℚ) (q : ℚ[X]) (s : ℝ) :
    rationalEvenSpectrum l u q (-s) = rationalEvenSpectrum l u q s := by
  simp [rationalEvenSpectrum]

theorem rationalEvenSpectrum_on_band {l u : ℚ} (hl : 0 ≤ l) (q : ℚ[X])
    {s : ℝ} (hs : s ∈ Icc (l : ℝ) u) :
    rationalEvenSpectrum l u q s = ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s := by
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  unfold rationalEvenSpectrum
  rw [abs_of_nonneg (hl'.trans hs.1), indicator_of_mem hs]

/-- Endpoint cancellation makes the compactly supported extension continuous. -/
theorem rationalEvenSpectrum_continuous {l u : ℚ} (hlu : l ≤ u) (q : ℚ[X]) :
    Continuous (rationalEvenSpectrum l u q) := by
  let p := (computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)
  have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have he := spectrum_endpoints l u q 0 (by decide)
  simp only [iteratedDeriv_zero] at he
  have hfront : ∀ x ∈ frontier (Icc (l : ℝ) (u : ℝ)), p.eval x = 0 := by
    intro x hx
    rw [frontier_Icc hlu'] at hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact he.1
    · exact he.2
  have hc : Continuous ((Icc (l : ℝ) (u : ℝ)).indicator p.eval) :=
    p.continuous.indicator hfront
  exact hc.comp continuous_abs

theorem rationalEvenSpectrum_compact (l u : ℚ) (q : ℚ[X]) :
    HasCompactSupport (rationalEvenSpectrum l u q) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(u : ℝ)) (b := (u : ℝ)))
  intro s hs
  have hne : rationalEvenSpectrum l u q s ≠ 0 := hs
  apply abs_le.mp
  by_contra hn
  have hu : (u : ℝ) < |s| := lt_of_not_ge hn
  have hnmem : |s| ∉ Icc (l : ℝ) u := fun h => (not_le_of_gt hu) h.2
  apply hne
  exact indicator_of_notMem hnmem _

run_cmd do
  for declaration in #[``rationalEvenSpectrum, ``rationalEvenSpectrum_even,
      ``rationalEvenSpectrum_on_band, ``rationalEvenSpectrum_continuous, ``rationalEvenSpectrum_compact] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
