import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableInversePoint
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PiIntervalPositive

/-! Self-contained rational enclosure of an inverse-density point. -/
open Real Set Polynomial MeasureTheory
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def finiteCosineSampleError (p : ℚ[X]) (l u r : ℚ) (N n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N,
    |p.eval (rationalFrequencyNode l u N i)| *
      rationalCosTaylorError (rationalFrequencyNode l u N i*r) n

theorem finiteCosineSampleError_bound (p : ℚ[X]) (l u r : ℚ) (N n : ℕ)
    {i : ℕ} (hi : i ∈ Finset.range N) :
    |p.eval (rationalFrequencyNode l u N i)| *
      rationalCosTaylorError (rationalFrequencyNode l u N i*r) n ≤
      finiteCosineSampleError p l u r N n := by
  unfold finiteCosineSampleError
  apply Finset.single_le_sum ?_ hi
  intro j hj
  unfold rationalCosTaylorError
  positivity

/-- The printed inverse density at a rational point is enclosed by fully
executable rational expressions, with no analytic side conditions on samples. -/
theorem executable_point_enclosure {l u r : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (a : List ℚ) {N : ℕ} (hN : 0 < N) (n k : ℕ) (hk : 1 ≤ k) :
    let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
    let A := computableFrequencyApprox p l u r N n
    let E := finiteCosineSampleError p l u r N n
    |computableSpectrumInverse l u (rationalPolynomialOfList a) (r : ℝ) -
      ((A / piLowerRational k : ℚ) : ℝ)| ≤
      ((computableFrequencyError p l u r E N +
        |A| * (piUpperRational k-piLowerRational k) : ℚ) : ℝ) := by
  dsimp only
  obtain ⟨hlo, hhi, _⟩ := pi_rational_leibniz_certificate k
  exact executable_inverse_point_certificate hl hlu (piLowerRational_ge_one hk) hlo hhi a hN n
    (fun i hi => finiteCosineSampleError_bound _ _ _ _ _ _ hi)

run_cmd do
  for declaration in #[``finiteCosineSampleError, ``finiteCosineSampleError_bound, ``executable_point_enclosure] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
