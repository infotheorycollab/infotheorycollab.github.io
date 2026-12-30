import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CandidateBudgetGrid
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutablePointEnclosure
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableTailBound

/-! Fully rational global budget upper bounds for polynomial inverse candidates. -/
open MeasureTheory Set Polynomial Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def executablePointUpper (l u r : ℚ) (a : List ℚ) (N n k : ℕ) : ℚ :=
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
  let A := computableFrequencyApprox p l u r N n
  let E := finiteCosineSampleError p l u r N n
  |A/piLowerRational k| + computableFrequencyError p l u r E N +
    |A| * (piUpperRational k-piLowerRational k)

def executableBudgetUpper (l u R : ℚ) (a : List ℚ) (N n k j : ℕ) : ℚ :=
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
  let K := (u-l)*polynomialCoefficientMajorant p u*u
  let G := (u-l)*polynomialCoefficientMajorant p u
  let Q := if j = 0 then K*R^2/N else (R^2*K+2*R*G)*R^2/N
  2*(R/N*∑ i ∈ Finset.range N, ((i : ℚ)*(R/N))^j *
    executablePointUpper l u ((i : ℚ)*(R/N)) a N n k + Q + executableTailBound l u R a j)

theorem executable_point_upper {l u r : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (a : List ℚ) {N : ℕ} (hN : 0 < N) (n k : ℕ) (hk : 1 ≤ k) :
    |computableSpectrumInverse l u (rationalPolynomialOfList a) (r : ℝ)| ≤
      (executablePointUpper l u r a N n k : ℝ) := by
  have h := executable_point_enclosure hl hlu a hN n k hk (r := r)
  dsimp only at h
  unfold executablePointUpper
  push_cast
  have ht := abs_add_le
    (computableSpectrumInverse l u (rationalPolynomialOfList a) (r : ℝ) -
      ((computableFrequencyApprox (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r N n /
         piLowerRational k : ℚ) : ℝ))
    ((computableFrequencyApprox (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r N n /
         piLowerRational k : ℚ) : ℝ)
  rw [sub_add_cancel] at ht
  push_cast at ht h
  linarith

/-- Two executable rational numbers bound the actual variation and second
moment of the candidate signed measure. -/
theorem executable_budget_certificate {l u R : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hR : 0 < R) (a : List ℚ) {N : ℕ} (hN : 0 < N) (n k : ℕ) (hk : 1 ≤ k) :
    let g := computableSpectrumInverse l u (rationalPolynomialOfList a)
    (SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ g)).real univ ≤
      (executableBudgetUpper l u R a N n k 0 : ℝ) ∧
    (∫ x : ℝ, x^2 ∂SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ g)) ≤
      (executableBudgetUpper l u R a N n k 2 : ℝ) := by
  dsimp only
  let U (i : ℕ) : ℝ := (executablePointUpper l u ((i : ℚ)*(R/N)) a N n k : ℝ)
  have hu : ∀ i ∈ Finset.range N,
      |computableSpectrumInverse l u (rationalPolynomialOfList a) ((i : ℝ)*((R : ℝ)/N))| ≤ U i := by
    intro i hi
    have h := executable_point_upper hl hlu a hN n k hk (r := (i : ℚ)*(R/N))
    simpa [U] using h
  have hb := candidate_budget_grid hl hlu hR (rationalPolynomialOfList a) hN U hu
  dsimp only at hb
  constructor
  · convert hb.1 using 1;
      simp [executableBudgetUpper, executableTailBound, executablePolynomialIteratedDerivative_eq,
        executableSpectrumPolynomial_eq, U]
  · convert hb.2 using 1;
      simp [executableBudgetUpper, executableTailBound, executablePolynomialIteratedDerivative_eq,
        executableSpectrumPolynomial_eq, U]

run_cmd do
  for declaration in #[``executablePointUpper, ``executableBudgetUpper, ``executable_point_upper, ``executable_budget_certificate] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
