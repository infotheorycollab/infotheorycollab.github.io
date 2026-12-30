import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EvenBudgetAccuracy
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableGridError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableTailBound
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PointUpperAccuracy
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalBandQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWeightedQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWeightedIntegrability

/-! Draft: quantitative accuracy of both executable candidate budget bounds. -/
open MeasureTheory Set Polynomial Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A uniform point-enclosure error controls both global budget overestimates. -/
theorem executable_budget_accuracy {l u R : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hR : 0 < R) (a : List ℚ) {N : ℕ} (hN : 0 < N) (n k : ℕ) (hk : 1 ≤ k)
    {d : ℝ} (hd : 0 ≤ d)
    (hpoint : ∀ i ∈ Finset.range N,
      (executablePointError l u ((i : ℚ)*(R/N)) a N n k : ℝ) ≤ d) :
    let g := computableSpectrumInverse l u (rationalPolynomialOfList a)
    let Q (j : ℕ) : ℝ := (executableGridError l u R a N j : ℝ)
    let T (j : ℕ) : ℝ := (executableTailBound l u R a j : ℝ)
    (executableBudgetUpper l u R a N n k 0 : ℝ) ≤
      (∫ r, |g r|) + 2*(2*Q 0+T 0+2*(R : ℝ)*d) ∧
    (executableBudgetUpper l u R a N n k 2 : ℝ) ≤
      (∫ r, r^2*|g r|) + 2*(2*Q 2+T 2+2*(R : ℝ)^3*d) := by
  dsimp only
  let q := rationalPolynomialOfList a
  let g := computableSpectrumInverse l u q
  let U (i : ℕ) : ℝ := (executablePointUpper l u ((i : ℚ)*(R/N)) a N n k : ℝ)
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR.le
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hi : Integrable g := computableSpectrumInverse_integrable hlu q
  have hw := computableSpectrumInverse_weighted_integrable hlu q
  have hi2 : Integrable (fun x : ℝ => x^2*|g x|) := by
    have h := hw.sub hi.abs
    convert h using 1; ext x; simp only [Pi.sub_apply]; ring
  have he (x : ℝ) : g (-x) = g x := by
    change bandInverse (l : ℝ) (u : ℝ)
      (fun s => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s) (-x) = _
    exact bandInverse_even _ _ _ _
  have hU (i : ℕ) (hi : i ∈ Finset.range N) :
      U i ≤ |g ((i : ℝ)*((R : ℝ)/N))|+2*d := by
    have h := executable_point_upper_accuracy hl hlu a hN n k hk (r := (i : ℚ)*(R/N))
    have hp := hpoint i hi
    dsimp [U, g, q] at h ⊢
    push_cast at h hp
    linarith
  have hnode (i : ℕ) (hi : i ∈ Finset.range N) :
      ((i : ℝ)*((R : ℝ)/N))^2 ≤ (R : ℝ)^2 := by
    have hiN : (i : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
    have hx : 0 ≤ (i : ℝ)*((R : ℝ)/N) := by positivity
    have hle : (i : ℝ)*((R : ℝ)/N) ≤ R := by
      have hm := mul_le_mul_of_nonneg_right hiN (div_nonneg hR' hN'.le)
      have hNmul : (N : ℝ)*((R : ℝ)/N) = R := by field_simp
      linarith
    exact pow_le_pow_left₀ hx hle _
  have hquad₀ : abs ((∫ x in (0 : ℝ)..(R : ℝ), |g x|) -
      ((R : ℝ)/N)*∑ i ∈ Finset.range N, |g ((i : ℝ)*((R : ℝ)/N))|) ≤
      (executableGridError l u R a N 0 : ℝ) := by
    convert computableSpectrum_abs_left_sum_error hl hlu hR.le q hN using 1 <;>
      simp [executableGridError, executableSpectrumPolynomial_eq, q] <;> ring
  constructor
  · have h := even_grid_budget_accuracy (T := (executableTailBound l u R a 0 : ℝ))
      (fun x => |g x|) hi.abs (fun x => by rw [he]) (fun x => abs_nonneg _) hR' hN U hU hquad₀
    convert h using 1 <;>
      simp [executableBudgetUpper, executableGridError, executableTailBound,
        executablePolynomialIteratedDerivative_eq, executableSpectrumPolynomial_eq, U, q] <;> ring
  · have hU₂ (i : ℕ) (hi : i ∈ Finset.range N) :
        (((i : ℝ)*((R : ℝ)/N))^2)*U i ≤
          (((i : ℝ)*((R : ℝ)/N))^2)*|g ((i : ℝ)*((R : ℝ)/N))|+2*(R : ℝ)^2*d := by
      have h1 := mul_le_mul_of_nonneg_left (hU i hi) (sq_nonneg ((i : ℝ)*((R : ℝ)/N)))
      have h2 := mul_le_mul_of_nonneg_right (hnode i hi) hd
      nlinarith
    have hquad : abs ((∫ x in (0 : ℝ)..(R : ℝ), x^2*|g x|) -
        ((R : ℝ)/N)*∑ i ∈ Finset.range N,
          (((i : ℝ)*((R : ℝ)/N))^2)*|g ((i : ℝ)*((R : ℝ)/N))|) ≤
        (executableGridError l u R a N 2 : ℝ) := by
      convert computableSpectrum_weighted_left_sum_error hl hlu hR.le q hN using 1 <;>
        simp [executableGridError, executableSpectrumPolynomial_eq, q] <;> ring
    have h := even_grid_budget_accuracy (T := (executableTailBound l u R a 2 : ℝ))
      (fun x => x^2*|g x|) hi2
      (fun x => by rw [he]; simp) (fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _)) hR' hN
      (fun i => (((i : ℝ)*((R : ℝ)/N))^2)*U i) hU₂ hquad
    convert h using 1 <;>
      simp [executableBudgetUpper, executableGridError, executableTailBound,
        executablePolynomialIteratedDerivative_eq, executableSpectrumPolynomial_eq, U, q] <;> ring

run_cmd do
  for declaration in #[``executable_budget_accuracy] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
