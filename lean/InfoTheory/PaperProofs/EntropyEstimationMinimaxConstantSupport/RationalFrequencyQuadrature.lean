import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalIntegrandModulus
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalFrequencySamples
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.QuadratureSampleError

/-! Finite rational sampling of the band integral. -/
open Real Set Polynomial MeasureTheory
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rational_frequency_quadrature {l u r E : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (p : ℚ[X]) {N : ℕ} (hN : 0 < N) (n : ℕ)
    (hE : ∀ i ∈ Finset.range N,
      |p.eval (rationalFrequencyNode l u N i)| *
        rationalCosTaylorError (rationalFrequencyNode l u N i*r) n ≤ E) :
    |(∫ s in (l : ℝ)..(u : ℝ), (p.map (Rat.castHom ℝ)).eval s * cos (s*(r : ℝ))) -
       (((u-l)/N * ∑ i ∈ Finset.range N, rationalFrequencySample p l u r N n i : ℚ) : ℝ)| ≤
    (((polynomialCoefficientMajorant p.derivative u + polynomialCoefficientMajorant p u*|r|)*
       (u-l)^2/N+(u-l)*E : ℚ) : ℝ) := by
  let K : ℝ := (polynomialCoefficientMajorant p.derivative u : ℝ) +
    (polynomialCoefficientMajorant p u : ℝ)*|(r : ℝ)|
  have hl' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hK : 0 ≤ K := by
    have h := rationalPolynomial_cosine_lipschitz hl hlu p (r : ℝ)
      (show (l : ℝ) ∈ Icc (l : ℝ) u from ⟨le_rfl, hl'⟩)
      (show (l : ℝ) ∈ Icc (l : ℝ) u from ⟨le_rfl, hl'⟩)
    -- The coefficient majorants are nonnegative, independently of the interval width.
    have hu : 0 ≤ (u : ℝ) := (show (0 : ℝ) ≤ l by exact_mod_cast hl).trans hl'
    have h1 := norm_rationalPolynomial_eval_le_majorant p.derivative (x := 0) (B := u) (by simpa using hu)
    have h2 := norm_rationalPolynomial_eval_le_majorant p (x := 0) (B := u) (by simpa using hu)
    have ha : 0 ≤ (polynomialCoefficientMajorant p.derivative u : ℝ) := (abs_nonneg _).trans h1
    have hb : 0 ≤ (polynomialCoefficientMajorant p u : ℝ) := (abs_nonneg _).trans h2
    dsimp [K]
    positivity
  have hf : ContinuousOn (fun s : ℝ => (p.map (Rat.castHom ℝ)).eval s * cos (s*(r : ℝ))) (Icc (l : ℝ) u) :=
    ((p.map (Rat.castHom ℝ)).continuous.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn
  have hs : ∀ i ∈ Finset.range N,
      |(p.map (Rat.castHom ℝ)).eval ((l : ℝ)+i*((u-l)/(N : ℝ))) *
        cos (((l : ℝ)+i*((u-l)/(N : ℝ)))*(r : ℝ)) -
        (rationalFrequencySample p l u r N n i : ℝ)| ≤ (E : ℝ) := by
    intro i hi
    have h := rational_polynomial_cosine_sample p (rationalFrequencyNode l u N i) r n
    have he : (((|p.eval (rationalFrequencyNode l u N i)| *
      rationalCosTaylorError (rationalFrequencyNode l u N i*r) n : ℚ)) : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE i hi
    have ht := h.trans he
    simpa [rationalFrequencySample, rationalFrequencyNode] using ht
  have hq := quadrature_of_sample_certificates hl' hK hN hf
    (fun x hx y hy => rationalPolynomial_cosine_lipschitz hl hlu p (r : ℝ) hx hy)
    (fun i => (rationalFrequencySample p l u r N n i : ℝ)) hs
  simpa [K] using hq

run_cmd do
  for declaration in #[``rational_frequency_quadrature] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
