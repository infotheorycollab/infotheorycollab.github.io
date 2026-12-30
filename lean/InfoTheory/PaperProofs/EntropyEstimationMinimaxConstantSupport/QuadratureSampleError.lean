import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalQuadrature

/-! Propagation of certified point errors through finite quadrature. -/
open MeasureTheory Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A certified approximation at each grid point gives an explicit integral
error after adding the Lipschitz quadrature remainder. -/
theorem quadrature_of_sample_certificates {a b K E : ℝ} {N : ℕ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hN : 0 < N)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ K*|x-y|)
    (sample : ℕ → ℝ)
    (hE : ∀ i ∈ Finset.range N,
      |f (a+(i : ℝ)*((b-a)/(N : ℝ))) - sample i| ≤ E) :
    |(∫ x in a..b, f x)-((b-a)/(N : ℝ))*∑ i ∈ Finset.range N, sample i| ≤
      K*(b-a)^2/(N : ℝ)+(b-a)*E := by
  let d := (b-a)/(N : ℝ)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hN'.le
  have hsum : |∑ i ∈ Finset.range N, (f (a+(i : ℝ)*d)-sample i)| ≤ (N : ℝ)*E := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |f (a+(i : ℝ)*d)-sample i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i ∈ Finset.range N, E := Finset.sum_le_sum hE
      _ = _ := by simp
  have hquad := lipschitz_intervalIntegral_left_sum_error hab hK hN hf hLip
  have htri := abs_add_le ((∫ x in a..b, f x)-d*∑ i ∈ Finset.range N, f (a+(i : ℝ)*d))
    (d*∑ i ∈ Finset.range N, (f (a+(i : ℝ)*d)-sample i))
  rw [abs_mul, abs_of_nonneg hd] at htri
  have hq : d*(N : ℝ)*E = (b-a)*E := by dsimp [d]; field_simp
  have hs := mul_le_mul_of_nonneg_left hsum hd
  rw [Finset.sum_sub_distrib, mul_sub] at htri
  dsimp [d] at htri hs hq
  rw [Finset.sum_sub_distrib] at hs
  simp only [sub_add_sub_cancel] at htri
  nlinarith

run_cmd do
  for declaration in #[``quadrature_of_sample_certificates] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
