import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BandQuadrature

/-! Finite quadrature for the inverse band's second-moment density. -/
open MeasureTheory Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A function with a bounded value and a Lipschitz modulus has an explicit
modulus for its squared-radius weighted absolute value on a finite interval. -/
theorem weighted_abs_lipschitz {R K G : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (f : ℝ → ℝ) (hbound : ∀ x ∈ Icc 0 R, |f x| ≤ G)
    (hlip : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |f x-f y| ≤ K*|x-y|)
    (x : ℝ) (hx : x ∈ Icc 0 R) (y : ℝ) (hy : y ∈ Icc 0 R) :
    abs (x^2*|f x|-y^2*|f y|) ≤ (R^2*K+2*R*G)*|x-y| := by
  have hsq : x^2 ≤ R^2 := (sq_le_sq₀ hx.1 hR).2 hx.2
  have hsum : |x+y| ≤ 2*R := by rw [abs_of_nonneg (add_nonneg hx.1 hy.1)]; linarith [hx.2,hy.2]
  have hdiff : abs (|f x|-|f y|) ≤ K*|x-y| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (hlip x hx y hy)
  have hsqdiff : |x^2-y^2| ≤ (2*R)*|x-y| := by
    rw [show x^2-y^2 = (x-y)*(x+y) by ring, abs_mul]
    nlinarith [abs_nonneg (x-y), hsum]
  have he : x^2*|f x|-y^2*|f y| =
      x^2*(|f x|-|f y|)+(x^2-y^2)*|f y| := by ring
  rw [he]
  calc
    _ ≤ abs (x^2*(|f x|-|f y|)) + abs ((x^2-y^2)*|f y|) := abs_add_le _ _
    _ = x^2*abs (|f x|-|f y|) + |x^2-y^2| * |f y| := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg x), abs_abs]
    _ ≤ R^2*(K*|x-y|)+(2*R*|x-y|)*G := by
      gcongr
      exact hbound y hy
    _ = _ := by ring

/-- A finite left sum certifies the truncated second moment once the
inverse-band value bound is known. -/
theorem bandInverse_weighted_left_sum_error {l u M B R G : ℝ} (hlu : l ≤ u)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ s ∈ Icc l u, |f s| ≤ M)
    (hradius : ∀ s ∈ Icc l u, |s| ≤ B)
    (hvalue : ∀ x ∈ Icc 0 R, |bandInverse l u f x| ≤ G)
    {N : ℕ} (hN : 0 < N) :
    abs ((∫ x in (0 : ℝ)..R, x^2*|bandInverse l u f x|) -
      (R/(N : ℝ))*∑ i ∈ Finset.range N,
        (((i : ℝ)*(R/(N : ℝ)))^2)*|bandInverse l u f ((i : ℝ)*(R/(N : ℝ)))|) ≤
      (R^2*((u-l)*M*B/π)+2*R*G)*R^2/(N : ℝ) := by
  let K := (u-l)*M*B/π
  let C := R^2*K+2*R*G
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hg : Continuous (bandInverse l u f) := bandInverse_continuous l u f hf
  have hlip (x : ℝ) (_ : x ∈ Icc (0 : ℝ) R) (y : ℝ) (_ : y ∈ Icc (0 : ℝ) R) :
      |bandInverse l u f x-bandInverse l u f y| ≤ K*|x-y| :=
    bandInverse_lipschitz_bound hlu hM hB f hf hbound hradius x y
  have hw := weighted_abs_lipschitz hR hK hG (bandInverse l u f) hvalue hlip
  have h := lipschitz_intervalIntegral_left_sum_error hR hC hN
    (((continuous_id.pow 2).mul hg.abs).continuousOn) hw
  simpa only [C, K, sub_zero, zero_add, Pi.mul_apply, Pi.pow_apply, id_eq] using h

run_cmd do
  for declaration in #[``weighted_abs_lipschitz, ``bandInverse_weighted_left_sum_error] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
