import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ObjectiveIntegrandModulus
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalFrequencySamples
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialArithmetic

/-! Rational quadrature certificates for the printed lower objective. -/
open Real Set Polynomial MeasureTheory
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
set_option maxHeartbeats 1000000


def objectiveRationalApprox (p : ℚ[X]) (l u : ℚ) (N : ℕ) : ℚ :=
  (u-l)/N * ∑ i ∈ Finset.range N,
    let s := rationalFrequencyNode l u N i
    p.eval s / s^3

def objectiveRationalError (p : ℚ[X]) (l u : ℚ) (N : ℕ) : ℚ :=
  (derivativeCoefficientMajorant p u + polynomialCoefficientMajorant p u*3*u^2)*(u-l)^2/N

theorem objective_rational_enclosure {l u : ℚ} (hl : 1 ≤ l) (hlu : l ≤ u)
    (a : List ℚ) {N : ℕ} (hN : 0 < N) :
    let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
    |(∫ s in (l : ℝ)..(u : ℝ),
        ((computableSpectrumPolynomial l u (rationalPolynomialOfList a)).map (Rat.castHom ℝ)).eval s *
          s ^ (-(3 : ℝ))) - (objectiveRationalApprox p l u N : ℝ)| ≤
      (objectiveRationalError p l u N : ℝ) := by
  dsimp only
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
  let P := p.map (Rat.castHom ℝ)
  let K : ℝ := (derivativeCoefficientMajorant p u : ℝ) +
    (polynomialCoefficientMajorant p u : ℝ)*3*(u : ℝ)^2
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hu' : 0 ≤ (u : ℝ) := by linarith
  have hd := derivative_eval_le_majorant p (x := 0) (B := u) (by simpa using hu')
  have hm := norm_rationalPolynomial_eval_le_majorant p (x := 0) (B := u) (by simpa using hu')
  have hd' : 0 ≤ (derivativeCoefficientMajorant p u : ℝ) := (abs_nonneg _).trans hd
  have hm' : 0 ≤ (polynomialCoefficientMajorant p u : ℝ) := (abs_nonneg _).trans hm
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf : ContinuousOn (fun s : ℝ => P.eval s * (1/s^3)) (Icc (l : ℝ) u) := by
    apply P.continuous.continuousOn.mul
    apply continuousOn_const.div (continuous_id.pow 3).continuousOn
    intro s hs
    have hs' : 0 < s := by linarith [hs.1]
    exact pow_ne_zero _ (ne_of_gt hs')
  have hq := lipschitz_intervalIntegral_left_sum_error hlu' hK hN hf
    (fun x hx y hy => rationalPolynomial_inverseCube_lipschitz hl p hx hy)
  have he (s : ℝ) (hs : s ∈ Icc (l : ℝ) u) : s ^ (-(3 : ℝ)) = 1/s^3 := by
    have hs' : 0 ≤ s := by linarith [hs.1]
    rw [Real.rpow_neg hs']
    simp [one_div]
  have hI : (∫ s in (l : ℝ)..(u : ℝ), P.eval s * s ^ (-(3 : ℝ))) =
      ∫ s in (l : ℝ)..(u : ℝ), P.eval s * (1/s^3) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hlu'] at hs
    change P.eval s * s ^ (-(3 : ℝ)) = P.eval s * (1/s^3)
    rw [he s hs]
  rw [← executableSpectrumPolynomial_eq l u (rationalPolynomialOfList a)]
  change |(∫ s in (l : ℝ)..(u : ℝ), P.eval s * s ^ (-(3 : ℝ))) - _| ≤ _
  rw [hI]
  have hnode (i : ℕ) : P.eval ((l : ℝ)+(i : ℝ)*((u-l)/(N : ℝ))) =
      ((p.eval (l+(i : ℚ)*((u-l)/N)) : ℚ) : ℝ) := by
    have h := Polynomial.eval_map_apply (p := p) (Rat.castHom ℝ) (l+(i : ℚ)*((u-l)/N))
    change P.eval (((l+(i : ℚ)*((u-l)/N) : ℚ)) : ℝ) = _ at h
    push_cast at h
    exact h
  simp_rw [hnode] at hq
  change |(∫ s in (l : ℝ)..(u : ℝ), P.eval s * (1/s^3)) -
    (objectiveRationalApprox p l u N : ℝ)| ≤ (objectiveRationalError p l u N : ℝ)
  unfold objectiveRationalApprox objectiveRationalError rationalFrequencyNode
  push_cast
  simpa only [K, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat, one_div, mul_inv, div_eq_mul_inv, one_mul] using hq

run_cmd do
  for declaration in #[``objectiveRationalApprox, ``objectiveRationalError, ``objective_rational_enclosure] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
