import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.GaussianProps
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Gaussian linear projections and the conditional tangent slab probabilities. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal BigOperators RealInnerProductSpace

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-- A linear functional of the coordinate Gaussian has variance equal to its squared norm. -/
theorem stdGaussN_map_innerProd {n : ℕ} (v : Fin n → ℝ) :
    (stdGaussN n).map (innerProd v) = gaussianReal 0 (sqNorm v).toNNReal := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ (toLp 2 v)
  have hL : innerProd v = L ∘ (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    funext z
    simp [L, innerProd, PiLp.inner_apply, mul_comm]
  have hLnorm : ‖L‖ ^ 2 = sqNorm v := by
    rw [show ‖L‖ = ‖toLp 2 v‖ from innerSL_apply_norm ℝ (toLp 2 v)]
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hL, ← Measure.map_map L.continuous.measurable (by fun_prop), stdGaussN,
    map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hLnorm]

lemma sqNorm_projPerp_unit {n : ℕ} {u x : Fin n → ℝ}
    (hu : OnUnitSphere u) (hx : OnUnitSphere x) :
    sqNorm (projPerp u x) = 1 - (innerProd x u) ^ 2 := by
  let d := innerProd x u
  calc
    _ = ∑ i, (x i ^ 2 + (-2 * d) * (x i * u i) + d ^ 2 * u i ^ 2) := by
      unfold sqNorm projPerp
      exact Finset.sum_congr rfl fun i _ => by change (x i - d * u i) ^ 2 = _; ring
    _ = sqNorm x + (-2 * d) * d + d ^ 2 * sqNorm u := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sqNorm]
      rfl
    _ = _ := by
      rw [show sqNorm x = 1 from hx, show sqNorm u = 1 from hu]
      change 1 + (-2 * d) * d + d ^ 2 * 1 = 1 - d ^ 2
      ring

private lemma gaussianReal_one_tail (b : ℝ) : (gaussianReal 0 1).real (Ioi b) = Q_tail b := by
  have hDensity : gaussianPDFReal 0 1 = phi := by
    funext x
    simp [gaussianPDFReal, phi]
  rw [Q_tail_eq_integral_Ioi, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      (fun x _ => gaussianPDFReal_nonneg _ _ x)), hDensity]

private lemma gaussianReal_one_slab (b : ℝ) (hb : 0 ≤ b) :
    (gaussianReal 0 1).real (Icc (-b) b) = 1 - 2 * Q_tail b := by
  let ν : Measure ℝ := gaussianReal 0 1
  have hleft : ν.real (Iio (-b)) = ν.real (Ioi b) := by
    have hpre : (fun z : ℝ => -z) ⁻¹' Ioi b = Iio (-b) := by
      ext z
      change b < -z ↔ z < -b
      constructor <;> intro h <;> linarith
    calc
      _ = (ν.map (fun z : ℝ => -z)).real (Ioi b) := by
        rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre]
      _ = _ := by simp [ν, gaussianReal_map_neg]
  have hcomp : (Icc (-b) b)ᶜ = Iio (-b) ∪ Ioi b := by
    ext z
    change (¬ (-b ≤ z ∧ z ≤ b)) ↔ z < -b ∨ b < z
    simp only [not_and_or, not_le]
  have hdisjoint : Disjoint (Iio (-b)) (Ioi b) :=
    Set.disjoint_left.mpr fun z hz hz' => by
      change z < -b at hz
      change b < z at hz'
      linarith
  have hsum : ν.real (Icc (-b) b) + ν.real ((Icc (-b) b)ᶜ) = 1 := by
    rw [measureReal_add_measureReal_compl measurableSet_Icc, probReal_univ]
  rw [hcomp, measureReal_union hdisjoint measurableSet_Ioi, hleft,
    show ν.real (Ioi b) = Q_tail b from gaussianReal_one_tail b] at hsum
  linarith

/-- The symmetric tangent slab probability, including the zero-variance direction. -/
theorem proj_slab_prob_proved {n : ℕ} (x u : Fin n → ℝ) (τ : ℝ)
    (hx : OnUnitSphere x) (hu : OnUnitSphere u) (hτ : 0 < τ) :
    (stdGaussN n).real {g | |innerProd (projPerp u x) g| ≤ τ} =
      1 - 2 * condExceedProb x u τ := by
  let s := 1 - (innerProd x u) ^ 2
  have hs : sqNorm (projPerp u x) = s := sqNorm_projPerp_unit hu hx
  have hsnn : 0 ≤ s := by rw [← hs]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hMeasure :
      (stdGaussN n).real {g | |innerProd (projPerp u x) g| ≤ τ} =
        (gaussianReal 0 s.toNNReal).real {z | |z| ≤ τ} := by
    rw [← hs, ← stdGaussN_map_innerProd, measureReal_def, measureReal_def,
      Measure.map_apply (by unfold innerProd; fun_prop)
        (isClosed_le continuous_abs continuous_const).measurableSet]
    rfl
  rw [hMeasure]
  by_cases h : |innerProd x u| < 1
  · have hsq : (innerProd x u) ^ 2 < 1 := by
      have := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
      simpa only [sq_abs, one_pow] using this
    have hspos : 0 < s := sub_pos.mpr hsq
    let σ := Real.sqrt s
    have hσ : 0 < σ := Real.sqrt_pos.mpr hspos
    have hScale : (gaussianReal 0 1).map (fun z : ℝ => σ * z) = gaussianReal 0 s.toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply NNReal.eq
      change σ ^ 2 = (s.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hsnn, Real.sq_sqrt hsnn]
    rw [← hScale, measureReal_def, Measure.map_apply (by fun_prop)
      (isClosed_le continuous_abs continuous_const).measurableSet, ← measureReal_def]
    have hPre : (fun z : ℝ => σ * z) ⁻¹' {z | |z| ≤ τ} = Icc (-(τ / σ)) (τ / σ) := by
      ext z
      change |σ * z| ≤ τ ↔ -(τ / σ) ≤ z ∧ z ≤ τ / σ
      rw [abs_mul, abs_of_pos hσ, ← le_div_iff₀' hσ, abs_le]
    rw [hPre, gaussianReal_one_slab (τ / σ) (div_nonneg hτ.le hσ.le), condExceedProb, if_pos h]
  · have hsq : 1 ≤ (innerProd x u) ^ 2 := by
      have := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (le_of_not_gt h) 2
      simpa only [sq_abs, one_pow] using this
    have hs0 : s = 0 := le_antisymm (sub_nonpos.mpr hsq) hsnn
    rw [hs0, Real.toNNReal_zero, gaussianReal_zero_var, condExceedProb, if_neg h, mul_zero, sub_zero]
    simp [measureReal_def, abs_of_nonneg hτ.le, hτ.le]

run_cmd do
  for result in #[``stdGaussN_map_innerProd, ``proj_slab_prob_proved] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
