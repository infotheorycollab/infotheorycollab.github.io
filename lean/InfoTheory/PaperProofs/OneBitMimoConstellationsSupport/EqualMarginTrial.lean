import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianRankOneMaxima
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowLinearCoordinates
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowAtomicOptimality

/-! The equal-margin uniform-output trial law for an invertible two-row channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open scoped BigOperators

/-- The trace of the inverse Gram matrix for an invertible two-row channel. -/
noncomputable def inverseGramTrace (a₁ a₂ : Fin 2 → ℝ) : ℝ :=
  firstMarginPrice a₁ a₂ 1 + secondMarginPrice a₁ a₂ 1

theorem inverseGramTrace_pos {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0) :
    0 < inverseGramTrace a₁ a₂ := by
  have h₁ : a₁ ≠ 0 := fun h => hd (by simp [h, twoRowDet])
  have h₂ : a₂ ≠ 0 := fun h => hd (by simp [h, twoRowDet])
  unfold inverseGramTrace firstMarginPrice secondMarginPrice
  exact add_pos (div_pos (mul_pos zero_lt_one (inputPower_pos_of_nonzero h₂)) (sq_pos_of_ne_zero hd))
    (div_pos (mul_pos zero_lt_one (inputPower_pos_of_nonzero h₁)) (sq_pos_of_ne_zero hd))

private noncomputable def equalMarginPoint (a₁ a₂ : Fin 2 → ℝ) (t : ℝ) (y : Bool × Bool) : Fin 2 → ℝ :=
  inputOfMargins a₁ a₂ (outputSign y.1 * t, outputSign y.2 * t)

private theorem equalMarginPoint_readouts (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0)
    (t : ℝ) (y : Bool × Bool) :
    rowReadout a₁ (equalMarginPoint a₁ a₂ t y) = outputSign y.1 * t ∧
      rowReadout a₂ (equalMarginPoint a₁ a₂ t y) = outputSign y.2 * t := by
  have h := (marginEquiv a₁ a₂ hd).right_inv (outputSign y.1 * t, outputSign y.2 * t)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem equalMargin_moment (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0) (t : ℝ) :
    ∑ y : Bool × Bool, (1/4 : ℝ) • reconstructionMoments a₁ a₂ (equalMarginPoint a₁ a₂ t y) =
      ![inverseGramTrace a₁ a₂ * t ^ 2, 0, 0, 0] := by
  have hP (y : Bool × Bool) : inputPower (equalMarginPoint a₁ a₂ t y) =
      inverseGramTrace a₁ a₂ * t ^ 2 - mixedMarginPrice a₁ a₂ 1 * (outputSign y.1 * outputSign y.2) * t ^ 2 := by
    have h := price_power_identity a₁ a₂ hd 1 (outputSign y.1 * t, outputSign y.2 * t)
    rcases y with ⟨y₁,y₂⟩
    cases y₁ <;> cases y₂ <;>
      simp only [equalMarginPoint, inverseGramTrace, outputSign, Bool.false_eq_true, ite_true, ite_false,
        one_mul, neg_mul, neg_sq] at h ⊢ <;> nlinarith only [h]
  have hm (y : Bool × Bool) : reconstructionMoments a₁ a₂ (equalMarginPoint a₁ a₂ t y) =
      ![inputPower (equalMarginPoint a₁ a₂ t y),
        gaussianSignMean (outputSign y.1 * t) * gaussianSignMean (outputSign y.2 * t),
        gaussianSignMean (outputSign y.1 * t), gaussianSignMean (outputSign y.2 * t)] := by
    simp only [reconstructionMoments, gaussianSignMean, (equalMarginPoint_readouts a₁ a₂ hd t y).1,
      (equalMarginPoint_readouts a₁ a₂ hd t y).2]
  simp_rw [hm, hP, Fintype.sum_prod_type, Fintype.sum_bool, outputSign, Bool.false_eq_true,
    ite_true, ite_false, one_mul, neg_mul, gaussianSignMean_odd]
  funext j
  fin_cases j <;> simp <;> ring

/-- Uniformly mixing the four equal-margin sign inputs achieves the
manuscript's explicit Gaussian entropy upper bound on the capacity deficit. -/
theorem equalMargin_capacity_deficit_upper (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0)
    {P : ℝ} (hP : 0 ≤ P) (hTr : 0 < inverseGramTrace a₁ a₂) :
    2 * log 2 - gaussianMimoCapacity ![a₁, a₂] P ≤
      2 * binEntropy (gaussianPlus (-sqrt (P / inverseGramTrace a₁ a₂))) := by
  let T := inverseGramTrace a₁ a₂
  let t := sqrt (P / T)
  let x := equalMarginPoint a₁ a₂ t
  let w := fun _ : Bool × Bool => (1/4 : ℝ)
  have hw : ∀ y, 0 ≤ w y := by intro; norm_num [w]
  have hsum : ∑ y, w y = 1 := by norm_num [w, Fintype.card_prod]
  let ν := atomicInput x w hw hsum
  have he : T * t ^ 2 = P := by
    dsimp [t]
    rw [sq_sqrt (div_nonneg hP hTr.le), mul_div_cancel₀ _ hTr.ne']
  have hMom : ∑ y, w y • reconstructionMoments a₁ a₂ (x y) = ![P, 0, 0, 0] := by
    have h := equalMargin_moment a₁ a₂ hd t
    change _ = ![T * t ^ 2, 0, 0, 0] at h
    rw [he] at h
    exact h
  have hPow : ∑ y, w y * inputPower (x y) = P := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reconstructionMoments, Matrix.cons_val_zero]
      using congrFun hMom 0
  have hν : ν ∈ powerFeasible 2 P := by
    refine (powerFeasible_iff hP ν).mpr ⟨atomicInput_integrable _ _ _ _ _, ?_⟩
    rw [atomicInput_integral, hPow]
  have hOut (y : Fin 2 → Bool) :
      gaussianMimoOutputMass ![a₁, a₂] ν y = twoReferenceMass 0 (y 0, y 1) := by
    have hy : ![y 0, y 1] = y := (finTwoArrowEquiv Bool).left_inv y
    have ho := atomicInput_output_of_moments a₁ a₂ x w hw hsum hMom (y 0, y 1)
    rw [hy] at ho
    simpa [ν, twoReferenceMass, twoSignProduct] using ho
  have hEven (u : ℝ) : gaussianDivergence (-u) = gaussianDivergence u := by
    simp only [gaussianDivergence, neg_neg, gaussianPlus_neg, binEntropy_one_sub]
  have hAmp (y : Bool × Bool) : twoAmplitude a₁ a₂ (x y) = 2 * gaussianDivergence t := by
    obtain ⟨h₁,h₂⟩ := equalMarginPoint_readouts a₁ a₂ hd t y
    dsimp [x]
    rw [twoAmplitude, h₁, h₂]
    rcases y with ⟨y₁,y₂⟩
    cases y₁ <;> cases y₂ <;> simp [outputSign, hEven, two_mul]
  have hI := twoReferenceDivergence_average a₁ a₂ ν 0
  rw [atomicInput_integral] at hI
  change _ = gaussianMimoInformation ![a₁, a₂] ν +
    ∑ y, gaussianMimoOutputMass ![a₁, a₂] ν y *
      log (gaussianMimoOutputMass ![a₁, a₂] ν y / twoReferenceMass 0 (y 0, y 1)) at hI
  have hlog (y : Fin 2 → Bool) :
      log (gaussianMimoOutputMass ![a₁, a₂] ν y / twoReferenceMass 0 (y 0, y 1)) = 0 := by
    rw [hOut, div_self (twoReferenceMass_pos 0 (y 0, y 1)).ne', log_one]
  simp only [twoReferenceDivergence_eq, cosh_zero, log_one, zero_mul, sub_zero, add_zero,
    hAmp, hlog, mul_zero, Finset.sum_const_zero] at hI
  rw [← Finset.sum_mul, hsum, one_mul] at hI
  have hl := gaussianMimoInformation_le_capacity ![a₁, a₂] hP hν
  rw [← hI, gaussianDivergence] at hl
  linarith only [hl]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``inverseGramTrace_pos, ``equalMargin_capacity_deficit_upper] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
