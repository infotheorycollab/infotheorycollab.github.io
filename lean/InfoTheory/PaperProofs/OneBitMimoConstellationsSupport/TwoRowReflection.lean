import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! Reflection in the two received coordinates of a real two-by-two channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set

/-- Determinant of the matrix with the two specified rows. -/
def twoRowDet (a₁ a₂ : Fin 2 → ℝ) : ℝ :=
  a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0

private theorem inputPower_pos_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < inputPower x := by
  rw [inputPower, Fin.sum_univ_two]
  by_contra! h
  apply hx
  ext i
  fin_cases i
  · change x 0 = 0
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      (by nlinarith only [h, sq_nonneg (x 0), sq_nonneg (x 1)])
  · change x 1 = 0
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      (by nlinarith only [h, sq_nonneg (x 0), sq_nonneg (x 1)])

theorem compatible_rows_of_det_zero {a₁ a₂ : Fin 2 → ℝ} (ha₁ : a₁ ≠ 0)
    (hdot : 0 ≤ rowReadout a₁ a₂) (hdet : twoRowDet a₁ a₂ = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ a₂ = c • a₁ := by
  have ha₁p := inputPower_pos_of_ne_zero ha₁
  let c := rowReadout a₁ a₂ / inputPower a₁
  refine ⟨c, div_nonneg hdot ha₁p.le, ?_⟩
  ext i
  change a₂ i = c * a₁ i
  dsimp only [c]
  rw [div_mul_eq_mul_div, eq_div_iff ha₁p.ne', rowReadout, inputPower, Fin.sum_univ_two,
    Fin.sum_univ_two]
  unfold twoRowDet at hdet
  fin_cases i
  · change a₂ 0 * (a₁ 0 ^ 2 + a₁ 1 ^ 2) = (a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1) * a₁ 0
    linear_combination -a₁ 1 * hdet
  · change a₂ 1 * (a₁ 0 ^ 2 + a₁ 1 ^ 2) = (a₁ 0 * a₂ 0 + a₁ 1 * a₂ 1) * a₁ 1
    linear_combination a₁ 0 * hdet

private noncomputable def reflectedInput (a₁ a₂ x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let u := rowReadout a₁ x
  let v := rowReadout a₂ x
  let d := twoRowDet a₁ a₂
  ![(a₂ 1 * u + a₁ 1 * v) / d, (-a₂ 0 * u - a₁ 0 * v) / d]

private theorem reflectedInput_margins {a₁ a₂ : Fin 2 → ℝ}
    (hdet : twoRowDet a₁ a₂ ≠ 0) (x : Fin 2 → ℝ) :
    rowReadout a₁ (reflectedInput a₁ a₂ x) = rowReadout a₁ x ∧
      rowReadout a₂ (reflectedInput a₁ a₂ x) = -rowReadout a₂ x := by
  constructor <;>
    conv_lhs => rw [rowReadout, Fin.sum_univ_two]
  all_goals
    simp only [reflectedInput, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hdet]
    unfold twoRowDet
    ring

private theorem reflectedInput_power {a₁ a₂ : Fin 2 → ℝ}
    (hdet : twoRowDet a₁ a₂ ≠ 0) (x : Fin 2 → ℝ) :
    (inputPower (reflectedInput a₁ a₂ x) - inputPower x) * twoRowDet a₁ a₂ ^ 2 =
      4 * rowReadout a₁ a₂ * rowReadout a₁ x * rowReadout a₂ x := by
  simp only [inputPower, rowReadout, Fin.sum_univ_two, reflectedInput,
    Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
  field_simp [hdet]
  unfold twoRowDet
  ring

private theorem margins_product_neg_of_correlation_neg (a₁ a₂ x : Fin 2 → ℝ)
    (hq : reconstructionMoments a₁ a₂ x 1 < 0) :
    rowReadout a₁ x * rowReadout a₂ x < 0 := by
  rw [twoRowCorrelation_eq, mul_neg_iff] at hq
  rcases hq with hq | hq
  · exact mul_neg_of_pos_of_neg
      (strictMono_gaussianSignMean.lt_iff_lt.mp (by simpa using hq.1))
      (strictMono_gaussianSignMean.lt_iff_lt.mp (by simpa using hq.2))
  · exact mul_neg_of_neg_of_pos
      (strictMono_gaussianSignMean.lt_iff_lt.mp (by simpa using hq.1))
      (strictMono_gaussianSignMean.lt_iff_lt.mp (by simpa using hq.2))

private theorem reflectedInput_improves (a₁ a₂ x : Fin 2 → ℝ) {b price : ℝ}
    (hdet : twoRowDet a₁ a₂ ≠ 0) (hdot : 0 ≤ rowReadout a₁ a₂)
    (hb : b < 0) (hprice : 0 ≤ price) (hq : reconstructionMoments a₁ a₂ x 1 < 0) :
    twoDualPayoff a₁ a₂ b price x < twoDualPayoff a₁ a₂ b price (reflectedInput a₁ a₂ x) := by
  let z := reflectedInput a₁ a₂ x
  obtain ⟨hu, hv⟩ := reflectedInput_margins hdet x
  have ha : twoAmplitude a₁ a₂ z = twoAmplitude a₁ a₂ x := by
    unfold twoAmplitude
    rw [show rowReadout a₁ z = rowReadout a₁ x from hu,
      show rowReadout a₂ z = -rowReadout a₂ x from hv]
    simp [gaussianDivergence, gaussianPlus_neg, binEntropy_one_sub]
  have hc : reconstructionMoments a₁ a₂ z 1 = -reconstructionMoments a₁ a₂ x 1 := by
    rw [twoRowCorrelation_eq, twoRowCorrelation_eq,
      show rowReadout a₁ z = rowReadout a₁ x from hu,
      show rowReadout a₂ z = -rowReadout a₂ x from hv, gaussianSignMean_odd, mul_neg]
  have hp : inputPower z ≤ inputPower x := by
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 4 * rowReadout a₁ a₂ by positivity)
      (margins_product_neg_of_correlation_neg a₁ a₂ x hq).le
    have hid := reflectedInput_power hdet x
    change (inputPower z - inputPower x) * twoRowDet a₁ a₂ ^ 2 = _ at hid
    have hs : 0 < twoRowDet a₁ a₂ ^ 2 := sq_pos_of_ne_zero hdet
    apply (mul_le_mul_iff_of_pos_right hs).mp
    nlinarith only [hid, hneg]
  change twoDualPayoff a₁ a₂ b price x < twoDualPayoff a₁ a₂ b price z
  unfold twoDualPayoff
  rw [ha, hc]
  nlinarith only [mul_pos (neg_pos.mpr hb) (neg_pos.mpr hq),
    mul_le_mul_of_nonneg_left hp hprice]

theorem strictMonoOn_logOdds : StrictMonoOn logOdds (Ioo (-1) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro s hs
    exact (logOdds_hasDerivAt hs.1 hs.2).continuousAt.continuousWithinAt
  · intro s hs
    have hi : s ∈ Ioo (-1 : ℝ) 1 := interior_subset hs
    rw [(logOdds_hasDerivAt hi.1 hi.2).deriv]
    have hprod : 0 < (1 + s) * (1 - s) := mul_pos (by linarith [hi.1]) (by linarith [hi.2])
    exact div_pos zero_lt_one (by nlinarith only [hprod])

/-- Row orientation makes the optimal averaged sign correlation nonnegative. -/
theorem twoOutputCorrelation_optimal_nonneg {a₁ a₂ : Fin 2 → ℝ}
    (ha₁ : a₁ ≠ 0) (hdot : 0 ≤ rowReadout a₁ a₂) {P price : ℝ} (hP : 0 ≤ P)
    (hprice₀ : 0 ≤ price) (hprice : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    0 ≤ twoOutputCorrelation a₁ a₂ μ := by
  let r := twoOutputCorrelation a₁ a₂ μ
  let b := logOdds r
  by_contra! hr
  have hb : b < 0 := by
    have h := strictMonoOn_logOdds (twoOutputCorrelation_mem a₁ a₂ μ)
      (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num) hr
    simpa [b, r, logOdds] using h
  have hpoint : ∀ x ∈ μ.toMeasure.support, 0 ≤ reconstructionMoments a₁ a₂ x 1 := by
    intro x hx
    by_contra! hq
    by_cases hdet : twoRowDet a₁ a₂ = 0
    · obtain ⟨c, hc, rfl⟩ := compatible_rows_of_det_zero ha₁ hdot hdet
      have hm := margins_product_neg_of_correlation_neg a₁ (c • a₁) x hq
      have he : rowReadout (c • a₁) x = c * rowReadout a₁ x := by
        simp only [rowReadout, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he] at hm
      nlinarith only [hm, mul_nonneg hc (sq_nonneg (rowReadout a₁ x))]
    · have himprove := reflectedInput_improves a₁ a₂ x hdet hdot hb hprice₀ hq
      obtain ⟨hupper, heq⟩ := twoDualPayoff_optimal a₁ a₂ hP hprice₀ hprice hμ hCμ
      have hh := hupper (reflectedInput a₁ a₂ x)
      rw [← heq x hx] at hh
      exact himprove.not_ge hh
  have hae : 0 ≤ᵐ[μ.toMeasure] fun x => reconstructionMoments a₁ a₂ x 1 := by
    filter_upwards [μ.toMeasure.support_mem_ae] with x hx using hpoint x hx
  exact hr.not_ge (by rw [twoOutputCorrelation_eq_integral]; exact integral_nonneg_of_ae hae)

/-- For orthogonal nonzero receive rows, every optimal output has zero cross-correlation. -/
theorem twoOutputCorrelation_optimal_orthogonal_zero {a₁ a₂ : Fin 2 → ℝ}
    (ha₁ : a₁ ≠ 0) (hdet : twoRowDet a₁ a₂ ≠ 0) (hdot : rowReadout a₁ a₂ = 0)
    {P price : ℝ} (hP : 0 ≤ P) (hprice₀ : 0 ≤ price)
    (hprice : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    twoOutputCorrelation a₁ a₂ μ = 0 := by
  let r := twoOutputCorrelation a₁ a₂ μ
  let b := logOdds r
  have hr₀ : 0 ≤ r := twoOutputCorrelation_optimal_nonneg ha₁ hdot.ge hP hprice₀ hprice hμ hCμ
  refine le_antisymm ?_ hr₀
  by_contra! hr
  have hb : 0 < b := by
    have h := strictMonoOn_logOdds (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
      (twoOutputCorrelation_mem a₁ a₂ μ) hr
    simpa [b, r, logOdds] using h
  have hpoint : ∀ x ∈ μ.toMeasure.support, reconstructionMoments a₁ a₂ x 1 ≤ 0 := by
    intro x hx
    by_contra! hq
    let z := reflectedInput a₁ a₂ x
    have h₀ := reflectedInput_power hdet x
    simp only [hdot, mul_zero, zero_mul] at h₀
    have hp : inputPower z = inputPower x :=
      sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (pow_ne_zero _ hdet))
    obtain ⟨hu, hv⟩ := reflectedInput_margins hdet x
    have hA : twoAmplitude a₁ a₂ z = twoAmplitude a₁ a₂ x := by
      unfold twoAmplitude
      rw [show rowReadout a₁ z = rowReadout a₁ x from hu,
        show rowReadout a₂ z = -rowReadout a₂ x from hv]
      simp [gaussianDivergence, gaussianPlus_neg, binEntropy_one_sub]
    have hc : reconstructionMoments a₁ a₂ z 1 = -reconstructionMoments a₁ a₂ x 1 := by
      rw [twoRowCorrelation_eq, twoRowCorrelation_eq,
        show rowReadout a₁ z = rowReadout a₁ x from hu,
        show rowReadout a₂ z = -rowReadout a₂ x from hv, gaussianSignMean_odd, mul_neg]
    obtain ⟨hupper, heq⟩ := twoDualPayoff_optimal a₁ a₂ hP hprice₀ hprice hμ hCμ
    have himprove := hupper z
    rw [← heq x hx] at himprove
    change twoDualPayoff a₁ a₂ b price z ≤ twoDualPayoff a₁ a₂ b price x at himprove
    rw [twoDualPayoff, twoDualPayoff, hA, hc, hp] at himprove
    nlinarith only [himprove, mul_pos hb hq]
  have hae : ∀ᵐ x ∂μ.toMeasure, reconstructionMoments a₁ a₂ x 1 ≤ 0 := by
    filter_upwards [μ.toMeasure.support_mem_ae] with x hx using hpoint x hx
  exact hr.not_ge (by rw [twoOutputCorrelation_eq_integral]; exact integral_nonpos_of_ae hae)

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``compatible_rows_of_det_zero, ``strictMonoOn_logOdds,
      ``twoOutputCorrelation_optimal_nonneg, ``twoOutputCorrelation_optimal_orthogonal_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
