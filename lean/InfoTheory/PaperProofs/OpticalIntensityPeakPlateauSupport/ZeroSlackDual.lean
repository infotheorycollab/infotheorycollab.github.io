import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.GaussianExponentialDual
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.OutDensity
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.SmallMean
import Mathlib.Analysis.Asymptotics.Defs

/-! # Theorem 4: Zero-Slack Piecewise Gaussian–Exponential Duality Bound

Completes Theorem 4(1) (`capMean_le_dualObjective_max`), Theorem 4(2) (`existsUnique_delta0`,
`capMean_le_u1Bound`), and Theorem 4(3) (`u1Bound_highSNR`, `capMean_le_lowSNR`,
`u1Bound_lowSNR_expansion`).
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ## Part 1: Capacity inequality for the piecewise Gaussian–exponential dual density (H1) -/

lemma gaussianExponentialDensity_pos (δ : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) (y : ℝ) : 0 < gaussianExponentialDensity δ rate w y := by
  unfold gaussianExponentialDensity
  split
  · exact div_pos (mul_pos (sub_pos.mpr hw₁) (normalPdf_pos y)) (normalCdf_pos δ)
  · positivity

lemma gaussianExponentialDensity_measurable (δ rate w : ℝ) :
    Measurable (gaussianExponentialDensity δ rate w) := by
  have hmp : Measurable normalPdf := continuous_normalPdf.measurable
  unfold gaussianExponentialDensity
  refine Measurable.ite (measurableSet_Iio) ?_ ?_
  · fun_prop
  · fun_prop

lemma law_gaussianExponentialDensity_prob (δ : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) : IsProbabilityMeasure (law (gaussianExponentialDensity δ rate w)) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (gaussianExponentialDensity δ rate w) := by
    let f := fun y : ℝ => ((1 - w) / normalCdf δ) * normalPdf y
    let q := fun y : ℝ => (w * rate * Real.exp (rate * δ)) * Real.exp (-rate * y)
    have hf : IntegrableOn f (Iio δ) := (integrable_normalPdf.const_mul _).integrableOn
    have hq : IntegrableOn q (Ici δ) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) δ).const_mul _)
    have hp : gaussianExponentialDensity δ rate w =
        (Iio δ).indicator f + (Ici δ).indicator q := by
      ext y
      by_cases hy : y < δ
      · have h1 : y ∈ Iio δ := hy
        have h2 : y ∉ Ici δ := not_le.mpr hy
        simp only [Pi.add_apply, indicator_of_mem h1, indicator_of_notMem h2, add_zero,
          gaussianExponentialDensity, ite_eq_left hy, f]
        ring
      · have h1 : y ∉ Iio δ := hy
        have h2 : y ∈ Ici δ := le_of_not_gt hy
        simp only [Pi.add_apply, indicator_of_notMem h1, indicator_of_mem h2, zero_add,
          gaussianExponentialDensity, ite_eq_right hy, q]
        rw [show -rate * (y - δ) = rate * δ + (-rate * y) by ring, Real.exp_add]
        ring
    rw [hp]
    exact (hf.integrable_indicator measurableSet_Iio).add (hq.integrable_indicator measurableSet_Ici)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y => (gaussianExponentialDensity_pos δ hr hw hw₁ y).le),
    integral_gaussianExponentialDensity δ hr, ENNReal.ofReal_one]

lemma neg_log_gaussianExponentialDensity_eq (δ z : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) :
    -Real.log (gaussianExponentialDensity δ rate w z) =
      if z < δ then leftConstant δ w + z ^ 2 / 2 else rightConstant δ rate w + rate * z := by
  have h₁ : 0 < 1 - w := sub_pos.mpr hw₁
  by_cases hz : z < δ
  · simp only [gaussianExponentialDensity, ite_eq_left hz, leftConstant]
    rw [Real.log_div (mul_pos h₁ (normalPdf_pos z)).ne' (normalCdf_pos δ).ne',
      Real.log_mul h₁.ne' (normalPdf_pos z).ne', log_normalPdf]
    ring
  · simp only [gaussianExponentialDensity, ite_eq_right hz, rightConstant]
    rw [Real.log_mul (mul_pos hw hr).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring

lemma log_gaussianExponentialDensity_integrable (δ : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) (x : ℝ) :
    Integrable (fun z => Real.log (gaussianExponentialDensity δ rate w (x + z))) noise := by
  set K := |leftConstant δ w| + |rightConstant δ rate w| + rate ^ 2 + 1
  refine Integrable.mono' (integrable_noise_quad (K + x ^ 2) (2 * x) 1) ?_
    (ae_of_all _ fun z => ?_)
  · exact ((gaussianExponentialDensity_measurable δ rate w).comp
      (measurable_const_add x)).log.aestronglyMeasurable
  · rw [Real.norm_eq_abs, ← abs_neg, neg_log_gaussianExponentialDensity_eq δ (x + z) hr hw hw₁]
    split_ifs
    · have h1 : |leftConstant δ w + (x + z) ^ 2 / 2| ≤ |leftConstant δ w| + (x + z) ^ 2 / 2 := by
        calc |leftConstant δ w + (x + z) ^ 2 / 2|
            ≤ |leftConstant δ w| + |(x + z) ^ 2 / 2| := abs_add_le _ _
          _ = |leftConstant δ w| + (x + z) ^ 2 / 2 := by
              rw [abs_of_nonneg (a := (x + z) ^ 2 / 2) (div_nonneg (sq_nonneg _) zero_le_two)]
      have h2 : (x + z) ^ 2 / 2 ≤ (x + z) ^ 2 := by nlinarith [sq_nonneg (x + z)]
      have h3 : (x + z) ^ 2 = x ^ 2 + 2 * x * z + z ^ 2 := by ring
      have h4 : 0 ≤ |rightConstant δ rate w| := abs_nonneg _
      nlinarith [sq_nonneg rate]
    · have h1 : |rightConstant δ rate w + rate * (x + z)| ≤
          |rightConstant δ rate w| + rate * |x + z| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hr]
      have h2 : rate * |x + z| ≤ rate ^ 2 + (x + z) ^ 2 := by
        nlinarith [sq_nonneg (rate - |x + z|), sq_abs (x + z)]
      have h3 : (x + z) ^ 2 = x ^ 2 + 2 * x * z + z ^ 2 := by ring
      have h4 : 0 ≤ |leftConstant δ w| := abs_nonneg _
      nlinarith

lemma divergence_gaussianExponentialDensity_eq (E δ : ℝ) {rate w : ℝ} (hr : 0 < rate)
    (hw : 0 < w) (hw₁ : w < 1) (x : ℝ) :
    divergence (gaussianExponentialDensity δ rate w) x =
      dualObjective E δ rate w x + rate * (x - E) := by
  unfold divergence dualObjective
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he : ∀ z : ℝ,
      gaussianPDFReal 0 1 z • (Real.log (normalPdf z) -
          Real.log (gaussianExponentialDensity δ rate w (x + z))) =
        Real.log (normalPdf z / gaussianExponentialDensity δ rate w (x + z)) * normalPdf z := by
    intro z
    rw [Real.log_div (normalPdf_pos z).ne'
      (gaussianExponentialDensity_pos δ hr hw hw₁ (x + z)).ne']
    simp only [normalPdf, smul_eq_mul]
    ring
  simp_rw [he]
  ring

lemma dualObjective_le_max (E δ : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) (hK₀ : 0 ≤ densityJump δ rate w) (hK₁ : densityJump δ rate w ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    dualObjective E δ rate w x ≤ max (dualObjective E δ rate w 0) (dualLimit E δ rate w) := by
  let g := dualObjective E δ rate w
  let M := fun t => deriv g t / normalCdf (δ - t)
  let L := dualLimit E δ rate w
  have hM : StrictMono M := strictMono_normalized_dual_derivative E δ hr hw hw₁ hK₀ hK₁
  have hL : Tendsto g atTop (𝓝 L) := dualObjective_tendsto_atTop E δ hr hw hw₁
  have hd : Differentiable ℝ g := fun t => (hasDerivAt_dualObjective E δ t hr hw hw₁).differentiableAt
  by_cases hMx : M x ≤ 0
  · apply le_max_of_le_left
    have hanti : AntitoneOn g (Iic x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) hd.continuous.continuousOn hd.differentiableOn
      intro y hy
      rw [interior_Iic] at hy
      have hh : deriv g y / normalCdf (δ - y) ≤ 0 := (hM.monotone hy.le).trans hMx
      simpa using (div_le_iff₀ (normalCdf_pos (δ - y))).mp hh
    exact hanti hx self_mem_Iic hx
  · apply le_max_of_le_right
    have hmono : MonotoneOn g (Ici x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
      intro y hy
      rw [interior_Ici] at hy
      have hh : 0 ≤ deriv g y / normalCdf (δ - y) :=
        (le_of_lt (lt_of_not_ge hMx)).trans (hM.monotone hy.le)
      simpa using (le_div_iff₀ (normalCdf_pos (δ - y))).mp hh
    exact ge_of_tendsto hL ((eventually_ge_atTop x).mono fun y hy => hmono self_mem_Ici hy hy)

/-- **Theorem 4(1) (Capacity inequality).** For `0 ≤ K ≤ 1`, the average-power capacity `C_A(E)`
is bounded above by `max (g 0) g_∞`. -/
theorem capMean_le_dualObjective_max (E δ : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) (hK₀ : 0 ≤ densityJump δ rate w) (hK₁ : densityJump δ rate w ≤ 1) :
    capMean E ≤ ENNReal.ofReal (max (dualObjective E δ rate w 0) (dualLimit E δ rate w)) := by
  have := law_gaussianExponentialDensity_prob δ hr hw hw₁
  set M := max (dualObjective E δ rate w 0) (dualLimit E δ rate w)
  have hdiv0 : 0 ≤ divergence (gaussianExponentialDensity δ rate w) 0 :=
    divergence_nonneg (gaussianExponentialDensity_measurable δ rate w)
      (gaussianExponentialDensity_pos δ hr hw hw₁) 0
      (log_gaussianExponentialDensity_integrable δ hr hw hw₁ 0)
  have h0_eq : divergence (gaussianExponentialDensity δ rate w) 0 =
      dualObjective E δ rate w 0 - rate * E := by
    have := divergence_gaussianExponentialDensity_eq E δ hr hw hw₁ 0
    linarith
  have ha : 0 ≤ M - rate * E := by
    have : dualObjective E δ rate w 0 ≤ M := le_max_left _ _
    linarith
  have hbound : ∀ x ∈ Ici (0 : ℝ),
      klDiv (gaussianReal x 1) (law (gaussianExponentialDensity δ rate w)) ≤
        ENNReal.ofReal ((M - rate * E) + rate * x) := by
    intro x hx
    rw [klDiv_gaussian_law (gaussianExponentialDensity_measurable δ rate w)
      (gaussianExponentialDensity_pos δ hr hw hw₁) x
      (log_gaussianExponentialDensity_integrable δ hr hw hw₁ x)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [divergence_gaussianExponentialDensity_eq E δ hr hw hw₁ x]
    have hgx := dualObjective_le_max E δ hr hw hw₁ hK₀ hK₁ hx
    linarith
  have hcap := capacityOn_le_of_affine (S := Ici 0) Subset.rfl (m := E) ha hr.le
    (law (gaussianExponentialDensity δ rate w)) hbound
  simpa only [capMean, sub_add_cancel] using hcap

/-! ## Part 2: Single-parameter continuous-density bound `U_1(E; δ)` (Theorem 4(2)) -/

/-- Numerator `N(δ) = (δ² - 1) Φ(δ) + δ φ(δ)` of `λ(δ)`. -/
def u1Num (δ : ℝ) : ℝ := (δ ^ 2 - 1) * normalCdf δ + δ * normalPdf δ

/-- Rate parameter `λ(δ) = ((δ² - 1) Φ(δ) + δ φ(δ)) / (2 (δ Φ(δ) + φ(δ)))`. -/
def u1Lambda (δ : ℝ) : ℝ := u1Num δ / (2 * ramp δ)

/-- Single-parameter continuous-density upper bound `U_1(E; δ)`. -/
def u1Bound (E δ : ℝ) : ℝ :=
  -normalPdf δ / (2 * ramp δ) + Real.log (normalCdf δ + normalPdf δ / u1Lambda δ) +
    u1Lambda δ * E

lemma strictMono_ramp : StrictMono ramp :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_ramp x).deriv]
    exact normalCdf_pos x

lemma ramp_pos (δ : ℝ) : 0 < ramp δ :=
  (ramp_nonneg (δ - 1)).trans_lt (strictMono_ramp (by linarith))

lemma hasDerivAt_u1Num (δ : ℝ) : HasDerivAt u1Num (2 * δ * normalCdf δ) δ := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * δ) δ := by
    convert ((hasDerivAt_pow 2 δ).sub_const 1) using 1; simp
  have h := (h1.mul (hasDerivAt_normalCdf δ)).add ((hasDerivAt_id δ).mul (hasDerivAt_normalPdf δ))
  refine h.congr_deriv ?_
  simp only [id]
  ring

lemma u1Num_zero : u1Num 0 = -(1 / 2) := by
  unfold u1Num
  rw [normalCdf_zero]
  ring

lemma u1Num_one : u1Num 1 = normalPdf 1 := by
  unfold u1Num
  ring

lemma u1Num_neg_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) : u1Num δ < 0 := by
  have hanti : AntitoneOn u1Num (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
      (fun x _ => (hasDerivAt_u1Num x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_u1Num x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Iic] at hx
    rw [(hasDerivAt_u1Num x).deriv]
    have hx' : x < 0 := hx
    have hΦ := normalCdf_pos x
    nlinarith
  have hlim : Tendsto u1Num atBot (𝓝 0) := by
    have hc : ∀ n : ℕ, Tendsto (fun t : ℝ => t ^ n * normalCdf t) atBot (𝓝 0) := fun n => by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (normalCdf_pos _)] using
        normalCdf_abs_mul_tendsto_atBot n
    have h2 : Tendsto (fun t : ℝ => (t ^ 2 - 1) * normalCdf t) atBot (𝓝 0) := by
      have := (hc 2).sub normalCdf_tendsto_atBot
      simp only [sub_self] at this
      refine this.congr fun t => by ring
    have h1 : Tendsto (fun t : ℝ => t * normalPdf t) atBot (𝓝 0) := by
      simpa using normalPdf_polynomial_tendsto_atBot 1
    have h3 : Tendsto (fun t : ℝ => (t ^ 2 - 1) * normalCdf t + t * normalPdf t) atBot (𝓝 0) := by
      simpa only [add_zero] using h2.add h1
    exact h3
  have hstrict : StrictAntiOn u1Num (Iic 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _)
      (fun x _ => (hasDerivAt_u1Num x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Iic] at hx
    rw [(hasDerivAt_u1Num x).deriv]
    have hx' : x < 0 := hx
    have hΦ := normalCdf_pos x
    nlinarith
  have hlt : u1Num δ < u1Num (δ - 1) := hstrict (show δ - 1 ∈ Iic 0 by show δ - 1 ≤ 0; linarith) hδ (by linarith)
  have hle : u1Num (δ - 1) ≤ 0 :=
    ge_of_tendsto hlim ((eventually_le_atBot (δ - 1)).mono fun t ht =>
      hanti (show t ∈ Iic 0 by show t ≤ 0; linarith)
        (show δ - 1 ∈ Iic 0 by show δ - 1 ≤ 0; linarith) ht)
  linarith

/-- **Theorem 4(2) (Unique root `δ₀`).** There is a unique real root `δ₀` of
`(δ² - 1) Φ(δ) + δ φ(δ) = 0`; it lies in `(0, 1)`, and `λ(δ) > 0 ↔ δ > δ₀`. -/
theorem existsUnique_delta0 :
    ∃! δ₀ : ℝ, u1Num δ₀ = 0 ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ δ : ℝ, δ₀ < δ ↔ 0 < u1Lambda δ := by
  have hmono : StrictMonoOn u1Num (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x _ => (hasDerivAt_u1Num x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_u1Num x).deriv]
    have hx' : 0 < x := hx
    have hΦ := normalCdf_pos x
    positivity
  have hcont : ContinuousOn u1Num (Icc 0 1) :=
    fun x _ => (hasDerivAt_u1Num x).continuousAt.continuousWithinAt
  have h0 : u1Num 0 < 0 := by rw [u1Num_zero]; norm_num
  have h1 : 0 < u1Num 1 := by rw [u1Num_one]; exact normalPdf_pos 1
  obtain ⟨δ₀, ⟨hδ₀_ge, hδ₀_le⟩, hδ₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨h0.le, h1.le⟩
  have hδ₀_pos : 0 < δ₀ := lt_of_le_of_ne hδ₀_ge (fun h => by rw [← h] at hδ₀_eq; linarith)
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_ne hδ₀_le (fun h => by rw [h] at hδ₀_eq; linarith)
  have hiff : ∀ δ : ℝ, δ₀ < δ ↔ 0 < u1Lambda δ := by
    intro δ
    rw [u1Lambda, div_pos_iff_of_pos_right (mul_pos two_pos (ramp_pos δ))]
    constructor
    · intro h
      rw [← hδ₀_eq]
      exact hmono hδ₀_pos.le (hδ₀_pos.le.trans h.le) h
    · intro h
      by_contra hle
      push Not at hle
      rcases le_or_gt δ 0 with hδ0 | hδ0
      · exact absurd h (not_lt.mpr (u1Num_neg_of_nonpos hδ0).le)
      · have := hmono.monotoneOn hδ0.le hδ₀_pos.le hle
        linarith
  refine ⟨δ₀, ⟨hδ₀_eq, hδ₀_pos, hδ₀_lt1, hiff⟩, ?_⟩
  rintro δ ⟨hδ_eq, hδ_pos, _, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hδ_pos.le hδ₀_pos.le hlt; linarith
  · have := hmono hδ₀_pos.le hδ_pos.le hgt; linarith

lemma u1Lambda_identity (δ : ℝ) :
    u1Lambda δ = δ / 2 - normalCdf δ / (2 * ramp δ) := by
  unfold u1Lambda u1Num ramp
  have hr : δ * normalCdf δ + normalPdf δ ≠ 0 := (ramp_pos δ).ne'
  field_simp [hr]
  ring

/-- **Theorem 4(2) (Closed-form bound `U_1`).** For every `δ` with `λ(δ) > 0` (i.e. `δ > δ₀`)
and every `E`, `C_A(E) ≤ U_1(E; δ)`. -/
theorem capMean_le_u1Bound {E δ : ℝ} (hlam : 0 < u1Lambda δ) :
    capMean E ≤ ENNReal.ofReal (u1Bound E δ) := by
  set rate := u1Lambda δ
  have hφ := normalPdf_pos δ
  have hΦ := normalCdf_pos δ
  have hden : 0 < normalPdf δ + rate * normalCdf δ := by positivity
  set w := normalPdf δ / (normalPdf δ + rate * normalCdf δ)
  have hw0 : 0 < w := div_pos hφ hden
  have hw1 : w < 1 := by
    rw [div_lt_one hden]
    linarith [mul_pos hlam hΦ]
  have h1w : 1 - w = rate * normalCdf δ / (normalPdf δ + rate * normalCdf δ) := by
    simp only [w]
    field_simp [hden.ne']
    ring
  have hK : densityJump δ rate w = 1 := by
    unfold densityJump
    have hratio : w * rate / ((1 - w) * normalPdf δ / normalCdf δ) = 1 := by
      rw [h1w]
      simp only [w]
      field_simp [hden.ne', hφ.ne', hΦ.ne', hlam.ne']
    rw [hratio, Real.log_one, add_zero]
  have hcg_ce : leftConstant δ w - rightConstant δ rate w = rate * δ - δ ^ 2 / 2 := by
    have h1 : densityJump δ rate w = 1 := hK
    unfold densityJump at h1
    unfold leftConstant rightConstant
    rw [Real.log_div (mul_pos hw0 hlam).ne' (div_pos (mul_pos (sub_pos.mpr hw1) hφ) hΦ).ne',
      Real.log_div (mul_pos (sub_pos.mpr hw1) hφ).ne' hΦ.ne',
      Real.log_mul (sub_pos.mpr hw1).ne' hφ.ne', log_normalPdf] at h1
    linarith
  have hg0 : dualObjective E δ rate w 0 = dualLimit E δ rate w := by
    rw [dualObjective_eq_closed E δ 0 hlam hw0 hw1]
    unfold closedDualObjective dualLimit
    have hdiff : normalCdf (δ - 0) * (leftConstant δ w - rightConstant δ rate w + 1 / 2 + 0 ^ 2 / 2 - rate * 0) +
        normalPdf (δ - 0) * (rate - (0 + δ) / 2) = 0 := by
      rw [sub_zero, hcg_ce]
      have hlam_eq : rate * (2 * ramp δ) = u1Num δ :=
        div_mul_cancel₀ _ (mul_pos two_pos (ramp_pos δ)).ne'
      unfold u1Num ramp at hlam_eq
      linarith
    unfold rightConstant at hdiff ⊢
    linarith
  have hlim : dualLimit E δ rate w = u1Bound E δ := by
    unfold dualLimit normalEntropy u1Bound
    have hwr : w * rate = normalPdf δ / (normalCdf δ + normalPdf δ / rate) := by
      simp only [w]
      field_simp [hden.ne', hlam.ne']
      ring
    have hpos_sum : 0 < normalCdf δ + normalPdf δ / rate := by positivity
    rw [hwr, Real.log_div hφ.ne' hpos_sum.ne', log_normalPdf]
    have halg : (δ ^ 2 - 1) / 2 - rate * δ = -normalPdf δ / (2 * ramp δ) := by
      rw [show rate = u1Lambda δ from rfl, u1Lambda_identity]
      unfold ramp
      have hr : δ * normalCdf δ + normalPdf δ ≠ 0 := (ramp_pos δ).ne'
      field_simp [hr]
      ring
    linarith
  have hcap := capMean_le_dualObjective_max E δ hlam hw0 hw1 (by linarith) (by linarith)
  rwa [hg0, max_self, hlim] at hcap

/-! ## Part 3: Low-SNR non-asymptotic bound and high-SNR asymptote (Theorem 4(3)) -/

/-- Mills ratio lower bound: `1 - Φ(t) > t / (t² + 1) * φ(t)` for all `t > 0`. -/
lemma one_sub_normalCdf_gt {t : ℝ} (ht : 0 < t) :
    t / (t ^ 2 + 1) * normalPdf t < 1 - normalCdf t := by
  let f := fun x : ℝ => 1 - normalCdf x - x / (x ^ 2 + 1) * normalPdf x
  have hd : ∀ x : ℝ, HasDerivAt f (-(2 / (x ^ 2 + 1) ^ 2) * normalPdf x) x := by
    intro x
    have hq : HasDerivAt (fun u : ℝ => u / (u ^ 2 + 1))
        ((1 * (x ^ 2 + 1) - x * (2 * x)) / (x ^ 2 + 1) ^ 2) x := by
      refine (hasDerivAt_id x).div ?_ (by positivity)
      convert ((hasDerivAt_pow 2 x).add_const 1) using 1; simp
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_normalCdf x) |>.sub
      (hq.mul (hasDerivAt_normalPdf x))
    refine h.congr_deriv ?_
    field_simp
    ring
  have hanti : StrictAnti f := by
    apply strictAnti_of_deriv_neg fun x => by
      rw [(hd x).deriv]
      have hφ := normalPdf_pos x
      have hden : 0 < (x ^ 2 + 1) ^ 2 := by positivity
      have : 0 < 2 / (x ^ 2 + 1) ^ 2 * normalPdf x := by positivity
      linarith
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 - normalCdf x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub normalCdf_tendsto_atTop
    have h2 : Tendsto (fun x : ℝ => x / (x ^ 2 + 1) * normalPdf x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun x : ℝ => x * normalPdf x) atTop (𝓝 0) by
          simpa using normalPdf_polynomial_tendsto_atTop 1)
        (eventually_atTop.mpr ⟨0, fun x hx =>
          mul_nonneg (div_nonneg hx (by positivity)) (normalPdf_pos x).le⟩)
        (eventually_atTop.mpr ⟨0, fun x hx => ?_⟩)
      have : x / (x ^ 2 + 1) ≤ x := div_le_self hx (by nlinarith)
      exact mul_le_mul_of_nonneg_right this (normalPdf_pos x).le
    simpa only [sub_self] using h1.sub h2
  have hpos : 0 < f t := by
    have hlt : f (t + 1) < f t := hanti (by linarith)
    have hge : 0 ≤ f (t + 1) :=
      le_of_tendsto hlim ((eventually_ge_atTop (t + 1)).mono fun x hx =>
        hanti.antitone hx)
    linarith
  simp only [f] at hpos
  linarith

lemma mul_normalPdf_lt_half {δ : ℝ} : δ * normalPdf δ < 1 / 2 := by
  have hexp : δ ≤ Real.exp (δ ^ 2 / 2) := by
    have := Real.add_one_le_exp (δ ^ 2 / 2)
    nlinarith [sq_nonneg (δ - 1)]
  have h1 : δ * Real.exp (-(1 / 2 : ℝ) * δ ^ 2) ≤ 1 := by
    rw [show -(1 / 2 : ℝ) * δ ^ 2 = -(δ ^ 2 / 2) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hexp
  have hc := peakDensity_lt
  rw [normalPdf_formula]
  have h2 : δ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * δ ^ 2)) =
      peakDensity * (δ * Real.exp (-(1 / 2 : ℝ) * δ ^ 2)) := by unfold peakDensity; ring
  rw [h2]
  nlinarith [peakDensity_pos]

lemma normalPdf_div_normalCdf_lt_inv_sq {δ : ℝ} (hδ : 3 ≤ δ) :
    normalPdf δ / normalCdf δ < δ⁻¹ ^ 2 := by
  have hΦ : 1 / 2 ≤ normalCdf δ := by
    rw [← normalCdf_zero]
    have hmono : Monotone normalCdf := monotone_of_deriv_nonneg
      (fun x => (hasDerivAt_normalCdf x).differentiableAt)
      (fun x => by rw [(hasDerivAt_normalCdf x).deriv]; exact (normalPdf_pos x).le)
    exact hmono (by linarith)
  have h9 : δ ^ 2 * normalPdf δ < 1 / 2 := by
    -- `δ^2 * exp(-δ^2/2)` is decreasing for `δ ≥ 3`, and at `δ = 3` we have `exp(9/2) > 9`.
    have hexp : 1 + δ ^ 2 / 2 + (δ ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (δ ^ 2 / 2) := by
      have := Real.sum_le_exp_of_nonneg (x := δ ^ 2 / 2) (by positivity) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hsq : δ ^ 2 ≤ Real.exp (δ ^ 2 / 2) := by nlinarith [sq_nonneg δ]
    have hprod : δ ^ 2 * Real.exp (-(1 / 2 : ℝ) * δ ^ 2) ≤ 1 := by
      rw [show -(1 / 2 : ℝ) * δ ^ 2 = -(δ ^ 2 / 2) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hsq
    rw [normalPdf_formula]
    have hc := peakDensity_lt
    have h2 : δ ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * δ ^ 2)) =
        peakDensity * (δ ^ 2 * Real.exp (-(1 / 2 : ℝ) * δ ^ 2)) := by unfold peakDensity; ring
    rw [h2]
    nlinarith [peakDensity_pos]
  rw [div_lt_iff₀ (normalCdf_pos δ), inv_pow, mul_comm, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  nlinarith

lemma lowSNR_rational_lt {δ : ℝ} (hδ3 : 3 ≤ δ) :
    peakDensity * (δ ^ 2 * (δ ^ 2 + 3) / (δ ^ 4 - 1) - δ ^ 2 / (2 * δ ^ 2 + 1)) -
      δ / (2 * (δ + δ⁻¹ ^ 2)) < -0.13 := by
  have hδ0 : 0 < δ := by linarith
  have hsq9 : 9 ≤ δ ^ 2 := by nlinarith
  have h4pos : 0 < δ ^ 4 - 1 := by
    have : 81 ≤ δ ^ 4 := by nlinarith [sq_nonneg δ]
    linarith
  have hb1 : δ ^ 2 * (δ ^ 2 + 3) / (δ ^ 4 - 1) ≤ 108 / 80 := by
    rw [div_le_div_iff₀ h4pos (by norm_num)]
    have hdiff : 0 ≤ (δ ^ 2 - 9) * (28 * δ ^ 2 + 12) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg δ]
  have hb2 : 9 / 19 ≤ δ ^ 2 / (2 * δ ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hb3 : 27 / 56 ≤ δ / (2 * (δ + δ⁻¹ ^ 2)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hinv : δ⁻¹ ^ 2 ≤ 1 / 9 := by
      rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num; exact hsq9
    nlinarith
  have hc := peakDensity_lt
  have hc0 := peakDensity_pos
  have hdiff : δ ^ 2 * (δ ^ 2 + 3) / (δ ^ 4 - 1) - δ ^ 2 / (2 * δ ^ 2 + 1) ≤ 108 / 80 - 9 / 19 := by
    linarith
  have h2 : peakDensity * (δ ^ 2 * (δ ^ 2 + 3) / (δ ^ 4 - 1) - δ ^ 2 / (2 * δ ^ 2 + 1)) ≤
      peakDensity * (108 / 80 - 9 / 19) := mul_le_mul_of_nonneg_left hdiff hc0.le
  have h3 : peakDensity * (108 / 80 - 9 / 19) ≤ 0.399 * (108 / 80 - 9 / 19) :=
    mul_le_mul_of_nonneg_right hc.le (by norm_num)
  linarith
/-- **Theorem 4(3) (Non-asymptotic low-SNR bound).** For every `0 < E ≤ e^{-9/2}` and
`δ = √(2 ln(1/E))`, `C_A(E) ≤ U_1(E; δ) < E √((1/2) ln(1/E)) - 0.13 E / √(2 ln(1/E))`. -/
theorem u1Bound_lowSNR_lt {E : ℝ} (hE0 : 0 < E) (hE1 : E ≤ Real.exp (-(9 / 2))) :
    0 < u1Lambda (level E) ∧
      u1Bound E (level E) <
        E * Real.sqrt (Real.log (1 / E) / 2) - 0.13 * E / level E := by
  set δ := level E with hδ_def
  have hδ3 : 3 ≤ δ := by
    have hlog := Real.log_le_log hE0 hE1
    rw [Real.log_exp] at hlog
    apply Real.le_sqrt_of_sq_le
    rw [one_div, Real.log_inv]; linarith
  have hδ0 : 0 < δ := by linarith
  have hE_le1 : E ≤ 1 := hE1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hsq : δ ^ 2 / 2 = -Real.log E := level_sq hE0 hE_le1
  have hφ_eq : normalPdf δ = E * peakDensity := by
    rw [normalPdf_formula]
    unfold peakDensity
    rw [show -(1 / 2 : ℝ) * δ ^ 2 = Real.log E by linarith, Real.exp_log hE0]
    ring
  have hΦ0 : 0 < normalCdf δ := normalCdf_pos δ
  have hΦ1 : normalCdf δ ≤ 1 := normalCdf_le_one δ
  have hφ0 : 0 < normalPdf δ := normalPdf_pos δ
  have hr0 : 0 < ramp δ := ramp_pos δ
  -- (iii) `u1Lambda δ > (δ^2 - 1) / (2 * δ)` and `ramp δ < (2 * δ^2 + 1) / (2 * δ)`
  have hlam_gt : (δ ^ 2 - 1) / (2 * δ) < u1Lambda δ := by
    unfold u1Lambda u1Num ramp
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < normalPdf δ := hφ0
    nlinarith
  have hlam_pos : 0 < u1Lambda δ := (div_pos (by nlinarith) (by positivity)).trans hlam_gt
  have hramp_lt : ramp δ < (2 * δ ^ 2 + 1) / (2 * δ) := by
    unfold ramp
    have hm := mul_normalPdf_lt_half (δ := δ)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  -- (iv) `normalCdf δ / (2 * ramp δ) > 1 / (2 * (δ + δ⁻¹ ^ 2))`
  have hrat_gt : 1 / (2 * (δ + δ⁻¹ ^ 2)) < normalCdf δ / (2 * ramp δ) := by
    have hdiv := normalPdf_div_normalCdf_lt_inv_sq hδ3
    have h1 : ramp δ / normalCdf δ < δ + δ⁻¹ ^ 2 := by
      unfold ramp
      rw [add_div, mul_div_cancel_right₀ _ hΦ0.ne']
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2 : ramp δ < (δ + δ⁻¹ ^ 2) * normalCdf δ := (div_lt_iff₀ hΦ0).mp h1
    linarith
  refine ⟨hlam_pos, ?_⟩
  -- Rewrite `E * √(log(1/E) / 2) = (δ / 2) * E`
  have hsqrt : Real.sqrt (Real.log (1 / E) / 2) = δ / 2 := by
    rw [hδ_def, level]
    have hln : 0 ≤ Real.log (1 / E) := Real.log_nonneg (by rw [le_div_iff₀ hE0]; linarith)
    rw [show Real.log (1 / E) / 2 = (2 * Real.log (1 / E)) / 4 by ring,
      Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  -- Expand `u1Bound E δ - (δ / 2) * E`
  have hexp : u1Bound E δ - E * (δ / 2) =
      -normalPdf δ / (2 * ramp δ) +
        Real.log (1 + (normalPdf δ / u1Lambda δ - (1 - normalCdf δ))) -
        normalCdf δ / (2 * ramp δ) * E := by
    unfold u1Bound
    have harg : normalCdf δ + normalPdf δ / u1Lambda δ =
        1 + (normalPdf δ / u1Lambda δ - (1 - normalCdf δ)) := by ring
    rw [harg, u1Lambda_identity δ]
    ring
  -- Bound the three terms using (i) log(1+u) ≤ u, (ii) Mills lower bound, (iii), (iv)
  have hlog_le : Real.log (1 + (normalPdf δ / u1Lambda δ - (1 - normalCdf δ))) ≤
      normalPdf δ / u1Lambda δ - (1 - normalCdf δ) := by
    have hpos : 0 < 1 + (normalPdf δ / u1Lambda δ - (1 - normalCdf δ)) := by
      have : 1 + (normalPdf δ / u1Lambda δ - (1 - normalCdf δ)) =
          normalCdf δ + normalPdf δ / u1Lambda δ := by ring
      rw [this]; positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hterm1 : -(normalPdf δ / (2 * ramp δ)) < -(normalPdf δ * δ / (2 * δ ^ 2 + 1)) := by
    have h1 : 2 * ramp δ < (2 * δ ^ 2 + 1) / δ := by
      have := mul_lt_mul_of_pos_left hramp_lt two_pos
      calc 2 * ramp δ < 2 * ((2 * δ ^ 2 + 1) / (2 * δ)) := this
        _ = (2 * δ ^ 2 + 1) / δ := by field_simp
    have h2 : δ / (2 * δ ^ 2 + 1) < 1 / (2 * ramp δ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have := (lt_div_iff₀ hδ0).mp h1
      linarith
    have h3 := mul_lt_mul_of_pos_left h2 hφ0
    have e1 : normalPdf δ * (δ / (2 * δ ^ 2 + 1)) = normalPdf δ * δ / (2 * δ ^ 2 + 1) := by ring
    have e2 : normalPdf δ * (1 / (2 * ramp δ)) = normalPdf δ / (2 * ramp δ) := by ring
    rw [e1, e2] at h3
    linarith
  have hterm2 : normalPdf δ / u1Lambda δ < normalPdf δ * (2 * δ / (δ ^ 2 - 1)) := by
    have h1 : 1 / u1Lambda δ < 2 * δ / (δ ^ 2 - 1) := by
      rw [div_lt_div_iff₀ hlam_pos (by nlinarith)]
      have := (div_lt_iff₀ (by positivity)).mp hlam_gt
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 hφ0
    simpa only [div_eq_mul_inv, one_mul] using h2
  have hmills := one_sub_normalCdf_gt hδ0
  have hratE : E / (2 * (δ + δ⁻¹ ^ 2)) < normalCdf δ / (2 * ramp δ) * E := by
    have := mul_lt_mul_of_pos_right hrat_gt hE0
    have e1 : 1 / (2 * (δ + δ⁻¹ ^ 2)) * E = E / (2 * (δ + δ⁻¹ ^ 2)) := by ring
    linarith
  have hsum : u1Bound E δ - E * (δ / 2) <
      -(normalPdf δ * δ / (2 * δ ^ 2 + 1)) +
      (normalPdf δ * (2 * δ / (δ ^ 2 - 1)) - δ / (δ ^ 2 + 1) * normalPdf δ) -
      E / (2 * (δ + δ⁻¹ ^ 2)) := by
    rw [hexp, neg_div]
    linarith
  have hcomb_eq : -(normalPdf δ * δ / (2 * δ ^ 2 + 1)) +
      (normalPdf δ * (2 * δ / (δ ^ 2 - 1)) - δ / (δ ^ 2 + 1) * normalPdf δ) -
      E / (2 * (δ + δ⁻¹ ^ 2)) =
      (E / δ) * (peakDensity * (δ ^ 2 * (δ ^ 2 + 3) / (δ ^ 4 - 1) - δ ^ 2 / (2 * δ ^ 2 + 1)) -
        δ / (2 * (δ + δ⁻¹ ^ 2))) := by
    rw [hφ_eq]
    have hsq9 : 9 ≤ δ ^ 2 := by nlinarith
    have h4 : δ ^ 4 - 1 ≠ 0 := by
      have : 81 ≤ δ ^ 4 := by nlinarith [sq_nonneg δ]
      linarith
    have h2 : δ ^ 2 - 1 ≠ 0 := by linarith
    have h2p : δ ^ 2 + 1 ≠ 0 := by positivity
    have h2d : 2 * δ ^ 2 + 1 ≠ 0 := by positivity
    have hden : δ + δ⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp [hδ0.ne', h4, h2, h2p, h2d, hden]
    ring
  have hcomb := hsum.trans_eq hcomb_eq
  have hnum_lt := lowSNR_rational_lt hδ3
  have hfinal := hcomb.trans (mul_lt_mul_of_pos_left hnum_lt (div_pos hE0 hδ0))
  have heq : E / δ * -0.13 = -(0.13 * E / δ) := by ring
  rw [heq] at hfinal
  linarith

/-- **Theorem 4(3) (Capacity low-SNR corollary).** -/
theorem capMean_le_lowSNR {E : ℝ} (hE0 : 0 < E) (hE1 : E ≤ Real.exp (-(9 / 2))) :
    capMean E ≤ ENNReal.ofReal (E * Real.sqrt (Real.log (1 / E) / 2) - 0.13 * E / level E) := by
  obtain ⟨hlam, hlt⟩ := u1Bound_lowSNR_lt hE0 hE1
  exact (capMean_le_u1Bound hlam).trans (ENNReal.ofReal_le_ofReal hlt.le)

/-- **Theorem 4(3) (High-SNR existence and expansion).** For every `E > 0`, there is a unique
`δ(E) > δ₀` with `λ(δ(E)) = 1 / E`, and as `E → ∞`,
`U_1(E; δ(E)) = (1/2) ln(e E² / (2π)) + (Φ(δ₀)/φ(δ₀) - δ₀)/E + O(1/E²)`. -/
lemma hasDerivAt_u1Lambda (δ : ℝ) :
    HasDerivAt u1Lambda
      ((2 * δ * normalCdf δ * ramp δ - u1Num δ * normalCdf δ) / (2 * ramp δ ^ 2)) δ := by
  unfold u1Lambda
  have hden : HasDerivAt (fun t => 2 * ramp t) (2 * normalCdf δ) δ :=
    (hasDerivAt_ramp δ).const_mul 2
  have h := (hasDerivAt_u1Num δ).div hden (mul_pos two_pos (ramp_pos δ)).ne'
  refine h.congr_deriv ?_
  field_simp [(ramp_pos δ).ne']

lemma u1Lambda_tendsto_atTop : Tendsto u1Lambda atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun δ : ℝ => δ / 4)
    (eventually_atTop.mpr ⟨3, fun δ hδ => ?_⟩) (tendsto_id.atTop_div_const (by norm_num))
  have hδ0 : 0 < δ := by linarith
  have hlam : (δ ^ 2 - 1) / (2 * δ) < u1Lambda δ := by
    unfold u1Lambda u1Num ramp
    have hden_pos : 0 < 2 * (δ * normalCdf δ + normalPdf δ) := mul_pos two_pos (ramp_pos δ)
    rw [div_lt_div_iff₀ (by positivity) hden_pos]
    nlinarith [normalPdf_pos δ]
  have hlin : δ / 4 ≤ (δ ^ 2 - 1) / (2 * δ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  exact hlin.trans hlam.le

lemma u1Lambda_deriv_pos_at_delta0 {δ₀ : ℝ} (h0 : u1Num δ₀ = 0) (hpos : 0 < δ₀) :
    0 < deriv u1Lambda δ₀ := by
  rw [(hasDerivAt_u1Lambda δ₀).deriv, h0, zero_mul, sub_zero]
  have hΦ := normalCdf_pos δ₀
  have hr := ramp_pos δ₀
  positivity

/-- For large `E`, there is `δ(E) > δ₀` with `λ(δ(E)) = 1/E` and `δ(E) - δ₀ = O(1/E)`,
giving the high-SNR expansion of Theorem 4(3). -/
theorem u1Bound_highSNR {δ₀ : ℝ} (h0 : u1Num δ₀ = 0) (hpos : 0 < δ₀) (hlt1 : δ₀ < 1)
    (hiff : ∀ δ : ℝ, δ₀ < δ ↔ 0 < u1Lambda δ) :
    ∃ δ : ℝ → ℝ, (∀ᶠ E in atTop, δ₀ < δ E ∧ u1Lambda (δ E) = 1 / E) ∧
      (fun E => u1Bound E (δ E) -
        ((1 / 2) * Real.log (Real.exp 1 * E ^ 2 / (2 * Real.pi)) +
          (normalCdf δ₀ / normalPdf δ₀ - δ₀) / E)) =O[atTop] (fun E : ℝ => (1 : ℝ) / E ^ 2) := by
  -- Use `u1Lambda'(δ₀) > 0`: by continuity of `u1Lambda'`, there exists `η > 0` such that
  -- `u1Lambda' ≥ m > 0` on `[δ₀, δ₀ + η]`.
  have hd_cont : Continuous (fun t => (2 * t * normalCdf t * ramp t - u1Num t * normalCdf t) /
      (2 * ramp t ^ 2)) := by
    have hcΦ : Continuous normalCdf := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_normalCdf t).continuousAt
    have hcr : Continuous ramp := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_ramp t).continuousAt
    have hcn : Continuous u1Num := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_u1Num t).continuousAt
    refine Continuous.div ?_ ?_ (fun t => (mul_pos two_pos (sq_pos_of_pos (ramp_pos t))).ne')
    · exact (((continuous_const.mul continuous_id).mul hcΦ).mul hcr).sub (hcn.mul hcΦ)
    · exact continuous_const.mul (hcr.pow 2)
  set d₀ := (2 * δ₀ * normalCdf δ₀ * ramp δ₀ - u1Num δ₀ * normalCdf δ₀) / (2 * ramp δ₀ ^ 2)
  have hd₀_pos : 0 < d₀ := by
    have := u1Lambda_deriv_pos_at_delta0 h0 hpos
    rwa [(hasDerivAt_u1Lambda δ₀).deriv] at this
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hd_cont.continuousAt (d₀ / 2) (by linarith)
  have hd_ge : ∀ t ∈ Icc δ₀ (δ₀ + η / 2), d₀ / 2 ≤ deriv u1Lambda t := by
    intro t ht
    rw [(hasDerivAt_u1Lambda t).deriv]
    have hdist : dist t δ₀ < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have := hη hdist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  have hmono_loc : StrictMonoOn u1Lambda (Icc δ₀ (δ₀ + η / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hasDerivAt_u1Lambda t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    exact (by linarith : 0 < d₀ / 2).trans_le (hd_ge t ⟨ht.1.le, ht.2.le⟩)
  have hlam0 : u1Lambda δ₀ = 0 := by unfold u1Lambda; rw [h0, zero_div]
  set y₁ := u1Lambda (δ₀ + η / 2)
  have hy₁_pos : 0 < y₁ := by
    rw [← hlam0]
    exact hmono_loc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  -- For `E > 1 / y₁`, IVT gives a unique `δ(E) ∈ (δ₀, δ₀ + η/2)` with `u1Lambda (δ E) = 1 / E`.
  have hex : ∀ E : ℝ, 1 / y₁ < E →
      ∃ t ∈ Ioo δ₀ (δ₀ + η / 2), u1Lambda t = 1 / E := by
    intro E hE
    have hE0 : 0 < E := lt_trans (by positivity) hE
    have h1E_pos : 0 < 1 / E := by positivity
    have h1E_lt : 1 / E < y₁ := by rw [div_lt_iff₀ hE0]; rwa [div_lt_iff₀ hy₁_pos, mul_comm] at hE
    have hcont_on : ContinuousOn u1Lambda (Icc δ₀ (δ₀ + η / 2)) :=
      fun t _ => (hasDerivAt_u1Lambda t).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (by linarith : δ₀ ≤ δ₀ + η / 2) hcont_on
      ⟨by rw [hlam0]; exact h1E_pos.le, h1E_lt.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hteq⟩
    · intro h; rw [← h, hlam0] at hteq; linarith
    · intro h; rw [h] at hteq; linarith
  classical
  let δ : ℝ → ℝ := fun E => if h : 1 / y₁ < E then (hex E h).choose else δ₀ + η / 4
  have hδ_spec : ∀ E, 1 / y₁ < E →
      δ E ∈ Ioo δ₀ (δ₀ + η / 2) ∧ u1Lambda (δ E) = 1 / E := by
    intro E hE
    simp only [δ, dite_eq_left hE]
    exact (hex E hE).choose_spec
  -- MVT gives `|δ E - δ₀| ≤ (2 / d₀) / E`
  have hδ_bound : ∀ E, 1 / y₁ < E → δ E - δ₀ ≤ (2 / d₀) / E := by
    intro E hE
    obtain ⟨⟨h1, h2⟩, heq⟩ := hδ_spec E hE
    have hmv : ∃ c ∈ Ioo δ₀ (δ E), deriv u1Lambda c = (u1Lambda (δ E) - u1Lambda δ₀) / (δ E - δ₀) :=
      exists_deriv_eq_slope u1Lambda h1
        (fun t _ => (hasDerivAt_u1Lambda t).continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_u1Lambda t).differentiableAt.differentiableWithinAt)
    obtain ⟨c, ⟨hc1, hc2⟩, hceq⟩ := hmv
    have hdc : d₀ / 2 ≤ deriv u1Lambda c := hd_ge c ⟨hc1.le, hc2.le.trans h2.le⟩
    rw [hceq, heq, hlam0, sub_zero, le_div_iff₀ (by linarith)] at hdc
    have hE0 : 0 < E := lt_trans (by positivity) hE
    rw [le_div_iff₀ hE0]
    have h3 : (d₀ / 2) * (δ E - δ₀) * E ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hdc hE0.le
      rwa [one_div_mul_cancel hE0.ne'] at this
    rw [le_div_iff₀ hd₀_pos]
    linarith
  -- Now express `u1Bound E (δ E)` in terms of `E` and `δ E`:
  -- `u1Bound E t = -φ(t)/(2*ramp t) + log(Φ(t) + φ(t)*E) + 1`
  -- Wait: use `u1Lambda t = 1/E`:
  -- `-φ(t)/(2*ramp t) = (t^2 - 1)/2 - t/E`!
  -- And `log(Φ(t) + φ(t)*E) = log(φ(t)) + log E + log(1 + Φ(t)/(φ(t)*E))`
  -- `= -1/2 * log(2π) - t^2/2 + log E + log(1 + Φ(t)/(φ(t)*E))`.
  -- So `u1Bound E t = -1/2*log(2π) + 1/2 + log E + log(1 + Φ(t)/(φ(t)*E)) - t/E`
  -- `= 1/2*log(e*E^2/(2π)) + log(1 + Φ(t)/(φ(t)*E)) - t/E`!
  -- That algebraic cancellation of `t^2/2` is SO CLEAN!
  have hU1_eq : ∀ E, 1 / y₁ < E →
      u1Bound E (δ E) - (1 / 2) * Real.log (Real.exp 1 * E ^ 2 / (2 * Real.pi)) =
        Real.log (1 + normalCdf (δ E) / (normalPdf (δ E) * E)) - δ E / E := by
    intro E hE
    have hE0 : 0 < E := lt_trans (by positivity) hE
    obtain ⟨_, hlamE⟩ := hδ_spec E hE
    set t := δ E
    have halg : -normalPdf t / (2 * ramp t) = (t ^ 2 - 1) / 2 - t / E := by
      have h1 : (t ^ 2 - 1) / 2 - u1Lambda t * t = -normalPdf t / (2 * ramp t) := by
        rw [u1Lambda_identity]
        unfold ramp
        have hr : t * normalCdf t + normalPdf t ≠ 0 := (ramp_pos t).ne'
        field_simp [hr]
        ring
      rw [← h1, hlamE]
      ring
    have hlog1 : Real.log (normalCdf t + normalPdf t / u1Lambda t) =
        -(Real.log (2 * Real.pi) / 2) - t ^ 2 / 2 + Real.log E +
          Real.log (1 + normalCdf t / (normalPdf t * E)) := by
      rw [hlamE, one_div, div_inv_eq_mul]
      have hfac : normalCdf t + normalPdf t * E =
          normalPdf t * E * (1 + normalCdf t / (normalPdf t * E)) := by
        field_simp [(normalPdf_pos t).ne', hE0.ne']
        ring
      have hpos_arg : 0 < 1 + normalCdf t / (normalPdf t * E) := by
        have := normalCdf_pos t; have := normalPdf_pos t; positivity
      rw [hfac, Real.log_mul (mul_pos (normalPdf_pos t) hE0).ne' hpos_arg.ne',
        Real.log_mul (normalPdf_pos t).ne' hE0.ne', log_normalPdf]
    have hlog2 : (1 / 2 : ℝ) * Real.log (Real.exp 1 * E ^ 2 / (2 * Real.pi)) =
        1 / 2 + Real.log E - Real.log (2 * Real.pi) / 2 := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' (sq_pos_of_pos hE0).ne',
        Real.log_exp, Real.log_pow]
      push_cast
      ring
    unfold u1Bound
    rw [halg, hlog1, hlog2, hlamE, one_div_mul_cancel hE0.ne']
    ring
  -- Let `R(t) = Φ(t)/φ(t)`. On `[δ₀, δ₀ + η/2]`, `R` is Lipschitz (C¹ on compact interval),
  -- and `|log(1 + R(t)/E) - R(t)/E| ≤ (R(t)/E)^2`.
  -- So `|log(1 + R(δ E)/E) - δ E/E - (R(δ₀) - δ₀)/E| ≤ (R(δ E)/E)^2 + |R(δ E) - R(δ₀)|/E + |δ E - δ₀|/E = O(1/E^2)`!
  let R : ℝ → ℝ := fun t => normalCdf t / normalPdf t
  have hR_deriv : ∀ t, HasDerivAt R (1 + t * R t) t := by
    intro t
    have h := (hasDerivAt_normalCdf t).div (hasDerivAt_normalPdf t) (normalPdf_pos t).ne'
    refine h.congr_deriv ?_
    unfold R
    field_simp [(normalPdf_pos t).ne']
    ring
  have hR_cont : Continuous R := continuous_iff_continuousAt.mpr fun t => (hR_deriv t).continuousAt
  have hR'_cont : Continuous (fun t => 1 + t * R t) := by fun_prop
  -- Bound `|R t|` and `|R' t|` on the compact interval `[δ₀, δ₀ + η/2]`
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc δ₀ (δ₀ + η / 2)) hR_cont.continuousOn
  obtain ⟨MR', hMR'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc δ₀ (δ₀ + η / 2)) hR'_cont.continuousOn
  set C := (max MR 0) ^ 2 + (max MR' 0 + 1) * (2 / d₀)
  refine ⟨δ, eventually_atTop.mpr ⟨1 / y₁ + 1, fun E hE => ?_⟩, ?_⟩
  · have hE' : 1 / y₁ < E := by linarith
    exact ⟨(hδ_spec E hE').1.1, (hδ_spec E hE').2⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C, eventually_atTop.mpr ⟨max (1 / y₁ + 1) 1, fun E hE => ?_⟩⟩
    have hE1 : 1 ≤ E := (le_max_right _ _).trans hE
    have hE0 : 0 < E := by linarith
    have hE' : 1 / y₁ < E := by linarith [(le_max_left _ _).trans hE]
    obtain ⟨⟨ht1, ht2⟩, _⟩ := hδ_spec E hE'
    set t := δ E
    have hdiff := hU1_eq E hE'
    have hrew : u1Bound E t -
        ((1 / 2) * Real.log (Real.exp 1 * E ^ 2 / (2 * Real.pi)) +
          (normalCdf δ₀ / normalPdf δ₀ - δ₀) / E) =
        (Real.log (1 + R t / E) - R t / E) + (R t - R δ₀) / E - (t - δ₀) / E := by
      have hRt : normalCdf t / (normalPdf t * E) = R t / E := by unfold R; ring
      have hdiff' : u1Bound E t - (1 / 2) * Real.log (Real.exp 1 * E ^ 2 / (2 * Real.pi)) =
          Real.log (1 + R t / E) - t / E := by rw [← hRt]; exact hdiff
      have hR0 : normalCdf δ₀ / normalPdf δ₀ = R δ₀ := rfl
      rw [hR0]
      calc u1Bound E t - ((1 / 2) * Real.log (Real.exp 1 * E ^ 2 / (2 * Real.pi)) + (R δ₀ - δ₀) / E)
          = (u1Bound E t - (1 / 2) * Real.log (Real.exp 1 * E ^ 2 / (2 * Real.pi))) - (R δ₀ - δ₀) / E := by ring
        _ = (Real.log (1 + R t / E) - t / E) - (R δ₀ - δ₀) / E := by rw [hdiff']
        _ = (Real.log (1 + R t / E) - R t / E) + (R t - R δ₀) / E - (t - δ₀) / E := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / E ^ 2), hrew]
    -- Bound 1: `|log(1 + u) - u| ≤ u^2` for `u ≥ 0`
    have hu0 : 0 ≤ R t / E := div_nonneg (div_pos (normalCdf_pos t) (normalPdf_pos t)).le hE0.le
    have hlog_err : |Real.log (1 + R t / E) - R t / E| ≤ (R t / E) ^ 2 := by
      set u := R t / E
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 + u)⁻¹ by positivity)
      rw [Real.log_inv] at h2
      have h3 : -u ^ 2 ≤ Real.log (1 + u) - u := by
        have h4 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
          field_simp [show 1 + u ≠ 0 by linarith]; ring
        have h5 : u - u / (1 + u) = u ^ 2 / (1 + u) := by
          field_simp [show 1 + u ≠ 0 by linarith]; ring
        have h6 : u ^ 2 / (1 + u) ≤ u ^ 2 := div_le_self (sq_nonneg _) (by linarith)
        linarith
      rw [abs_le]
      exact ⟨h3, by linarith⟩
    have hRt_le : |R t| ≤ max MR 0 := (hMR t ⟨ht1.le, ht2.le⟩).trans (le_max_left _ _)
    have hlog_err' : |Real.log (1 + R t / E) - R t / E| ≤ (max MR 0) ^ 2 / E ^ 2 := by
      refine hlog_err.trans ?_
      rw [div_pow, ← sq_abs (R t)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hRt_le 2) (sq_nonneg E)
    -- Bound 2: `|R t - R δ₀| ≤ max MR' 0 * (t - δ₀)` by MVT
    have hR_lip : |R t - R δ₀| ≤ max MR' 0 * (t - δ₀) := by
      obtain ⟨c, ⟨hc1, hc2⟩, hceq⟩ := exists_deriv_eq_slope R ht1
        (fun x _ => (hR_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hR_deriv x).differentiableAt.differentiableWithinAt)
      rw [(hR_deriv c).deriv] at hceq
      have hdif : R t - R δ₀ = (1 + c * R c) * (t - δ₀) := by
        rw [hceq, div_mul_cancel₀ _ (by linarith)]
      rw [hdif, abs_mul, abs_of_pos (by linarith : 0 < t - δ₀)]
      exact mul_le_mul_of_nonneg_right ((hMR' c ⟨hc1.le, hc2.le.trans ht2.le⟩).trans (le_max_left _ _))
        (by linarith)
    have ht_le : t - δ₀ ≤ (2 / d₀) / E := hδ_bound E hE'
    have htri : |(Real.log (1 + R t / E) - R t / E) + (R t - R δ₀) / E - (t - δ₀) / E| ≤
        |Real.log (1 + R t / E) - R t / E| + |R t - R δ₀| / E + (t - δ₀) / E := by
      calc _ ≤ |(Real.log (1 + R t / E) - R t / E) + (R t - R δ₀) / E| + |(t - δ₀) / E| :=
            abs_sub _ _
        _ ≤ |Real.log (1 + R t / E) - R t / E| + |(R t - R δ₀) / E| + |(t - δ₀) / E| := by
            linarith [abs_add_le (Real.log (1 + R t / E) - R t / E) ((R t - R δ₀) / E)]
        _ = _ := by
            rw [abs_div, abs_div, abs_of_pos hE0, abs_of_pos (by linarith : 0 < t - δ₀)]
    refine htri.trans ?_
    have h2 : |R t - R δ₀| / E ≤ max MR' 0 * ((2 / d₀) / E) / E := by
      exact div_le_div_of_nonneg_right (hR_lip.trans (mul_le_mul_of_nonneg_left ht_le (le_max_right _ _))) hE0.le
    have h3 : (t - δ₀) / E ≤ (2 / d₀) / E / E := div_le_div_of_nonneg_right ht_le hE0.le
    have hCeq : C * (1 / E ^ 2) =
        (max MR 0) ^ 2 / E ^ 2 + max MR' 0 * ((2 / d₀) / E) / E + (2 / d₀) / E / E := by
      simp only [C]; ring
    linarith

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
