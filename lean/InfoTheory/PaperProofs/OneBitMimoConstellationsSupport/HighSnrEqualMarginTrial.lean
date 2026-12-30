import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrQuadraticBound
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowAtomicOptimality
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianRankOneMaxima

/-! Equiprobable equal-margin sign vectors for any surjective receive map. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter MeasureTheory ProbabilityTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalCdf_pos)
open scoped Topology

variable {n r : ℕ}

noncomputable def uniformSignMass (r : ℕ) : ℝ := ((2 : ℝ) ^ r)⁻¹

private theorem uniformSignMass_pos (r : ℕ) : 0 < uniformSignMass r := by
  unfold uniformSignMass
  positivity

private theorem uniformSignMass_sum (r : ℕ) : ∑ _ : Fin r → Bool, uniformSignMass r = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, uniformSignMass]
  exact mul_inv_cancel₀ (pow_ne_zero r (by norm_num))

private theorem uniformSignMass_entropy (r : ℕ) :
    ∑ _ : Fin r → Bool, negMulLog (uniformSignMass r) = (r : ℝ) * log 2 := by
  have hlog : log (uniformSignMass r) = -(r : ℝ) * log 2 := by
    rw [uniformSignMass, log_inv, log_pow]
    ring
  simp only [negMulLog, hlog]
  simp_rw [show -uniformSignMass r * (-(r : ℝ) * log 2) =
    uniformSignMass r * ((r : ℝ) * log 2) by ring, ← Finset.sum_mul, uniformSignMass_sum, one_mul]

private theorem gaussianSignEntropy_pos (t : ℝ) : 0 < binEntropy (gaussianPlus t) := by
  have hpos (u : ℝ) : 0 < gaussianPlus u := by
    rw [gaussianPlus_eq_normalCdf]
    exact normalCdf_pos u
  exact binEntropy_pos (hpos t) (by linarith only [hpos (-t), gaussianPlus_neg t])

/-- The uniform sign trial achieves the equal-margin entropy bound. Its power is the squared
margin times the mean power of the supplied unit-margin inputs. -/
theorem gaussianMimo_equalMarginTrial (H : Fin r → Fin n → ℝ)
    (x : (Fin r → Bool) → (Fin n → ℝ))
    (hx : ∀ y i, rowReadout (H i) (x y) = outputSign (y i))
    (t : ℝ) {P : ℝ} (hP : 0 ≤ P)
    (hbudget : t ^ 2 * ∑ y, uniformSignMass r * inputPower (x y) ≤ P) :
    (r : ℝ) * log 2 - gaussianMimoCapacity H P ≤
      (r : ℝ) * binEntropy (gaussianPlus (-t)) := by
  let z := fun y => t • x y
  let ν := atomicInput z (fun _ => uniformSignMass r) (fun _ => (uniformSignMass_pos r).le)
    (uniformSignMass_sum r)
  have hν : ν ∈ powerFeasible n P := by
    refine (powerFeasible_iff hP ν).mpr ⟨atomicInput_integrable _ _ _ _ _, ?_⟩
    dsimp only [ν]
    rw [atomicInput_integral]
    have hp (y : Fin r → Bool) : uniformSignMass r * inputPower (z y) =
        t ^ 2 * (uniformSignMass r * inputPower (x y)) := by
      dsimp only [z]
      rw [inputPower_smul]
      ring
    simp_rw [hp]
    rw [← Finset.mul_sum]
    exact hbudget
  have hout (y : Fin r → Bool) : gaussianMimoOutputMass H ν y = uniformSignMass r := by
    let f := fun (i : Fin r) (b : Bool) =>
      gaussianPlus (if y i then t * outputSign b else -(t * outputSign b))
    have hterm (b : Fin r → Bool) : gaussianMimoMass H (z b) y = ∏ i, f i (b i) := by
      simp [gaussianMimoMass, z, f, rowReadout_smul, hx]
    have hone (i : Fin r) : ∑ b, f i b = 1 := by
      rw [Fintype.sum_bool]
      cases hy : y i <;> simp [f, hy, outputSign, gaussianPlus_neg]
    unfold gaussianMimoOutputMass ν
    rw [atomicInput_integral]
    simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum f, hone, Finset.prod_const_one, mul_one]
  have hcond (y : Fin r → Bool) :
      conditionalSignEntropy H (z y) = (r : ℝ) * binEntropy (gaussianPlus (-t)) := by
    have he (i : Fin r) : gaussianDivergence (t * outputSign (y i)) = gaussianDivergence t := by
      cases y i <;> simp [outputSign, gaussianDivergence, gaussianPlus_neg, binEntropy_one_sub]
    have hamp : gaussianSignAmplitude H (z y) = (r : ℝ) * gaussianDivergence t := by
      simp_rw [gaussianSignAmplitude, z, rowReadout_smul, hx, he]
      simp
    rw [gaussianSignAmplitude_eq_entropy_deficit, gaussianDivergence] at hamp
    linarith only [hamp]
  have hl := gaussianMimoInformation_le_capacity H hP hν
  rw [gaussianMimoInformation] at hl
  simp_rw [hout, uniformSignMass_entropy] at hl
  dsimp only [ν] at hl
  rw [atomicInput_integral] at hl
  simp_rw [hcond, ← Finset.sum_mul, uniformSignMass_sum, one_mul] at hl
  linarith only [hl]

/-- A surjective receive map reaches the full sign-output entropy at infinite power. -/
theorem gaussianMimoCapacity_tendsto_fullRowRank (H : Fin r → Fin n → ℝ)
    (hH : Function.Surjective (fun v : Fin n → ℝ => fun i : Fin r => rowReadout (H i) v)) :
    Tendsto (gaussianMimoCapacity H) atTop (𝓝 ((r : ℝ) * log 2)) := by
  choose x hx using fun y : Fin r → Bool => hH (fun i => outputSign (y i))
  have hread (y : Fin r → Bool) (i : Fin r) : rowReadout (H i) (x y) = outputSign (y i) :=
    congrFun (hx y) i
  have htail : Tendsto (fun t : ℝ => gaussianPlus (-t)) atTop (𝓝 0) := by
    have hplus : Tendsto gaussianPlus atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)
    simp_rw [gaussianPlus_neg]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hplus
  have hent : Tendsto (fun t : ℝ => (r : ℝ) * binEntropy (gaussianPlus (-t))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, binEntropy_zero, mul_zero] using
      ((binEntropy_continuous.continuousAt (x := (0 : ℝ))).tendsto.comp htail).const_mul (r : ℝ)
  apply tendsto_order.2
  constructor
  · intro B hB
    have he := (tendsto_order.1 hent).2 ((r : ℝ) * log 2 - B) (sub_pos.mpr hB)
    obtain ⟨t, ht⟩ := he.exists
    filter_upwards [eventually_ge_atTop (t ^ 2 * ∑ y, uniformSignMass r * inputPower (x y)),
      eventually_ge_atTop (0 : ℝ)] with P hP hP₀
    linarith only [gaussianMimo_equalMarginTrial H x hread t hP₀ hP, ht]
  · intro B hB
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with P hP
    obtain ⟨μ, _, hμ⟩ := gaussianMimoCapacity_attained H hP
    rw [← hμ, gaussianMimoInformation]
    have hcond (v : Fin n → ℝ) : 0 ≤ conditionalSignEntropy H v := by
      rw [conditionalSignEntropy_eq_sum]
      exact Finset.sum_nonneg fun i _ => (gaussianSignEntropy_pos (rowReadout (H i) v)).le
    linarith only [hB, gaussianMimoOutputEntropy_le_uniform H μ,
      integral_nonneg (μ := μ.toMeasure) hcond]

/-- With at least one receiver, finite power leaves a positive entropy deficit. -/
theorem gaussianMimoCapacity_lt_signEntropy (H : Fin r → Fin n → ℝ)
    (hr : 0 < r) {P : ℝ} (hP : 0 ≤ P) : gaussianMimoCapacity H P < (r : ℝ) * log 2 := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨μ, _, hμ⟩ := gaussianMimoCapacity_attained H hP
  have hcond (v : Fin n → ℝ) : 0 < conditionalSignEntropy H v := by
    rw [conditionalSignEntropy_eq_sum]
    exact Finset.sum_pos (fun i _ => gaussianSignEntropy_pos (rowReadout (H i) v)) Finset.univ_nonempty
  have hI : 0 < ∫ v, conditionalSignEntropy H v ∂μ.toMeasure := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => (hcond v).le)
      (conditionalSignEntropy_integrable H μ)]
    rw [show Function.support (conditionalSignEntropy H) = univ from
      Set.eq_univ_of_forall fun v => (hcond v).ne', measure_univ]
    exact zero_lt_one
  rw [← hμ, gaussianMimoInformation]
  linarith only [gaussianMimoOutputEntropy_le_uniform H μ, hI]

/-- Every supporting power price is positive for a surjective channel with receivers. -/
theorem gaussianMimoCapacity_fullRowRank_price_pos (H : Fin r → Fin n → ℝ) (hr : 0 < r)
    (hH : Function.Surjective (fun v : Fin n → ℝ => fun i : Fin r => rowReadout (H i) v))
    {P price : ℝ} (hP : 0 ≤ P) (hp : GaussianPowerSupergradient H P price) : 0 < price := by
  by_contra! hn
  have hbound : ∀ᶠ Q in atTop, gaussianMimoCapacity H Q ≤ gaussianMimoCapacity H P := by
    filter_upwards [eventually_ge_atTop P] with Q hQ
    linarith only [hp Q (hP.trans hQ), mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hQ)]
  have hlim := le_of_tendsto (gaussianMimoCapacity_tendsto_fullRowRank H hH) hbound
  exact (gaussianMimoCapacity_lt_signEntropy H hr hP).not_ge hlim

/-- A positive supporting price makes every optimal input use full power. Each support point
minimizes power among all inputs with its receive vector. -/
theorem gaussianMimo_positivePrice_minPower (H : Fin r → Fin n → ℝ) {P price : ℝ}
    (hP : 0 ≤ P) (hp₀ : 0 < price) (hp : GaussianPowerSupergradient H P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation H μ = gaussianMimoCapacity H P) :
    (∫ v, inputPower v ∂μ.toMeasure) = P ∧
      ∀ x ∈ μ.toMeasure.support, ∀ z, (∀ i, rowReadout (H i) z = rowReadout (H i) x) →
        inputPower x ≤ inputPower z := by
  have hslack := (gaussianMimo_penalized_optimal H hP hp₀.le hp hμ hCμ).1
  refine ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hslack).resolve_left hp₀.ne')).symm, ?_⟩
  intro x hx z hz
  have hKx := gaussianMimo_kkt_support H hP hp₀.le hp hμ hCμ hx
  have hKz := gaussianMimo_kkt_upper H hP hp₀.le hp hμ hCμ z
  have he : gaussianMimoConditionalKl H μ z = gaussianMimoConditionalKl H μ x := by
    simp only [gaussianMimoConditionalKl, gaussianMimoMass, hz]
  rw [he] at hKz
  exact le_of_mul_le_mul_left (by linarith only [hKx, hKz]) hp₀

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimo_equalMarginTrial, ``gaussianMimoCapacity_tendsto_fullRowRank,
      ``gaussianMimoCapacity_lt_signEntropy, ``gaussianMimoCapacity_fullRowRank_price_pos,
      ``gaussianMimo_positivePrice_minPower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
