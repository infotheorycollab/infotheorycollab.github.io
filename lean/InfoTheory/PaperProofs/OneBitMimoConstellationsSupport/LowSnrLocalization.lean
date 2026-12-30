import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianUniformOutput
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrCapacitySlope
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityPrice

/-! Uniform collapse of the supports of optimal inputs at zero power. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

variable {n r : ℕ}

private theorem gaussianSignAmplitude_le_quadratic (H : Fin r → Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x)
    (x : Fin n → ℝ) : gaussianSignAmplitude H x ≤ ρ * inputPower x := by
  by_cases hx : x = 0
  · subst x
    have h := gaussianPlus_neg 0
    rw [neg_zero] at h
    have hzero : gaussianPlus 0 = (2 : ℝ)⁻¹ := by linarith only [h]
    rw [gaussianSignAmplitude_eq_entropy_deficit, conditionalSignEntropy_eq_sum]
    simp [rowReadout, inputPower, hzero, binEntropy_two_inv, Finset.sum_const,
      Fintype.card_fin, nsmul_eq_mul]
  · exact (gaussianSignAmplitude_lt_quadratic H hρ hH hx).le

/-- Every feasible input's output deficit is bounded by its information gap to the linear
low-power upper bound. -/
theorem gaussianSignOutputDeficit_le_quadratic_gap (H : Fin r → Fin n → ℝ) {ρ P : ℝ}
    (hρ : 0 < ρ) (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x)
    (hP : 0 ≤ P) {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P) :
    gaussianSignOutputDeficit H μ ≤ ρ * P - gaussianMimoInformation H μ := by
  obtain ⟨hint, hpow⟩ := (powerFeasible_iff hP μ).mp hμ
  have hamp : Integrable (gaussianSignAmplitude H) μ.toMeasure := by
    simp_rw [show gaussianSignAmplitude H = _ from funext (gaussianSignAmplitude_eq_entropy_deficit H)]
    exact (integrable_const _).sub (conditionalSignEntropy_integrable H μ)
  have hi := integral_mono hamp (hint.const_mul ρ) (gaussianSignAmplitude_le_quadratic H hρ hH)
  rw [integral_const_mul] at hi
  rw [gaussianMimoInformation_eq_amplitude_sub_deficit]
  linarith only [hi, mul_le_mul_of_nonneg_left hpow hρ.le]

private theorem abs_cross_le (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (x : Fin n → ℝ) {B : ℝ}
    (hB : ∀ y, |log (gaussianMimoOutputMass H μ y * (2 : ℝ) ^ r)| ≤ B) :
    |∑ y, gaussianMimoMass H x y * log (gaussianMimoOutputMass H μ y * (2 : ℝ) ^ r)| ≤ B := by
  calc
    _ ≤ ∑ y, |gaussianMimoMass H x y * log (gaussianMimoOutputMass H μ y * (2 : ℝ) ^ r)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, gaussianMimoMass H x y * B := by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_of_pos (gaussianMimoMass_pos H x y)]
      exact mul_le_mul_of_nonneg_left (hB y) (gaussianMimoMass_pos H x y).le
    _ = B := by rw [← Finset.sum_mul, gaussianMimoMass_sum, one_mul]

/-- As power decreases to zero, all support points of every optimal law have power below
any prescribed positive tolerance. -/
theorem gaussianMimo_lowSnr_support_collapse (H : Fin r → Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x)
    (v : Fin n → ℝ) (hv : inputPower v = 1)
    (htop : (∑ i, rowReadout (H i) v ^ 2) = π * ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P in 𝓝[Set.Ioi (0 : ℝ)] 0,
      ∀ μ : ProbabilityMeasure (Fin n → ℝ), μ ∈ powerFeasible n P →
        gaussianMimoInformation H μ = gaussianMimoCapacity H P →
        ∀ x ∈ μ.toMeasure.support, inputPower x < ε := by
  let B := ((r : ℝ) * log 2 + 2) / (ρ / 2)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨d, hd, hgap⟩ := gaussianSignAmplitude_uniform_gap (B := B) H hρ hε hH
  let e := min 1 (d / 4)
  have he : 0 < e := lt_min zero_lt_one (div_pos hd (by norm_num))
  have he₁ : e ≤ 1 := min_le_left _ _
  have hed : e ≤ d / 4 := min_le_right _ _
  obtain ⟨η, hη, houtput⟩ := gaussianMimoOutput_log_small_of_deficit (n := n) r he
  obtain ⟨δ, hδ, K, hK, hprice⟩ := gaussianMimoCapacity_lowSnr_price_bounds H hρ hH v hv htop
  obtain ⟨A₀, hA₀⟩ := (gaussianMimoCapacity_lowSnr_isBigO H hρ hH v hv htop).bound
  let A := max 1 A₀
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have herr : ∀ᶠ P in 𝓝[Set.Ioi (0 : ℝ)] 0, ρ * P - gaussianMimoCapacity H P ≤ A * P ^ 2 := by
    filter_upwards [hA₀] with P hP
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg P), abs_sub_comm] at hP
    exact (le_abs_self _).trans (hP.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg P)))
  have hid : Tendsto (fun P : ℝ => P) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlimA : Tendsto (fun P => A * P ^ 2) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa using (hid.pow 2).const_mul A
  have hlimK : Tendsto (fun P => K * P) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [mul_zero] using hid.const_mul K
  have hlimKB : Tendsto (fun P => K * P * B) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [zero_mul] using hlimK.mul_const B
  have hAnear := (tendsto_order.1 hlimA).2 (min η e) (lt_min hη he)
  have hKnear := (tendsto_order.1 hlimK).2 (ρ / 2) (div_pos hρ (by norm_num))
  have hKBnear := (tendsto_order.1 hlimKB).2 e he
  filter_upwards [Ioo_mem_nhdsGT hδ, herr, hAnear, hKnear, hKBnear] with P hP hPerr hPnear hKP hKPB
  intro μ hμ hC x hx
  obtain ⟨price, hp₀, hp⟩ := gaussianMimoCapacity_has_supergradient H hP.1
  obtain ⟨hpl, hpu⟩ := hprice P hP price hp
  have hpriceHalf : ρ / 2 ≤ price := by linarith only [hpl, hKP]
  have hdef := gaussianSignOutputDeficit_le_quadratic_gap H hρ hH hP.1.le hμ
  rw [hC] at hdef
  have hnear := lt_min_iff.mp hPnear
  have hν := houtput H μ (hdef.trans (hPerr.trans hnear.1.le))
  let cross := ∑ y, gaussianMimoMass H x y * log (gaussianMimoOutputMass H μ y * (2 : ℝ) ^ r)
  have hcross : -e ≤ cross := (abs_le.mp (abs_cross_le H μ x (fun y => (hν y).le))).1
  have hCprice : -e < gaussianMimoCapacity H P - price * P := by
    linarith only [hPerr, hnear.2, mul_le_mul_of_nonneg_right hpu hP.1.le]
  have hKKT := gaussianMimo_kkt_support H hP.1.le hp₀ hp hμ hC hx
  rw [gaussianMimoConditionalKl_eq_uniform_cross, ← gaussianSignAmplitude_eq_entropy_deficit] at hKKT
  change gaussianSignAmplitude H x - cross - price * inputPower x =
    gaussianMimoCapacity H P - price * P at hKKT
  have ha : gaussianSignAmplitude H x ≤ (r : ℝ) * log 2 := by
    rw [gaussianSignAmplitude_eq_entropy_deficit, conditionalSignEntropy_eq_sum]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => binEntropy_nonneg (cdf_nonneg _ _) (cdf_le_one _ _))
  have hpow : 0 ≤ inputPower x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : inputPower x ≤ B := by
    unfold B
    apply (le_div_iff₀ (div_pos hρ (by norm_num))).mpr
    nlinarith only [hKKT, ha, hCprice, hcross, he₁,
      mul_le_mul_of_nonneg_right hpriceHalf hpow]
  have hshift : (ρ - price) * inputPower x ≤ K * P * B :=
    (mul_le_mul_of_nonneg_right (by linarith only [hpl]) hpow).trans
      (mul_le_mul_of_nonneg_left hb (mul_nonneg hK.le hP.1.le))
  by_contra! hxε
  have haGap := hgap x hxε hb
  nlinarith only [hKKT, hCprice, hcross, hshift.trans_lt hKPB, haGap, hed, hd]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianSignOutputDeficit_le_quadratic_gap, ``gaussianMimo_lowSnr_support_collapse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
