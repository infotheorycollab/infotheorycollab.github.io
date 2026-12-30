import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolEntropyCurvature
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianUniformOutput
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrEqualMarginTrial

/-! Uniform divergence of the receive margins of every optimal input as power increases. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter MeasureTheory ProbabilityTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalCdf_pos)
open scoped Topology

variable {n r : ℕ}

private theorem gaussianConditionalEntropy_eq_binEntropy (t : ℝ) :
    gaussianConditionalEntropy t = binEntropy (gaussianPlus t) := by
  rw [gaussianConditionalEntropy, ← gaussianPlus_eq_normalCdf, gaussianPlus_neg, binEntropy_one_sub]

private theorem support_entropy_le_gap (H : Fin r → Fin n → ℝ) {P price B : ℝ}
    (hP : 0 ≤ P) (hp₀ : 0 ≤ price) (hp : GaussianPowerSupergradient H P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hC : gaussianMimoInformation H μ = gaussianMimoCapacity H P)
    (hν : ∀ y, |log (gaussianMimoOutputMass H μ y * (2 : ℝ) ^ r)| ≤ B)
    {x : Fin n → ℝ} (hx : x ∈ μ.toMeasure.support) (i : Fin r) :
    gaussianConditionalEntropy (rowReadout (H i) x) ≤
      (r : ℝ) * log 2 - gaussianMimoCapacity H P + price * P + B := by
  have hK := gaussianMimo_kkt_support H hP hp₀ hp hμ hC hx
  rw [gaussianMimoConditionalKl_eq_uniform_cross] at hK
  have hs : -B ≤ ∑ y, gaussianMimoMass H x y * log (gaussianMimoOutputMass H μ y * (2 : ℝ) ^ r) := by
    have ht := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      mul_le_mul_of_nonneg_left (abs_le.mp (hν y)).1 (gaussianMimoMass_pos H x y).le
    rw [← Finset.sum_mul, gaussianMimoMass_sum, one_mul] at ht
    exact ht
  have hcond : gaussianConditionalEntropy (rowReadout (H i) x) ≤ conditionalSignEntropy H x := by
    rw [gaussianConditionalEntropy_eq_binEntropy, conditionalSignEntropy_eq_sum]
    have hnon (j : Fin r) : 0 ≤ binEntropy (gaussianPlus (rowReadout (H j) x)) :=
      binEntropy_nonneg (cdf_nonneg _ _) (cdf_le_one _ _)
    exact Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
  have hprice : 0 ≤ price * inputPower x :=
    mul_nonneg hp₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [hK, hs, hcond, hprice]

/-- At high power, every support point of every optimal law has all absolute margins larger
than any prescribed finite level. The bound is uniform across supporting power prices. -/
theorem gaussianMimo_highSnr_support_margins (H : Fin r → Fin n → ℝ) (hr : 0 < r)
    (hH : Function.Surjective (fun v : Fin n → ℝ => fun i : Fin r => rowReadout (H i) v))
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ P in atTop, 0 < P ∧
      ∀ μ : ProbabilityMeasure (Fin n → ℝ), μ ∈ powerFeasible n P →
        gaussianMimoInformation H μ = gaussianMimoCapacity H P →
        ∀ price, 0 ≤ price → GaussianPowerSupergradient H P price →
          ∀ x ∈ μ.toMeasure.support, ∀ i, M < |rowReadout (H i) x| := by
  have hplus (t : ℝ) : 0 < gaussianPlus t := by
    rw [gaussianPlus_eq_normalCdf]
    exact normalCdf_pos t
  have hg : 0 < gaussianConditionalEntropy M := by
    rw [gaussianConditionalEntropy_eq_binEntropy]
    apply binEntropy_pos (hplus M)
    linarith only [hplus (-M), gaussianPlus_neg M]
  let ε := gaussianConditionalEntropy M / 4
  have hε : 0 < ε := div_pos hg (by norm_num)
  obtain ⟨η, hη, houtput⟩ := gaussianMimoOutput_log_small_of_deficit (n := n) r hε
  let gap := fun P => (r : ℝ) * log 2 - gaussianMimoCapacity H P
  have hlim : Tendsto gap atTop (𝓝 0) := by
    simpa only [gap, sub_self] using (tendsto_const_nhds (x := (r : ℝ) * log 2)).sub
      (gaussianMimoCapacity_tendsto_fullRowRank H hH)
  have hhalf : Tendsto (fun P : ℝ => P / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
  have hsmall := (tendsto_order.1 hlim).2 (min η ε) (lt_min hη hε)
  have hsmallHalf := (tendsto_order.1 (hlim.comp hhalf)).2 ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall, hsmallHalf] with P hP hgap hgapHalf
  refine ⟨hP, ?_⟩
  intro μ hμ hC price hp₀ hp x hx i
  have hdef := gaussianSignOutputDeficit_le_gap H μ
  rw [hC] at hdef
  have hν := houtput H μ (hdef.trans ((lt_min_iff.mp hgap).1.le))
  have hm : price * P ≤ 2 * gap (P / 2) := by
    have hq := hp (P / 2) (by positivity)
    have hu := (gaussianMimoCapacity_lt_signEntropy H hr hP.le).le
    dsimp only [gap]
    nlinarith only [hq, hu]
  have hb := support_entropy_le_gap H hP.le hp₀ hp hμ hC (fun y => (hν y).le) hx i
  have hgap' := (lt_min_iff.mp hgap).2
  change gap (P / 2) < ε at hgapHalf
  change gaussianConditionalEntropy (rowReadout (H i) x) ≤ gap P + price * P + ε at hb
  by_contra! hmargin
  have hl := antitoneOn_gaussianConditionalEntropy (abs_nonneg (rowReadout (H i) x)) hM hmargin
  rw [gaussianConditionalEntropy_abs] at hl
  rw [gaussianConditionalEntropy_eq_binEntropy] at hb
  dsimp only [ε] at hgap' hgapHalf hb
  linarith only [hm, hb, hgap', hgapHalf, hl]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let result := ``gaussianMimo_highSnr_support_margins
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
