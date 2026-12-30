import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowAmplitudeRay
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowPowerConcentration
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowPriceWitness
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowReflection

/-! The exact positive price bound and correlation cap in the compact dual. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set

private theorem logOdds_lower_of_close {R r q : ℝ}
    (hR₀ : 1 / 2 ≤ R) (hR₁ : R < 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ R) (hq : q ∈ Ioo (-1) 1)
    (hclose : r - (1 - R) / 4 ≤ q) :
    logOdds r - 1 / 4 ≤ logOdds q := by
  have hr : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr₁.trans_lt hR₁⟩
  by_cases h : r ≤ q
  · have hmono := strictMonoOn_logOdds.monotoneOn hr hq h
    linarith only [hmono]
  have hqr : q < r := lt_of_not_ge h
  have hqR : -R ≤ q := by linarith only [hclose, hr₀, hR₀]
  have hD (s : ℝ) (hs : s ∈ Icc q r) : s ∈ Ioo (-1 : ℝ) 1 :=
    ⟨hq.1.trans_le hs.1, hs.2.trans_lt hr.2⟩
  have hcont : ContinuousOn logOdds (Icc q r) := fun s hs =>
    (logOdds_hasDerivAt (hD s hs).1 (hD s hs).2).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope logOdds (fun s => 1 / (1 - s ^ 2))
    hqr hcont (fun s hs => by
      have hi := hD s (Ioo_subset_Icc_self hs)
      exact logOdds_hasDerivAt hi.1 hi.2)
  have hcR : |c| ≤ R := abs_le.mpr ⟨hqR.trans hc.1.le, hc.2.le.trans hr₁⟩
  have hsquare : c ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (hcR.trans (le_abs_self R))
  have hden : 0 < 1 - R ^ 2 := by nlinarith only [mul_pos (show 0 < 1 + R by linarith) (sub_pos.mpr hR₁)]
  have hderiv_bound : 1 / (1 - c ^ 2) ≤ 1 / (1 - R ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one hden (by linarith only [hsquare])
  rw [hderiv] at hderiv_bound
  have hx := (div_le_iff₀ (sub_pos.mpr hqr)).mp hderiv_bound
  have hqgap : r - q ≤ (1 - R) / 4 := by linarith only [hclose]
  have hquarter : (1 / (1 - R ^ 2)) * (r - q) ≤ 1 / 4 := by
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hqgap, mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hR₁.le)]
  linarith only [hx, hquarter]

/-- The explicit price lower bound for every nonnegative capacity supergradient. -/
theorem twoRow_exact_positive_price_bound {a₁ a₂ : Fin 2 → ℝ}
    (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (hdot : 0 ≤ rowReadout a₁ a₂)
    {P p : ℝ} (hP : 0 < P) (hp₀ : 0 ≤ p) (hp : GaussianPowerSupergradient ![a₁, a₂] P p)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    let R := (1 + gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt (2 * P))) / 2
    let ε := (1 - R) / 4
    let T := 4 * P / ε
    let δ := (1 - gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt T)) / 4
    let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
    0 < logOdds R ∧ b ∈ Icc 0 (logOdds R) ∧ ∃ k : ℕ,
      IsLeast {j : ℕ | 0 < j ∧ 2 * log 2 -
        twoAmplitude a₁ a₂ ((j : ℝ) • (a₁ + a₂)) ≤ δ / 2} k ∧
      let ell := δ / (2 * inputPower ((k : ℝ) • (a₁ + a₂)))
      0 < ell ∧ ell ≤ p := by
  let R := (1 + gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt (2 * P))) / 2
  let ε := (1 - R) / 4
  let T := 4 * P / ε
  let δ := (1 - gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt T)) / 4
  let r := twoOutputCorrelation a₁ a₂ μ
  let b := logOdds r
  have harg : 0 ≤ twoRowMaxNorm a₁ a₂ * sqrt (2 * P) := by
    apply mul_nonneg _ (sqrt_nonneg _)
    exact (sqrt_nonneg _).trans (le_max_left _ _)
  have hmean := strictMono_gaussianSignMean.monotone harg
  rw [gaussianSignMean_zero] at hmean
  have hR₀ : 1 / 2 ≤ R := by dsimp [R]; linarith only [hmean]
  have hR₁ : R < 1 := by
    dsimp [R]
    linarith only [(gaussianSignMean_mem (twoRowMaxNorm a₁ a₂ * sqrt (2 * P))).2]
  have hε : 0 < ε := div_pos (sub_pos.mpr hR₁) (by norm_num)
  have hε₁ : ε ≤ 1 := by dsimp [ε]; linarith only [hR₀]
  have hδ : 0 < δ := div_pos (sub_pos.mpr (gaussianSignMean_mem _).2) (by norm_num)
  have hr₀ : 0 ≤ r := twoOutputCorrelation_optimal_nonneg h₁ hdot hP.le hp₀ hp hμ hCμ
  have hr₁ : r ≤ R := twoOutputCorrelation_le_box a₁ a₂ hP hμ
  have hr := twoOutputCorrelation_mem a₁ a₂ μ
  have hb₀ : 0 ≤ b := by
    have h := strictMonoOn_logOdds.monotoneOn
      (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num) hr hr₀
    simpa [b, r, logOdds] using h
  have hb₁ : b ≤ logOdds R := strictMonoOn_logOdds.monotoneOn hr ⟨by linarith only [hR₀], hR₁⟩ hr₁
  have hB : 0 < logOdds R := by
    have h := strictMonoOn_logOdds (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
      ⟨by linarith only [hR₀], hR₁⟩ (show 0 < R by linarith only [hR₀])
    simpa [logOdds] using h
  refine ⟨hB, ⟨hb₀, hb₁⟩, ?_⟩
  obtain ⟨k, hk, hw⟩ := twoAmplitude_least_positive_scale h₁ h₂ hdot hδ
  refine ⟨k, hk, div_pos hδ (mul_pos (by norm_num) hw), ?_⟩
  obtain ⟨x, hx, hxpower, hxclose⟩ := twoRowCorrelation_exists_support_point a₁ a₂ hP hε hε₁ hμ hr₀
  let q := reconstructionMoments a₁ a₂ x 1
  have hq₁ := twoRowCorrelation_le_of_power a₁ a₂ x hxpower
  have hq : q ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, hq₁.trans_lt (gaussianSignMean_mem _).2⟩
    change r - ε ≤ q at hxclose
    dsimp [ε] at hxclose
    linarith only [hxclose, hr₀, hR₀]
  have hodds := logOdds_lower_of_close hR₀ hR₁ hr₀ hr₁ hq hxclose
  have h := twoDualPayoff_optimal a₁ a₂ hP.le hp₀ hp hμ hCμ
  refine twoDualPayoff_price_lower_of_points a₁ a₂ x _ hb₀ hp₀ hw
    (h.2 x hx) (h.1 _) ?_ hq.1 hq.2 hodds ?_
  · change 4 * δ ≤ 1 - q
    dsimp [δ]
    linarith only [hq₁]
  · have ham := hk.1.2
    change 2 * log 2 - δ / 2 ≤ twoAmplitude a₁ a₂ ((k : ℝ) • (a₁ + a₂))
    linarith only [ham]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``twoRow_exact_positive_price_bound
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the explicit price bound depends on disallowed axioms: {extra}"
