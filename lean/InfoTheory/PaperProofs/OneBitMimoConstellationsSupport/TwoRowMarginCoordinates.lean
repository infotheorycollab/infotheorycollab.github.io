import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowLinearCoordinates
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianRankOneMaxima
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowMarginFinite
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianSeparableMaxima

/-! Transfer the Gaussian maximizer analysis between the input and margin coordinates. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set MeasureTheory

private theorem marginPayoff_eq_dual (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0)
    (b price : ℝ) (x : Fin 2 → ℝ) :
    let z := marginEquiv a₁ a₂ hd x
    twoDualPayoff a₁ a₂ b price x =
      marginPayoff (firstMarginPrice a₁ a₂ price) (secondMarginPrice a₁ a₂ price) b
        (mixedMarginPrice a₁ a₂ price) z.1 z.2 := by
  let z := marginEquiv a₁ a₂ hd x
  have h := price_power_identity a₁ a₂ hd price z
  rw [show inputOfMargins a₁ a₂ z = x from (marginEquiv a₁ a₂ hd).left_inv x] at h
  change twoDualPayoff a₁ a₂ b price x = _
  simp only [twoDualPayoff, twoAmplitude, twoRowCorrelation_eq, marginPayoff]
  change gaussianDivergence z.1 + gaussianDivergence z.2 -
      b * (gaussianSignMean z.1 * gaussianSignMean z.2) - price * inputPower x = _
  rw [h]
  ring

/-- With the channel rows oriented to have nonnegative inner product, the
dual maximizers selected by any positive optimal power price are finite. -/
theorem finite_twoDualMaximizers_optimal {a₁ a₂ : Fin 2 → ℝ} (ha₁ : a₁ ≠ 0)
    (hdot : 0 ≤ rowReadout a₁ a₂) {P price : ℝ} (hP : 0 ≤ P) (hp : 0 < price)
    (hprice : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
    let F := twoDualPayoff a₁ a₂ b price
    {x | ∀ y, F y ≤ F x}.Finite := by
  let r := twoOutputCorrelation a₁ a₂ μ
  let b := logOdds r
  let F := twoDualPayoff a₁ a₂ b price
  let S := {x | ∀ y, F y ≤ F x}
  have hr₀ := twoOutputCorrelation_optimal_nonneg ha₁ hdot hP hp.le hprice hμ hC
  have hb : 0 ≤ b := by
    have h := strictMonoOn_logOdds.monotoneOn (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
      (twoOutputCorrelation_mem a₁ a₂ μ) hr₀
    simpa only [b, r, logOdds, add_zero, sub_zero, sub_self, zero_div] using h
  change S.Finite
  by_cases hd : twoRowDet a₁ a₂ = 0
  · obtain ⟨c, _, he⟩ := compatible_rows_of_det_zero ha₁ hdot hd
    simpa only [S, F, he] using finite_twoDualMaximizers_proportional ha₁ c hb hp
  · let e := marginEquiv a₁ a₂ hd
    let A := firstMarginPrice a₁ a₂ price
    let C := secondMarginPrice a₁ a₂ price
    let K := mixedMarginPrice a₁ a₂ price
    let T := marginPayoffMaximizers A C b K
    have hF (x : Fin 2 → ℝ) : F x = marginPayoff A C b K (e x).1 (e x).2 :=
      marginPayoff_eq_dual a₁ a₂ hd b price x
    have himage : e '' S = T := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩ w
        obtain ⟨y, rfl⟩ := e.surjective w
        simpa only [← hF] using hx y
      · intro h
        obtain ⟨x, rfl⟩ := e.surjective z
        refine ⟨x, ?_, rfl⟩
        intro y
        rw [hF x, hF y]
        exact h (e y)
    have hc : IsCompact T := by
      rw [← himage]
      exact (isCompact_twoDualMaximizers a₁ a₂ hb hp).image (continuous_marginEquiv a₁ a₂ hd)
    have ht : T.Finite := by
      rcases eq_or_lt_of_le hdot with hdot₀ | hdotPos
      · have hdot' : rowReadout a₁ a₂ = 0 := hdot₀.symm
        have hr : r = 0 := twoOutputCorrelation_optimal_orthogonal_zero ha₁ hd hdot' hP hp.le hprice hμ hC
        have hb' : b = 0 := by simp [b, hr, logOdds]
        have hK : K = 0 := by simp [K, mixedMarginPrice, hdot']
        have he (u v : ℝ) : marginPayoff A C b K u v = scalarPayoff A u + scalarPayoff C v := by
          rw [hb', hK]
          simp only [marginPayoff, scalarPayoff, zero_mul, sub_zero, add_zero]
          ring
        simp_rw [T, marginPayoffMaximizers, he]
        exact separatedGaussianPayoff_maximizers_finite A C
      · have hk : 0 < K := div_pos (mul_pos (mul_pos (by norm_num) hp) hdotPos) (sq_pos_of_ne_zero hd)
        exact finite_marginPayoffMaximizers hb hk (marginPrice_posDef a₁ a₂ hd hp) hc
    rw [← himage] at ht
    exact Finite.of_finite_image ht e.injective.injOn

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``finite_twoDualMaximizers_optimal
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the two-row finiteness proof depends on disallowed axioms: {extra}"
