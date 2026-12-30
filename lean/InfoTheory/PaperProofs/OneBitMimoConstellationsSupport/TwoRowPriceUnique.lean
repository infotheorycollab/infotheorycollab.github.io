import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! A nonzero support point determines a unique supporting power price. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter MeasureTheory Real Set
open scoped Topology
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalCdf normalCdf_pos hasDerivAt_normalCdf)

variable {n : ℕ}

private theorem rowReadout_scale (a x : Fin n → ℝ) (t : ℝ) :
    rowReadout a (t • x) = t * rowReadout a x := by
  unfold rowReadout
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem inputPower_scale (x : Fin n → ℝ) (t : ℝ) :
    inputPower (t • x) = t ^ 2 * inputPower x := by
  simp only [inputPower, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem differentiable_gaussianDivergence : Differentiable ℝ gaussianDivergence := by
  intro t
  have hp := normalCdf_pos (-t)
  have hq : normalCdf (-t) < 1 := by
    rw [← gaussianPlus_eq_normalCdf]
    have hu := normalCdf_pos t
    rw [← gaussianPlus_eq_normalCdf] at hu
    linarith only [hu, gaussianPlus_neg t]
  have h := (hasDerivAt_binEntropy hp.ne' hq.ne).comp t
    ((hasDerivAt_normalCdf (-t)).comp t (hasDerivAt_id t).neg)
  have he : gaussianDivergence = fun s => log 2 - binEntropy (normalCdf (-s)) := by
    funext s
    rw [gaussianDivergence, gaussianPlus_eq_normalCdf]
  rw [he]
  exact (h.const_sub (log 2)).differentiableAt

/-- The radial conditions at a nonzero input identify the power price. -/
theorem twoRow_stationary_price_eq (a₁ a₂ x : Fin n → ℝ) {b p q : ℝ}
    (hx : 0 < inputPower x)
    (hp : IsLocalMax (fun t : ℝ => twoDualPayoff a₁ a₂ b p (t • x)) 1)
    (hq : IsLocalMax (fun t : ℝ => twoDualPayoff a₁ a₂ b q (t • x)) 1) :
    p = q := by
  let A := fun t : ℝ => twoAmplitude a₁ a₂ (t • x) - b * reconstructionMoments a₁ a₂ (t • x) 1
  have hdiff : DifferentiableAt ℝ A 1 := by
    dsimp only [A]
    simp_rw [twoAmplitude, twoRowCorrelation_eq, rowReadout_scale]
    have h₁ : DifferentiableAt ℝ (fun t : ℝ => t * rowReadout a₁ x) 1 :=
      differentiableAt_id.mul_const _
    have h₂ : DifferentiableAt ℝ (fun t : ℝ => t * rowReadout a₂ x) 1 :=
      differentiableAt_id.mul_const _
    have hmean : Differentiable ℝ gaussianSignMean := fun t => (gaussianSignMean_hasDerivAt t).differentiableAt
    exact ((differentiable_gaussianDivergence.differentiableAt.comp 1 h₁).add
      (differentiable_gaussianDivergence.differentiableAt.comp 1 h₂)).sub
      (((hmean.differentiableAt.comp 1 h₁).mul (hmean.differentiableAt.comp 1 h₂)).const_mul b)
  have hzero (price : ℝ)
      (hmax : IsLocalMax (fun t : ℝ => twoDualPayoff a₁ a₂ b price (t • x)) 1) :
      deriv A 1 - price * (2 * inputPower x) = 0 := by
    let F := fun t : ℝ => twoDualPayoff a₁ a₂ b price (t • x)
    have hf : F = fun t => A t - price * (t ^ 2 * inputPower x) := by
      funext t
      simp only [F, A, twoDualPayoff, inputPower_scale]
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2 * inputPower x) (2 * inputPower x) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (inputPower x)
    apply hmax.hasDerivAt_eq_zero
    change HasDerivAt F (deriv A 1 - price * (2 * inputPower x)) 1
    rw [hf]
    exact hdiff.hasDerivAt.sub (hpow.const_mul price)
  have h := sub_eq_zero.mp (hzero p hp)
  have j := sub_eq_zero.mp (hzero q hq)
  exact mul_right_cancel₀ (mul_pos (by norm_num) hx).ne' (h.symm.trans j)

/-- A positive price exhausts the power constraint and is the unique nonnegative
supporting price at the given budget. -/
theorem twoRow_full_power_and_unique_price (a₁ a₂ : Fin n → ℝ) {P p : ℝ}
    (hP : 0 < P) (hp₀ : 0 < p) (hp : GaussianPowerSupergradient ![a₁, a₂] P p)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    (∫ x, inputPower x ∂μ.toMeasure) = P ∧
      ∀ q ≥ 0, GaussianPowerSupergradient ![a₁, a₂] P q → q = p := by
  have hslack := (gaussianMimo_penalized_optimal ![a₁, a₂] hP.le hp₀.le hp hμ hCμ).1
  have hfull := (sub_eq_zero.mp ((mul_eq_zero.mp hslack).resolve_left hp₀.ne')).symm
  refine ⟨hfull, ?_⟩
  have hex : ∃ x ∈ μ.toMeasure.support, 0 < inputPower x := by
    by_contra! h
    have hae : ∀ᵐ x ∂μ.toMeasure, inputPower x ≤ 0 := by
      filter_upwards [μ.toMeasure.support_mem_ae] with x hx using h x hx
    have hp := integral_nonpos_of_ae hae
    rw [hfull] at hp
    exact hP.not_ge hp
  obtain ⟨x, hx, hpos⟩ := hex
  intro q hq₀ hq
  have hPmax := twoDualPayoff_optimal a₁ a₂ hP.le hp₀.le hp hμ hCμ
  have hQmax := twoDualPayoff_optimal a₁ a₂ hP.le hq₀ hq hμ hCμ
  apply twoRow_stationary_price_eq a₁ a₂ x hpos
  · exact Eventually.of_forall fun t => by
      simpa only [one_smul] using (hQmax.1 (t • x)).trans (hQmax.2 x hx).ge
  · exact Eventually.of_forall fun t => by
      simpa only [one_smul] using (hPmax.1 (t • x)).trans (hPmax.2 x hx).ge

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``twoRow_stationary_price_eq, ``twoRow_full_power_and_unique_price] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
