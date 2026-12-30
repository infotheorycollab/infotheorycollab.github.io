import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorCountExtraction

/-!
# Input-weight envelopes and the missing count tails
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem fractionalGammaInput_zero_le_one {p θ B : ℝ} (k : ℕ) :
    gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k 0 ≤ 1 := by
  cases k with
  | zero => simp [gammaInputWeight, fractionalGammaNorm, fractionalGammaScale]
  | succ k =>
    unfold gammaInputWeight
    rw [zero_pow (by omega), mul_zero]
    exact zero_le_one

/-- The arbitrary fractional gamma profile has a global exponential envelope. -/
theorem fractionalGammaInput_le_exp_scale {p θ B u : ℝ}
    (hθ : 0 < θ) (hθp : θ ≤ p) (hB : 0 < B) (hu : 0 ≤ u) (k : ℕ) :
    gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k u ≤
      Real.exp (2 * (k : ℝ) * (p / θ)) := by
  have hp := hθ.trans_le hθp
  rcases eq_or_lt_of_le hu with rfl | hu₀
  · exact (fractionalGammaInput_zero_le_one k).trans (Real.one_le_exp (by positivity))
  rw [fractionalGammaInput_eq_exp_height hp hθ hB hu₀]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let x := u / B
  have hx : 0 < x := div_pos hu₀ hB
  have hlog : Real.log (x / p) ≤ x / p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hp)
  have hdiv : x / p ≤ x / θ := div_le_div_of_nonneg_left hx.le hθ hθp
  change fractionalGammaHeight p θ x ≤ p / θ
  unfold fractionalGammaHeight
  rw [sub_div]
  linarith only [hlog, hdiv]

/-- The squared-root weight has half the logarithmic envelope. -/
theorem fractionalGammaInput_sqrt_le_exp_scale {p θ B u : ℝ}
    (hθ : 0 < θ) (hθp : θ ≤ p) (hB : 0 < B) (hu : 0 ≤ u) (k : ℕ) :
    Real.sqrt (gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k u) ≤
      Real.exp ((k : ℝ) * (p / θ)) := by
  have h := Real.sqrt_le_sqrt (fractionalGammaInput_le_exp_scale hθ hθp hB hu k)
  rw [← Real.exp_half, show 2 * (k : ℝ) * (p / θ) / 2 = (k : ℝ) * (p / θ) by ring] at h
  exact h

/-- On the small-count band, input weights are bounded either by their
negative logarithmic height or by the Poisson lower-tail decay. -/
theorem fractionalGammaInput_small_count_le_one {p θ B d d₀ u : ℝ}
    (hθ : 0 < θ) (hθp : θ ≤ p) (hB : 0 < B) (hd₀ : 0 < d₀) (hd : d ≤ d₀ / 2)
    (hu : 0 ≤ u) (k : ℕ) (hsmall : 2 * (k : ℝ) * (p / θ) ≤ d₀ * B / 1200)
    (hheight : ∀ x : ℝ, 0 < x → x ≤ d₀ → fractionalGammaHeight p θ x ≤ 0)
    {y : ℕ} (hy : (y : ℝ) ≤ d * B) :
    gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k u *
      poissonPmf u y ≤ 1 := by
  let χ := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
  have hp := hθ.trans_le hθp
  by_cases hulow : u ≤ d₀ * B
  · have hχ : χ u ≤ 1 := by
      rcases eq_or_lt_of_le hu with rfl | hu₀
      · exact fractionalGammaInput_zero_le_one k
      dsimp only [χ]
      rw [fractionalGammaInput_eq_exp_height hp hθ hB hu₀, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (hheight (u / B) (div_pos hu₀ hB) ((div_le_iff₀ hB).mpr hulow))
    simpa only [one_mul] using
      mul_le_mul hχ (poissonPmf_le_one hu y) (poissonPmf_nonneg hu y) zero_le_one
  · have hu₀ : 0 < u := (mul_pos hd₀ hB).trans (lt_of_not_ge hulow)
    have hyu : (y : ℝ) ≤ (94 / 100 : ℝ) * u := by
      have hyhalf : (y : ℝ) ≤ d₀ / 2 * B :=
        hy.trans (mul_le_mul_of_nonneg_right hd hB.le)
      linarith only [hyhalf, lt_of_not_ge hulow, hu₀]
    calc
      _ ≤ Real.exp (2 * (k : ℝ) * (p / θ)) * Real.exp (-u / 1200) :=
        mul_le_mul (fractionalGammaInput_le_exp_scale hθ hθp hB hu k)
          (poissonPmf_lo_tail_le hu₀ hyu) (poissonPmf_nonneg hu y) (Real.exp_nonneg _)
      _ ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        linarith only [hsmall, lt_of_not_ge hulow]

/-- Above the matched count band, the gamma weight preserves exponential
decay of the count likelihood. -/
theorem fractionalGammaInput_large_count_le_exp {p θ B u : ℝ}
    (hθ : 0 < θ) (hθp : θ ≤ p) (hB : 0 < B) (hu : 0 ≤ u) (huB : u ≤ B)
    (k : ℕ) (hsmall : 2 * (k : ℝ) * (p / θ) ≤ B / 3)
    {y : ℕ} (hy : 4 * B < (y : ℝ)) :
    gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k u *
      poissonPmf u y ≤ Real.exp (-(y : ℝ) / 4) := by
  calc
    _ ≤ Real.exp (2 * (k : ℝ) * (p / θ)) * Real.exp (-(y : ℝ) / 3) :=
      mul_le_mul (fractionalGammaInput_le_exp_scale hθ hθp hB hu k)
        (poissonPmf_hi_tail_le hB hu huB hy) (poissonPmf_nonneg hu y) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hsmall, hy])

run_cmd do
  for result in #[``fractionalGammaInput_le_exp_scale, ``fractionalGammaInput_sqrt_le_exp_scale,
      ``fractionalGammaInput_small_count_le_one, ``fractionalGammaInput_large_count_le_exp] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
