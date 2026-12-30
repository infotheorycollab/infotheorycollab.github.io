import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorGammaEnvelope

/-!
# Matched output weights and their bulk and tail bounds
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The matched output weight uses the exact gamma coefficient between the
lower cutoff and four times the peak. -/
noncomputable def fractionalMatchedOutputWeight (d p θ B : ℝ) (k y : ℕ) : ℝ :=
  if (y : ℝ) < d * B then 1
  else if (y : ℝ) ≤ 4 * B then
    gammaOutputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k y
  else Real.exp (-(y : ℝ) / 4)

/-- The fractional matched weight meets the weighted KKT remainder
hypotheses on any fixed window extending beyond the gamma normalization. -/
theorem fractionalMatchedOutputWeight_bounds {d p θ r B κ : ℝ} {k : ℕ}
    (hθ : 0 < θ) (hθp : θ < p) (hpr : p < r) (hr : r < 1)
    (hd : d < 1) (hB : 0 < B)
    (hγ₀ : 0 < fractionalGammaScale θ B k) (hγ₁ : fractionalGammaScale θ B k ≤ 1)
    (hκ : Real.log 2 + 2 * (k : ℝ) * (p / θ) ≤ κ * B)
    (hwindow : ∀ y : ℕ, d * B ≤ (y : ℝ) → (y : ℝ) ≤ 4 * B → 2 * k ≤ y ∧ 0 < y ∧
      (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1) + ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) +
        (y : ℝ) * (fractionalGammaScale θ B k) ^ 2 ≤ Real.log 2) :
    let η := fractionalMatchedOutputWeight d p θ B k
    (∀ y, 0 < η y) ∧
    (∀ y : ℕ, d * B ≤ (y : ℝ) → (y : ℝ) ≤ r * B → η y ≤ Real.exp (κ * B)) ∧
    (∀ y : ℕ, (y : ℝ) ≤ 4 * B → ¬ (d * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ r * B) → η y ≤ 2) ∧
    (∀ y : ℕ, 4 * B < (y : ℝ) → η y = Real.exp (-(y : ℝ) / 4)) := by
  intro η
  let χ := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
  have hp := hθ.trans hθp
  have hC := fractionalGammaNorm_pos (θ := θ) hp hB k
  have hγ₂ : fractionalGammaScale θ B k < 2 := by linarith
  have hdB : d * B < 4 * B := mul_lt_mul_of_pos_right (by linarith) hB
  have hmid (y : ℕ) (hyl : d * B ≤ (y : ℝ)) (hyr : (y : ℝ) ≤ 4 * B) : η y ≤ 2 * χ y := by
    obtain ⟨hky, hy₀, herr⟩ := hwindow y hyl hyr
    have h := (gammaOutputWeight_exp_bounds hC hγ₀.le hγ₁ hky hy₀).2
    dsimp only [η, fractionalMatchedOutputWeight]
    rw [if_neg (not_lt.mpr hyl), if_pos hyr]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact (Real.exp_le_exp.mpr herr).trans_eq (Real.exp_log (by norm_num))
    · exact gammaInputWeight_nonneg hC.le (Nat.cast_nonneg y) k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    dsimp only [η, fractionalMatchedOutputWeight]
    split_ifs
    · exact zero_lt_one
    · exact gammaOutputWeight_pos hC hγ₀ hγ₂ k y
    · exact Real.exp_pos _
  · intro y hyl hyr
    have hyr₄ : (y : ℝ) ≤ 4 * B := hyr.trans (mul_le_mul_of_nonneg_right (by linarith) hB.le)
    calc
      _ ≤ 2 * χ y := hmid y hyl hyr₄
      _ ≤ 2 * Real.exp (2 * (k : ℝ) * (p / θ)) :=
        mul_le_mul_of_nonneg_left (fractionalGammaInput_le_exp_scale hθ hθp.le hB
          (Nat.cast_nonneg y) k) (by norm_num)
      _ = Real.exp (Real.log 2 + 2 * (k : ℝ) * (p / θ)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := Real.exp_le_exp.mpr hκ
  · intro y hyr₄ hnot
    by_cases hyl : (y : ℝ) < d * B
    · dsimp only [η, fractionalMatchedOutputWeight]
      rw [if_pos hyl]
      norm_num
    · have hyl' := le_of_not_gt hyl
      have hyr : r * B < (y : ℝ) := lt_of_not_ge fun h => hnot ⟨hyl', h⟩
      have hy₀ : (0 : ℝ) < y := (mul_pos (hp.trans hpr) hB).trans hyr
      have hh := fractionalGammaHeight_right_cutoff hθ le_rfl hθp hpr
        ((le_div_iff₀ hB).mpr hyr.le)
      have hcoef : 0 ≤ 1 / θ - 1 / p :=
        sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hθ hθp.le)
      have hheight : fractionalGammaHeight p θ ((y : ℝ) / B) ≤ 0 :=
        hh.trans (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hpr.le) hcoef))
      have hχ : χ y ≤ 1 := by
        dsimp only [χ]
        rw [fractionalGammaInput_eq_exp_height hp hθ hB hy₀, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hheight
      exact (hmid y hyl' hyr₄).trans (by linarith only [hχ])
  · intro y hy
    dsimp only [η, fractionalMatchedOutputWeight]
    rw [if_neg (not_lt.mpr (hdB.trans hy).le), if_neg (not_le.mpr hy)]

run_cmd do
  let result := ``fractionalMatchedOutputWeight_bounds
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
