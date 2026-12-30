import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedBmsRate

/-! Fixed-depth warmup estimates for the masses of the two polarized ends. -/

open MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem wordEventFraction_endpoint_mass {k : ℕ} (I : Word k → ℝ)
    (d avg : ℝ) (hd : 0 ≤ d) (hRange : ∀ w, I w ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∑ w, I w = (2 : ℝ) ^ k * avg) :
    |wordEventFraction (fun w => 1 - I w ≤ d) - avg| ≤
      d + wordEventFraction (fun w => d < I w ∧ d < 1 - I w) := by
  classical
  let g (w : Word k) := @ite ℝ (1 - I w ≤ d) (Classical.propDecidable _) 1 0
  let b (w : Word k) := @ite ℝ (d < I w ∧ d < 1 - I w) (Classical.propDecidable _) 1 0
  have hPoint (w : Word k) : |g w - I w| ≤ d + b w := by
    by_cases hEnd : 1 - I w ≤ d
    · have hNot : ¬ (d < I w ∧ d < 1 - I w) := fun h => not_lt_of_ge hEnd h.2
      simpa only [g, b, ite_eq_left hEnd, ite_eq_right hNot, add_zero,
        abs_of_nonneg (sub_nonneg.mpr (hRange w).2)] using hEnd
    · by_cases hOther : I w ≤ d
      · have hNot : ¬ (d < I w ∧ d < 1 - I w) := fun h => not_lt_of_ge hOther h.1
        simpa only [g, b, ite_eq_right hEnd, ite_eq_right hNot, zero_sub, abs_neg,
          abs_of_nonneg (hRange w).1, add_zero] using hOther
      · have hMid : d < I w ∧ d < 1 - I w := ⟨lt_of_not_ge hOther, lt_of_not_ge hEnd⟩
        simp only [b, g, ite_eq_right hEnd, ite_eq_left hMid, zero_sub, abs_neg,
          abs_of_nonneg (hRange w).1]
        linarith only [(hRange w).2, hd]
  have hSum : |(∑ w, g w) - (2 : ℝ) ^ k * avg| ≤ (2 : ℝ) ^ k * d + ∑ w, b w := by
    rw [← hMean, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ w, |g w - I w| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun w => g w - I w)
      _ ≤ ∑ w, (d + b w) := Finset.sum_le_sum fun w _ => hPoint w
      _ = _ := by simp [Finset.sum_add_distrib, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
  have hN : 0 < (2 : ℝ) ^ k := by positivity
  rw [wordEventFraction_indicator, wordEventFraction_indicator]
  change |(∑ w, g w) / (2 : ℝ) ^ k - avg| ≤ d + (∑ w, b w) / (2 : ℝ) ^ k
  rw [show (∑ w, g w) / (2 : ℝ) ^ k - avg = ((∑ w, g w) - (2 : ℝ) ^ k * avg) / (2 : ℝ) ^ k by
      field_simp [hN.ne'], abs_div, abs_of_nonneg hN.le]
  apply (div_le_iff₀ hN).mpr
  convert hSum using 1
  field_simp [hN.ne']

/-- A warmup length depending only on the desired accuracy and endpoint
    threshold yields the two capacity-weighted prefix masses. -/
theorem mixturePolar_warmup_mass (μ : ProbabilityMeasure OverlapLabel) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ,
      let d := entropyEntranceThreshold n
      let cap (w : Word s) := mixtureCapacity (mixturePath μ w)
      |wordEventFraction (fun w => 1 - cap w ≤ d) - mixtureCapacity μ| ≤ d + η ∧
      |wordEventFraction (fun w => cap w ≤ d) - (1 - mixtureCapacity μ)| ≤ d + η := by
  obtain ⟨ρ,hρ,hContraction⟩ := mixture_sqrtEntropyPotential_contraction
  let m : ℝ := 2 + 1 / η
  have hm : 2 ≤ m := le_add_of_nonneg_right (one_div_nonneg.mpr hη.le)
  have hRate : 1 / (4 * m ^ 2) ≤ η := by
    have hp : 0 < 4 * m ^ 2 := by positivity
    apply (div_le_iff₀ hp).mpr
    have hEtaM : η * m ≥ 1 := by
      dsimp [m]
      have hmη : η * (2 + 1 / η) = 2 * η + 1 := by field_simp [hη.ne']
      linarith only [hmη,hη]
    have h := mul_le_mul_of_nonneg_right hEtaM (show 0 ≤ 4*m by positivity)
    nlinarith only [h,hm]
  let s := ⌈((n : ℝ) + 2 + 2 * InfoTheory.log2 (2 * m)) / InfoTheory.log2 (1 / ρ)⌉₊
  let d := entropyEntranceThreshold n
  let cap (w : Word s) := mixtureCapacity (mixturePath μ w)
  let ent (w : Word s) := mixtureEntropy (mixturePath μ w)
  have hFirst := polarFirstStage_fraction_le minusOverlapMixture plusOverlapMixture mixtureEntropy hρ hm
    hContraction s n (Nat.le_ceil _) μ
  have hMiddle : wordEventFraction (fun w => d < cap w ∧ d < 1 - cap w) ≤ η := by
    apply (wordEventFraction_mono (event := fun w => d < cap w ∧ d < 1 - cap w)
      (larger := fun w : Word s => d < ent w ∧ d < 1 - ent w) ?_).trans ?_
    · intro w hw
      have he : ent w = 1 - cap w := by exact mixtureEntropy_complement_capacity _
      constructor <;> linarith only [he,hw.1,hw.2]
    · exact hFirst.trans hRate
  have hCap (w : Word s) : cap w ∈ Set.Icc (0 : ℝ) 1 := by
    have h := mixtureEntropy_mem (mixturePath μ w)
    have he := mixtureEntropy_complement_capacity (mixturePath μ w)
    exact ⟨by linarith only [h.2,he], by linarith only [h.1,he]⟩
  have hMean := mixtureCapacity_prefix_average μ s
  have hMean' : (∑ w : Word s, (1 - cap w)) = (2 : ℝ) ^ s * (1 - mixtureCapacity μ) := by
    rw [Finset.sum_sub_distrib]
    change (∑ _w : Word s, (1 : ℝ)) - (∑ w : Word s, cap w) = _
    rw [show (∑ w : Word s, cap w) = _ from hMean]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    ring
  refine ⟨s, ?_, ?_⟩
  · exact (wordEventFraction_endpoint_mass cap d _ (entropyEntranceThreshold_pos n).le hCap hMean).trans
      (add_le_add_right hMiddle _)
  · have h := wordEventFraction_endpoint_mass (fun w => 1 - cap w) d _ (entropyEntranceThreshold_pos n).le
      (fun w => ⟨by linarith only [(hCap w).2], by linarith only [(hCap w).1]⟩) hMean'
    simp only [sub_sub_cancel] at h
    rw [show (fun w => d < 1 - cap w ∧ d < cap w) = (fun w => d < cap w ∧ d < 1 - cap w) by
      funext w; exact propext and_comm] at h
    exact h.trans (add_le_add_right hMiddle _)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
