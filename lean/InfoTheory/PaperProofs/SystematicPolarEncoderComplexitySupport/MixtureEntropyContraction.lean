import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryEntropyGain
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixtureMrsGerber
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.EntropyContraction

/-! A uniform square-root entropy contraction for BMS channels. -/

open InfoTheory MeasureTheory Set

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem intermediate_entropy_gain :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Icc (1 / 8 : ℝ) (3 / 8),
      η ≤ binaryEntropy (2 * p * (1 - p)) - binaryEntropy p := by
  let g := fun p : ℝ => binaryEntropy (2 * p * (1 - p)) - binaryEntropy p
  have hmaps : MapsTo (fun p : ℝ => 2 * p * (1 - p)) (Icc (1 / 8 : ℝ) (3 / 8)) (Icc 0 1) := by
    intro p hp
    have hp0 : 0 ≤ p := by linarith [hp.1]
    have hp1 : p ≤ 1 := by linarith [hp.2]
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hp1), by nlinarith [sq_nonneg (p - 1 / 2)]⟩
  have hcont : ContinuousOn g (Icc (1 / 8 : ℝ) (3 / 8)) := by
    have h : Continuous (fun p : ℝ => 2 * p * (1 - p)) := by fun_prop
    exact (Bridge.binaryEntropy_continuousOn.comp h.continuousOn hmaps).sub
      (Bridge.binaryEntropy_continuousOn.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hcont
  refine ⟨g p, ?_, fun _ hu => hmin hu⟩
  apply sub_pos.mpr
  refine Bridge.binaryEntropy_strictMonoOn ⟨by linarith [hp.1], by linarith [hp.2]⟩
    ⟨(hmaps hp).1, by nlinarith [sq_nonneg (p - 1 / 2)]⟩ ?_
  have hprod := mul_pos (show 0 < p by linarith [hp.1]) (show 0 < 1 - 2 * p by linarith [hp.2])
  nlinarith only [hprod]

private theorem mixtureEntropy_gain :
    ∃ c : ℝ, c ∈ Ioc (0 : ℝ) (1 / 8) ∧ ∀ μ : ProbabilityMeasure OverlapLabel,
      c * (mixtureEntropy μ * (1 - mixtureEntropy μ)) ≤
        mixtureEntropy (minusOverlapMixture μ) - mixtureEntropy μ := by
  obtain ⟨η, hη, hmiddle⟩ := intermediate_entropy_gain
  let c : ℝ := min η (1 / 8)
  have hc : c ∈ Ioc (0 : ℝ) (1 / 8) := ⟨lt_min hη (by norm_num), min_le_right _ _⟩
  refine ⟨c, hc, fun μ => ?_⟩
  let h := mixtureEntropy μ
  let p := invBinaryEntropy h
  have hh : h ∈ Icc (0 : ℝ) 1 := mixtureEntropy_mem μ
  have hp : p ∈ Icc (0 : ℝ) (1 / 2) := Bridge.invBinaryEntropy_mem_Icc hh.1 hh.2
  have hentropy : binaryEntropy p = h := Bridge.binaryEntropy_invBinaryEntropy hh.1 hh.2
  have hconv : binaryConv p p = 2 * p * (1 - p) := by unfold binaryConv; ring
  have hmg : binaryEntropy (2 * p * (1 - p)) ≤ mixtureEntropy (minusOverlapMixture μ) := by
    rw [← hconv]
    exact mixtureMrsGerber μ
  have hnon : 0 ≤ h * (1 - h) := mul_nonneg hh.1 (by linarith [hh.2])
  change c * (h * (1 - h)) ≤ mixtureEntropy (minusOverlapMixture μ) - h
  by_cases hlo : p ≤ 1 / 8
  · have hgain := binaryEntropy_parity_gain_of_small hp.1 hlo
    rw [hentropy] at hgain
    calc
      _ ≤ (1 / 8 : ℝ) * (h * (1 - h)) := mul_le_mul_of_nonneg_right hc.2 hnon
      _ ≤ h / 8 := by nlinarith [sq_nonneg h]
      _ ≤ _ := by linarith only [hgain, hmg]
  · by_cases hhi : p ≤ 3 / 8
    · have hgain := hmiddle p ⟨(not_le.mp hlo).le, hhi⟩
      rw [hentropy] at hgain
      have hch : c * (h * (1 - h)) ≤ c := by
        apply mul_le_of_le_one_right hc.1.le
        nlinarith [sq_nonneg (h - 1 / 2)]
      exact hch.trans ((min_le_left η (1 / 8 : ℝ)).trans (by linarith only [hgain, hmg]))
    · have hprod := mul_nonneg (show 0 ≤ p - 3 / 8 by linarith) (show 0 ≤ 5 / 8 - p by linarith [hp.2])
      have hlarge := Solutions.RelayChannelSupport.ChongMotani.four_mul_le_binaryEntropy hp.1
        (hp.2.trans (by norm_num))
      rw [hentropy] at hlarge
      have hI : mixtureCapacity μ ≤ 1 / 16 := by
        have he : h = 1 - mixtureCapacity μ := mixtureEntropy_complement_capacity μ
        nlinarith only [hprod, hlarge, he]
      have hI0 := mixtureCapacity_nonneg μ
      have hIeq : h = 1 - mixtureCapacity μ := mixtureEntropy_complement_capacity μ
      have hquad := (bms_quadratic_capacity_decay μ).2.1.trans (bms_quadratic_capacity_decay μ).2.2.1
      have hsq := mul_le_mul_of_nonneg_right hI hI0
      rw [mixtureEntropy_complement_capacity]
      have ht : c * (h * (1 - h)) ≤ (1 - h) / 8 :=
        (mul_le_mul_of_nonneg_right hc.2 hnon).trans
          (by nlinarith [sq_nonneg (1 - h)])
      linarith only [ht, hquad, hsq, hIeq, hI0]

/-- Lemma A.2(a) for every BMS law represented as a probability measure of BSC labels. -/
theorem mixture_sqrtEntropyPotential_contraction :
    ∃ rho ∈ Ioo (0 : ℝ) 1, ∀ μ : ProbabilityMeasure OverlapLabel,
      (sqrtEntropyPotential (mixtureEntropy (minusOverlapMixture μ)) +
        sqrtEntropyPotential (mixtureEntropy (plusOverlapMixture μ))) / 2 ≤
        rho * sqrtEntropyPotential (mixtureEntropy μ) := by
  obtain ⟨c, hc, hgain⟩ := mixtureEntropy_gain
  let k := Real.sqrt (1 - c ^ 2 / 4)
  let rho := Real.sqrt ((1 + k) / 2)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk1 : k < 1 := by
    have hnc : 0 ≤ 1 - c ^ 2 / 4 := by nlinarith [hc.1, hc.2, mul_nonneg hc.1.le (sub_nonneg.mpr hc.2)]
    have hs := Real.sq_sqrt hnc
    dsimp [k]
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hs]
    nlinarith [sq_pos_of_pos hc.1]
  refine ⟨rho, ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, fun μ => ?_⟩
  · dsimp [rho]
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by linarith)]
    linarith
  · let h := mixtureEntropy μ
    let d := mixtureEntropy (minusOverlapMixture μ) - h
    have hh : h ∈ Icc (0 : ℝ) 1 := mixtureEntropy_mem μ
    have hd0 : 0 ≤ d := (mul_nonneg hc.1.le (mul_nonneg hh.1 (by linarith [hh.2]))).trans (hgain μ)
    have hminus : h + d = mixtureEntropy (minusOverlapMixture μ) := by dsimp [d]; ring
    have hsum : mixtureEntropy (minusOverlapMixture μ) + mixtureEntropy (plusOverlapMixture μ) = 2 * h := by
      dsimp [h]
      rw [mixtureEntropy_complement_capacity, mixtureEntropy_complement_capacity,
        mixtureEntropy_complement_capacity, ← plusMixtureCapacity_eq]
      linarith only [mixtureCapacity_child_conservation μ]
    have hplus : h - d = mixtureEntropy (plusOverlapMixture μ) := by linarith only [hsum, hminus]
    have hdleft : d ≤ h := sub_nonneg.mp (hplus.symm ▸ (mixtureEntropy_mem (plusOverlapMixture μ)).1)
    have hdright : d ≤ 1 - h := by linarith only [hminus, (mixtureEntropy_mem (minusOverlapMixture μ)).2]
    have hstep := sqrtEntropyPotential_step hh hd0 hdleft hdright
      ⟨hc.1.le, hc.2.trans (by norm_num)⟩ (hgain μ)
    rwa [hminus, hplus] at hstep

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
