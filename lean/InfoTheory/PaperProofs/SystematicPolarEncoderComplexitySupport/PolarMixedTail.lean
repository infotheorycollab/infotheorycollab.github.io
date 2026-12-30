import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixturePolarTail
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.EntropyTailTransfer

/-! Endpoint certificates for the mixed-prefix conclusion of Lemma A.2(b). -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The Bhattacharyya-threshold information predicate on words. -/
def mixtureThresholdInformation {n : ℕ} (μ : ProbabilityMeasure OverlapLabel) (f : ℝ) (w : Word n) : Prop :=
  mixtureOverlap (mixturePath μ w) < Real.exp (-f * Real.log 2)

private theorem mixtureOverlap_amplification (U : ProbabilityMeasure OverlapLabel) :
    mixtureOverlap (minusOverlapMixture U) ≤ 2 * mixtureOverlap U ∧
    mixtureOverlap (plusOverlapMixture U) ≤ 2 * mixtureOverlap U := by
  constructor
  · exact (mixtureOverlap_minus_bounds U).2.trans (by nlinarith [sq_nonneg (mixtureOverlap U)])
  · rw [mixtureOverlap_plus_sq]
    nlinarith [mul_nonneg (mixtureOverlap_nonneg U) (sub_nonneg.mpr (mixtureOverlap_le_one U))]

private theorem mixtureDeficit_amplification (U : ProbabilityMeasure OverlapLabel) :
    1 - mixtureOverlap (minusOverlapMixture U) ≤ 2 * (1 - mixtureOverlap U) ∧
    1 - mixtureOverlap (plusOverlapMixture U) ≤ 2 * (1 - mixtureOverlap U) := by
  constructor
  · linarith only [mixtureOverlap_le_minus U, mixtureOverlap_le_one U]
  · rw [mixtureOverlap_plus_sq]
    nlinarith [sq_nonneg (1 - mixtureOverlap U)]

private theorem polarThreshold_margin (s t : ℕ) (f : ℝ) :
    (2 : ℝ) ^ t * Real.exp (-((s : ℝ) + t + f + 2) * Real.log 2) ≤ Real.exp (-f * Real.log 2) / 4 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ = Real.exp (-(s + f + 2) * Real.log 2) := by
      conv_lhs =>
        lhs
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(f + 2) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hlog.le]
    _ = _ := by
      rw [show -(f + 2) * Real.log 2 = -f * Real.log 2 + -((2 : ℕ) * Real.log 2) by norm_num; ring,
        Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num [div_eq_mul_inv]

private theorem wordEventFraction_filter {n : ℕ} (event : Word n → Prop) [DecidablePred event] :
    wordEventFraction event = ((Finset.univ.filter event).card : ℝ) / 2 ^ n := by
  unfold wordEventFraction
  exact congrArg (fun set : Finset (Word n) => (set.card : ℝ) / 2 ^ n)
    (Finset.filter_congr_decidable Finset.univ event (Classical.decPred event))

theorem mixture_mixedDensity_le_endpointFailure {s t : ℕ} (μ : ProbabilityMeasure OverlapLabel)
    (f : ℝ) (hf : 1 ≤ f) :
    let M : ℝ := s + t + f + 2
    (mixedDensity (mixtureThresholdInformation μ f : Word (s + t) → Prop) s : ℝ) ≤
      wordEventFraction (fun w : Word s => Real.exp (-M * Real.log 2) ≤ mixtureOverlap (mixturePath μ w) ∧
        Real.exp (-M * Real.log 2) ≤ mixtureCapacity (mixturePath μ w)) := by
  classical
  let M : ℝ := s + t + f + 2
  let τ := Real.exp (-f * Real.log 2)
  let P : Word (s + t) → Prop := mixtureThresholdInformation μ f
  let good := fun w : Word s => mixtureOverlap (mixturePath μ w) < Real.exp (-M * Real.log 2)
  let bad := fun w : Word s => mixtureCapacity (mixturePath μ w) < Real.exp (-M * Real.log 2)
  have hτ : 0 < τ := Real.exp_pos _
  have hτhalf : τ ≤ 1 / 2 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0 ≤ f - 1 by linarith) hlog.le])
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hmargin : (2 : ℝ) ^ t * Real.exp (-M * Real.log 2) ≤ τ / 4 := polarThreshold_margin s t f
  have hgood (w : Word s) (hw : good w) (u : Word t) : suffixSlice P w u := by
    change mixtureOverlap (mixturePath μ (joinWords s t (w, u))) < τ
    rw [mixturePath_join]
    have hgrow := syntheticPrefix_growth_upper minusOverlapMixture plusOverlapMixture mixtureOverlap
      (by norm_num : (0 : ℝ) ≤ 2) (fun U => (mixtureOverlap_amplification U).1)
      (fun U => (mixtureOverlap_amplification U).2) (mixturePath μ w) (List.ofFn u)
    have hstep : mixtureOverlap (mixturePath (mixturePath μ w) u) ≤
        (2 : ℝ) ^ t * mixtureOverlap (mixturePath μ w) := by simpa only [mixturePath, List.length_ofFn] using hgrow
    exact hstep.trans_lt ((mul_lt_mul_of_pos_left hw (by positivity)).trans_le
      (hmargin.trans (by linarith only [hτ])))
  have hbad (w : Word s) (hw : bad w) (u : Word t) : ¬suffixSlice P w u := by
    change ¬mixtureOverlap (mixturePath μ (joinWords s t (w, u))) < τ
    rw [mixturePath_join, not_lt]
    let U := mixturePath μ w
    have hdef : 1 - mixtureOverlap U ≤ mixtureCapacity U := by
      linarith only [(mixtureEntropy_overlapBounds U).2, mixtureEntropy_complement_capacity U]
    have hgrow := syntheticPrefix_growth_upper minusOverlapMixture plusOverlapMixture
      (fun U => 1 - mixtureOverlap U) (by norm_num : (0 : ℝ) ≤ 2)
      (fun U => (mixtureDeficit_amplification U).1) (fun U => (mixtureDeficit_amplification U).2) U (List.ofFn u)
    have hstep : 1 - mixtureOverlap (mixturePath U u) ≤ (2 : ℝ) ^ t * (1 - mixtureOverlap U) := by
      simpa only [mixturePath, List.length_ofFn] using hgrow
    have hfinal := hstep.trans (((mul_le_mul_of_nonneg_left hdef (by positivity)).trans
      (mul_le_mul_of_nonneg_left hw.le (by positivity))).trans hmargin)
    change τ ≤ mixtureOverlap (mixturePath U u)
    linarith only [hfinal, hτhalf]
  have hc := mixedDensity_le_uncertified P good bad hgood hbad
  have he (w : Word s) : ¬(good w ∨ bad w) →
      Real.exp (-M * Real.log 2) ≤ mixtureOverlap (mixturePath μ w) ∧
        Real.exp (-M * Real.log 2) ≤ mixtureCapacity (mixturePath μ w) := by
    simp [good, bad]
  have hcast : (mixedDensity P s : ℝ) ≤ wordEventFraction (fun w => ¬(good w ∨ bad w)) := by
    rw [wordEventFraction_filter]
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
      ((Rat.cast_le (K := ℝ)).2 hc)
  exact hcast.trans (wordEventFraction_mono he)

/-- At `M = m + f + 2`, the same endpoint-tail bound controls the mixed fraction
whenever there are suffix depths below the tested prefix. -/
theorem mixture_mixedDensity_tail {rho : ℝ} (μ : ProbabilityMeasure OverlapLabel) {m s : ℕ}
    (f : ℝ) (hm : 2 ≤ m) (hf : 1 ≤ f) (hs : s < m)
    (hrho : rho ∈ Set.Ioo (0 : ℝ) 1)
    (hstep : ∀ U : ProbabilityMeasure OverlapLabel,
      (sqrtEntropyPotential (mixtureEntropy (minusOverlapMixture U)) +
        sqrtEntropyPotential (mixtureEntropy (plusOverlapMixture U))) / 2 ≤
        rho * sqrtEntropyPotential (mixtureEntropy U))
    (hdepth : let M : ℝ := m + f + 2
      polarPrefixDepth rho m (polarSuffixDepth M) + polarSuffixDepth M ≤ s) :
    (mixedDensity (mixtureThresholdInformation μ f : Word m → Prop) s : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2) := by
  let M : ℝ := m + f + 2
  let t := m - s
  have hlen : s + t = m := Nat.add_sub_of_le hs.le
  have hM : (s : ℝ) + t + f + 2 = M := by
    rw [← Nat.cast_add, hlen]
  have htail := mixture_twoStage_tail_at_ceilings μ s hrho (by exact_mod_cast hm : (2 : ℝ) ≤ m)
    (show (m : ℝ) + 2 ≤ M by dsimp [M]; linarith) hstep hdepth
  have hmix := mixture_mixedDensity_le_endpointFailure (s := s) (t := t) μ f hf
  simp only [hM] at hmix
  exact Eq.ndrec (motive := fun length =>
    (mixedDensity (mixtureThresholdInformation μ f : Word length → Prop) s : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2))
    (hmix.trans htail) hlen

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
