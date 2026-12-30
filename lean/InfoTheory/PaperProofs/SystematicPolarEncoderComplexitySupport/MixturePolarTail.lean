import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixtureEntropyContraction
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarStageOne
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarStageTwo

/-! The two-stage entropy and endpoint decomposition on actual BMS mixture transforms. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def mixturePath {n : ℕ} (μ : ProbabilityMeasure OverlapLabel) (w : Word n) :
    ProbabilityMeasure OverlapLabel := syntheticPrefix minusOverlapMixture plusOverlapMixture μ (List.ofFn w)

private theorem syntheticPrefix_append {Channel : Type*} (minus plus : Channel → Channel)
    (U : Channel) (u v : List Bool) :
    syntheticPrefix minus plus U (u ++ v) = syntheticPrefix minus plus (syntheticPrefix minus plus U u) v := by
  induction u generalizing U with
  | nil => rfl
  | cons b u ih => cases b <;> simp [syntheticPrefix, ih]

theorem mixturePath_join {k n : ℕ} (μ : ProbabilityMeasure OverlapLabel) (u : Word k) (v : Word n) :
    mixturePath μ (joinWords k n (u, v)) = mixturePath (mixturePath μ u) v := by
  unfold mixturePath
  change syntheticPrefix minusOverlapMixture plusOverlapMixture μ (List.ofFn (Fin.append u v)) = _
  rw [List.ofFn_fin_append, syntheticPrefix_append]

private theorem overlap_le_entrance_pow (n : ℕ) (μ : ProbabilityMeasure OverlapLabel)
    (h : mixtureEntropy μ ≤ entropyEntranceThreshold n) : mixtureOverlap μ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  apply (sq_le_sq₀ (mixtureOverlap_nonneg μ) (by positivity)).mp
  rw [← pow_mul]
  apply (mixtureEntropy_overlapBounds μ).1.trans (h.trans ?_)
  unfold entropyEntranceThreshold
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private theorem twice_capacity_le_entrance_pow (n : ℕ) (μ : ProbabilityMeasure OverlapLabel)
    (h : mixtureCapacity μ ≤ entropyEntranceThreshold n) : 2 * mixtureCapacity μ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hδ : entropyEntranceThreshold n ≤ (1 / 2 : ℝ) ^ (n + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ 2 * (1 / 2 : ℝ) ^ (n + 2) := mul_le_mul_of_nonneg_left (h.trans hδ) (by norm_num)
    _ = _ := by rw [show n + 2 = n + 1 + 1 by omega, pow_succ]; ring

/-- The endpoint failure probability at any pair of depths satisfying the stated
first- and second-stage inequalities. -/
theorem mixture_twoStage_tail (μ : ProbabilityMeasure OverlapLabel) {rho m M : ℝ} (k n : ℕ)
    (hrho : rho ∈ Set.Ioo (0 : ℝ) 1) (hm : 2 ≤ m) (hM : m + 2 ≤ M)
    (hstep : ∀ U : ProbabilityMeasure OverlapLabel,
      (sqrtEntropyPotential (mixtureEntropy (minusOverlapMixture U)) +
        sqrtEntropyPotential (mixtureEntropy (plusOverlapMixture U))) / 2 ≤
        rho * sqrtEntropyPotential (mixtureEntropy U))
    (hk : (n + 2 + 2 * InfoTheory.log2 (2 * m)) / InfoTheory.log2 (1 / rho) ≤ (k : ℝ))
    (hn : 12 * InfoTheory.log2 (2 * M) ≤ n) :
    wordEventFraction (fun w : Word (k + n) => Real.exp (-M * Real.log 2) ≤ mixtureOverlap (mixturePath μ w) ∧
      Real.exp (-M * Real.log 2) ≤ mixtureCapacity (mixturePath μ w)) ≤ 1 / (2 * m ^ 2) := by
  classical
  let middle := fun u : Word k => entropyEntranceThreshold n < mixtureEntropy (mixturePath μ u) ∧
    entropyEntranceThreshold n < 1 - mixtureEntropy (mixturePath μ u)
  let failure := fun w : Word (k + n) => Real.exp (-M * Real.log 2) ≤ mixtureOverlap (mixturePath μ w) ∧
    Real.exp (-M * Real.log 2) ≤ mixtureCapacity (mixturePath μ w)
  have hfirst : wordEventFraction middle ≤ 1 / (4 * m ^ 2) :=
    polarFirstStage_fraction_le minusOverlapMixture plusOverlapMixture mixtureEntropy hrho hm hstep k n hk μ
  have hsecond (u : Word k) (hu : ¬middle u) :
      wordEventFraction (fun v => failure (joinWords k n (u, v))) ≤ 1 / (4 * m ^ 2) := by
    let U := mixturePath μ u
    by_cases hg : mixtureEntropy U ≤ entropyEntranceThreshold n
    · have hZ := overlap_le_entrance_pow n U hg
      have hmono := wordEventFraction_mono
        (event := fun v => failure (joinWords k n (u, v)))
        (larger := fun v : Word n => Real.exp (-M * Real.log 2) ≤ mixtureOverlap (mixturePath U v))
        (fun v hv => by simpa only [failure, mixturePath_join] using hv.1)
      apply hmono.trans
      exact polarEndpoint_fraction_le minusOverlapMixture plusOverlapMixture mixtureOverlap
        mixtureOverlap_nonneg (fun V => (mixtureOverlap_minus_bounds V).2.trans (by nlinarith [sq_nonneg (mixtureOverlap V)]))
        (fun V => (mixtureOverlap_plus_sq V).le) U n hm hM hn hZ
    · have hb : mixtureCapacity U ≤ entropyEntranceThreshold n := by
        have hη : 1 - mixtureEntropy U ≤ entropyEntranceThreshold n := by
          by_contra! h
          exact hu ⟨lt_of_not_ge hg, h⟩
        linarith only [hη, mixtureEntropy_complement_capacity U]
      have hI := twice_capacity_le_entrance_pow n U hb
      have hmono := wordEventFraction_mono
        (event := fun v => failure (joinWords k n (u, v)))
        (larger := fun v : Word n => Real.exp (-M * Real.log 2) ≤ 2 * mixtureCapacity (mixturePath U v))
        (fun v hv => by
          have hs := hv.2
          change Real.exp (-M * Real.log 2) ≤ mixtureCapacity (mixturePath μ (joinWords k n (u, v))) at hs
          rw [mixturePath_join] at hs
          linarith only [hs, mixtureCapacity_nonneg (mixturePath U v)])
      apply hmono.trans
      exact polarEndpoint_fraction_le_swapped minusOverlapMixture plusOverlapMixture
        (fun V => 2 * mixtureCapacity V) (fun V => mul_nonneg (by norm_num) (mixtureCapacity_nonneg V))
        (fun V => by linarith only [(bms_quadratic_capacity_decay V).1])
        (fun V => by
          have hh := (bms_quadratic_capacity_decay V).2.1.trans (bms_quadratic_capacity_decay V).2.2.1
          nlinarith only [hh]) U n hm hM hn hI
  have h := wordEventFraction_twoStage middle failure (show 0 ≤ 1 / (4 * m ^ 2) by positivity) hfirst hsecond
  apply h.trans
  rw [← add_div]
  ring_nf
  exact le_rfl

theorem mixture_twoStage_tail_at_ceilings (μ : ProbabilityMeasure OverlapLabel) {rho m M : ℝ} (s : ℕ)
    (hrho : rho ∈ Set.Ioo (0 : ℝ) 1) (hm : 2 ≤ m) (hM : m + 2 ≤ M)
    (hstep : ∀ U : ProbabilityMeasure OverlapLabel,
      (sqrtEntropyPotential (mixtureEntropy (minusOverlapMixture U)) +
        sqrtEntropyPotential (mixtureEntropy (plusOverlapMixture U))) / 2 ≤
        rho * sqrtEntropyPotential (mixtureEntropy U))
    (hs : polarPrefixDepth rho m (polarSuffixDepth M) + polarSuffixDepth M ≤ s) :
    wordEventFraction (fun w : Word s => Real.exp (-M * Real.log 2) ≤ mixtureOverlap (mixturePath μ w) ∧
      Real.exp (-M * Real.log 2) ≤ mixtureCapacity (mixturePath μ w)) ≤ 1 / (2 * m ^ 2) := by
  let n := polarSuffixDepth M
  let k := s - n
  have hn_s : n ≤ s := (Nat.le_add_left n (polarPrefixDepth rho m n)).trans hs
  have hkn : k + n = s := Nat.sub_add_cancel hn_s
  have hk : polarPrefixDepth rho m n ≤ k := (Nat.le_sub_of_add_le hs)
  have hk' : (n + 2 + 2 * InfoTheory.log2 (2 * m)) / InfoTheory.log2 (1 / rho) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hn : 12 * InfoTheory.log2 (2 * M) ≤ (n : ℝ) := Nat.le_ceil _
  exact hkn ▸ mixture_twoStage_tail μ k n hrho hm hM hstep hk' hn

/-- One pair of constants works for the entropy contraction and for the printed
two-stage tail at every depth above the two ceilings. -/
theorem universal_mixture_polarization_tail :
    ∃ rho ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 4 ≤ C ∧
      (∀ U : ProbabilityMeasure OverlapLabel,
        (sqrtEntropyPotential (mixtureEntropy (minusOverlapMixture U)) +
          sqrtEntropyPotential (mixtureEntropy (plusOverlapMixture U))) / 2 ≤
          rho * sqrtEntropyPotential (mixtureEntropy U)) ∧
      ∀ (μ : ProbabilityMeasure OverlapLabel) (m M : ℝ) (s : ℕ), 2 ≤ m → m + 2 ≤ M →
        (polarPrefixDepth rho m (polarSuffixDepth M) + polarSuffixDepth M ≤ ⌈C * InfoTheory.log2 M⌉₊) ∧
        (polarPrefixDepth rho m (polarSuffixDepth M) + polarSuffixDepth M ≤ s →
          wordEventFraction (fun w : Word s => Real.exp (-M * Real.log 2) ≤ mixtureOverlap (mixturePath μ w) ∧
            Real.exp (-M * Real.log 2) ≤ mixtureCapacity (mixturePath μ w)) ≤ 1 / (2 * m ^ 2)) := by
  obtain ⟨rho, hrho, hstep⟩ := mixture_sqrtEntropyPotential_contraction
  obtain ⟨C, hC, hdepth⟩ := polarStageDepth_log_bound hrho
  exact ⟨rho, hrho, C, hC, hstep, fun μ m M s hm hM =>
    ⟨hdepth m M hm hM, fun hs => mixture_twoStage_tail_at_ceilings μ s hrho hm hM hstep hs⟩⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
