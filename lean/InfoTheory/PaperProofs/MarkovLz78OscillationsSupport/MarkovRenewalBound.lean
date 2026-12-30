import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovRenewalPaths
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordStreamPrefix
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalSeparatedEnvelope
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The actual Markov renewal iterates are path expectations. Positive
transition costs give a uniform absolute renewal series bound. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private def streamWalkCost {s : ℕ} (M : PosMarkov s) (i : Fin s) (w : ℕ → Fin s) (n : ℕ) : ℝ :=
  markovWalkCost M i (List.ofFn (observedSuffix n w))

private theorem streamWalkCost_add_step {s : ℕ} (M : PosMarkov s) (i : Fin s)
    (w : ℕ → Fin s) (n : ℕ) :
    streamWalkCost M i w n + (-Real.log M.pMax) ≤ streamWalkCost M i w (n + 1) := by
  unfold streamWalkCost
  have hSplit : List.ofFn (observedSuffix (n + 1) w) =
      List.ofFn (observedSuffix n w) ++ [w (n + 1)] := by
    rw [List.ofFn_succ_last]
    rfl
  rw [hSplit, markovWalkCost_append]
  simp only [markovWalkCost, add_zero]
  exact add_le_add_right (neg_le_neg (Real.log_le_log (M.pos _ _) (M.le_pMax _ _))) _

/-- Actual reward read at time `n` from the trajectory. -/
def streamReward {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (i : Fin s) (x : ℝ) (n : ℕ) (w : ℕ → Fin s) : ℝ :=
  f ((List.ofFn (observedSuffix n w)).getLastD i) (x - streamWalkCost M i w n)

private theorem measurable_streamReward {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (i : Fin s) (x : ℝ) (n : ℕ) : Measurable (streamReward M f i x n) := by
  let g (a : Fin n → Fin s) := f ((List.ofFn a).getLastD i)
    (x - markovWalkCost M i (List.ofFn a))
  exact (Measurable.of_discrete (f := g)).comp (measurable_observedSuffix n)

/-- The finite renewal iterate is the expectation of its trajectory reward. -/
theorem renewalOp_iterate_eq_streamIntegral {s : ℕ} (M : PosMarkov s)
    (f : Fin s → ℝ → ℝ) (i : Fin s) (x : ℝ) (n : ℕ) :
    (renewalOp M)^[n] f i x = ∫ w, streamReward M f i x n w ∂(markovWordStreamLaw M i) := by
  let g (a : Fin n → Fin s) := f ((List.ofFn a).getLastD i)
    (x - markovWalkCost M i (List.ofFn a))
  change (renewalOp M)^[n] f i x = ∫ w, g (observedSuffix n w) ∂(markovWordStreamLaw M i)
  rw [← integral_map (measurable_observedSuffix n).aemeasurable
      (Measurable.of_discrete (f := g)).aestronglyMeasurable,
    markovWordStream_suffix_map, PMF.integral_eq_sum, renewalOp_iterate_eq_markovWordSum]
  rfl

/-- The absolute Markov reward series is summable with a geometric bound
uniform in its evaluation point and starting state. -/
theorem markovRenewal_abs_series_bound {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (i : Fin s) (x : ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hReward : ∀ j y, |f j y| ≤ C * Real.exp (-c * |y|)) :
    Summable (fun n => |(renewalOp M)^[n] f i x|) ∧
      (∑' n, |(renewalOp M)^[n] f i x|) ≤ 2 * C / (1 - Real.exp (c * Real.log M.pMax)) := by
  let μ := markovWordStreamLaw M i
  let g := streamReward M f i x
  let δ := -Real.log M.pMax
  let B := 2 * C / (1 - Real.exp (c * Real.log M.pMax))
  have hδ : 0 < δ := neg_pos.mpr (Real.log_neg M.pMax_pos M.pMax_lt_one)
  have hInt (n : ℕ) : Integrable (g n) μ := by
    refine Integrable.of_bound (measurable_streamReward M f i x n).aestronglyMeasurable C
      (ae_of_all _ fun w => ?_)
    have hExp : Real.exp (-c * |x - streamWalkCost M i w n|) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _)
    exact (hReward _ _).trans ((mul_le_mul_of_nonneg_left hExp hC).trans_eq (mul_one C))
  have hSum (m : ℕ) : ∑ n ∈ Finset.range m, |(renewalOp M)^[n] f i x| ≤ B := by
    calc
      _ ≤ ∑ n ∈ Finset.range m, ∫ w, |g n w| ∂μ := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [renewalOp_iterate_eq_streamIntegral M f i x n]
        exact abs_integral_le_integral_abs
      _ = ∫ w, ∑ n ∈ Finset.range m, |g n w| ∂μ :=
        (integral_finsetSum _ (fun n _ => (hInt n).abs)).symm
      _ ≤ ∫ _ : ℕ → Fin s, B ∂μ := by
        apply integral_mono (integrable_finsetSum _ (fun n _ => (hInt n).abs)) (integrable_const _)
        intro w
        calc
          _ ≤ ∑ n ∈ Finset.range m, C * Real.exp (-c * |x - streamWalkCost M i w n|) :=
            Finset.sum_le_sum fun n _ => hReward _ _
          _ ≤ C * (2 / (1 - Real.exp (-c * δ))) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (separatedWalk_exp_envelope (streamWalkCost M i w)
              hδ hc (streamWalkCost_add_step M i w) x m) hC
          _ = _ := by
            have hExp : -c * δ = c * Real.log M.pMax := by dsimp [δ]; ring
            rw [hExp]
            unfold B
            ring
      _ = B := by simp [μ]
  exact ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) hSum,
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hSum⟩

/-- Weight times reward of one finite Markov path. -/
def markovPathReward {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (i : Fin s) (x : ℝ) (w : List (Fin s)) : ℝ :=
  transitionPathProduct M i w * f (w.getLastD i) (x - markovWalkCost M i w)

private theorem markovPathReward_ofFn {s n : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (i : Fin s) (x : ℝ) (w : Fin n → Fin s) :
    markovPathReward M f i x (List.ofFn w) = (markovSuffixPMF M n i w).toReal *
      f ((List.ofFn w).getLastD i) (x - markovWalkCost M i (List.ofFn w)) := by
  rw [markovPathReward, markovSuffixPMF_real_eq_pathProduct]

/-- The renewal series is absolutely summable over individual finite
paths, so grouping visits by first-hit and return blocks is legitimate. -/
theorem renewalSeries_eq_path_tsum {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (hf : IsExpDecayReward f) (i : Fin s) (x : ℝ) :
    Summable (fun w => |markovPathReward M f i x w|) ∧
      renewalSeries M f i x = ∑' w : List (Fin s), markovPathReward M f i x w := by
  obtain ⟨C, c, hC, hc, hBound⟩ := hf.2
  let absF (j : Fin s) (y : ℝ) := |f j y|
  let g (w : Σ n, Fin n → Fin s) := markovPathReward M f i x (List.ofFn w.2)
  have hAbsBound (j : Fin s) (y : ℝ) : |absF j y| ≤ C * Real.exp (-c * |y|) := by
    simpa only [absF, abs_abs] using hBound j y
  have hAbs := (markovRenewal_abs_series_bound M absF i x hC hc hAbsBound).1
  have hLevel (n : ℕ) : (∑' w : Fin n → Fin s, |g ⟨n, w⟩|) =
      |(renewalOp M)^[n] absF i x| := by
    rw [tsum_fintype, renewalOp_iterate_eq_markovWordSum]
    have hTerm (w : Fin n → Fin s) : 0 ≤ (markovSuffixPMF M n i w).toReal *
        absF ((List.ofFn w).getLastD i) (x - markovWalkCost M i (List.ofFn w)) :=
      mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    rw [abs_of_nonneg (Finset.sum_nonneg fun w _ => hTerm w)]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [g, absF]
    rw [markovPathReward_ofFn, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hAbsSigma : Summable (fun w => |g w|) := by
    apply (summable_sigma_of_nonneg (fun w => abs_nonneg (g w))).mpr
    exact ⟨fun _ => (hasSum_fintype _).summable, by simpa only [hLevel] using hAbs⟩
  have hSigma : Summable g := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hAbsSigma
  refine ⟨?_, ?_⟩
  · convert List.equivSigmaTuple.summable_iff.mpr hAbsSigma using 1
    funext w
    change |markovPathReward M f i x w| = |markovPathReward M f i x (List.ofFn w.get)|
    rw [List.ofFn_get]
  · calc
      _ = ∑' n, ∑' w : Fin n → Fin s, g ⟨n, w⟩ := by
        unfold renewalSeries
        refine tsum_congr fun n => ?_
        rw [renewalOp_iterate_eq_markovWordSum, tsum_fintype]
        exact Finset.sum_congr rfl fun w _ => (markovPathReward_ofFn M f i x w).symm
      _ = ∑' w : Σ n, Fin n → Fin s, g w :=
        (hSigma.tsum_sigma' (fun _ => (hasSum_fintype _).summable)).symm
      _ = _ := Equiv.tsum_eq List.equivSigmaTuple.symm (markovPathReward M f i x)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
