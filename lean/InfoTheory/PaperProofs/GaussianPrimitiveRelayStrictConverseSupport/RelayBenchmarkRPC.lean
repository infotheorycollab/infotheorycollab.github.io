import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPerSnrTest
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAveragePower
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Binary randomized power control at the benchmark

The cited input is the Gaussian specialization of El Gamal, Gohari, and
Nair, ITW 2021, Theorem 3, (8)–(9), with the Gaussian randomized power
control evaluation in §3.1 of their extended version. Set the source
auxiliary to the on/off label. The relay auxiliary is constant in the off
state and adds independent Gaussian noise of variance `s₂` to the relay
observation in the on state. The benchmark proof instantiates the cited
average-power rate with strict power slack and expurgates to per-codeword power.
-/

open MeasureTheory ProbabilityTheory Filter Set

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The on/off label and its scalar destination observation. The conditional
output variances are 1 in the off state and `1 + v` in the on state. -/
noncomputable def rpcLabelOutputLaw (p v : ℝ) : Measure (Bool × ℝ) :=
  (1 - p).toNNReal • (Measure.dirac false).prod (gaussianReal 0 1) +
    p.toNNReal • (Measure.dirac true).prod (gaussianReal 0 (1 + v).toNNReal)

instance (p v : ℝ) : IsFiniteMeasure (rpcLabelOutputLaw p v) := by
  unfold rpcLabelOutputLaw
  infer_instance

/-- The two Gaussian components carry the Bernoulli weights. -/
theorem rpcLabelOutputLaw_probability {p : ℝ} (v : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (rpcLabelOutputLaw p v) := by
  constructor
  simp only [rpcLabelOutputLaw, Measure.add_apply, Measure.coe_nnreal_smul_apply,
    measure_univ, mul_one]
  change ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp₁) hp₀, sub_add_cancel, ENNReal.ofReal_one]

/-- Equation (RPC) for a half-bit relay pipe, in bits per channel use.
The manuscript uses the active variance `v = 1/p`. -/
noncomputable def rpcRateBits (p v s₂ : ℝ) : ℝ :=
  (mi (rpcLabelOutputLaw p v) Prod.fst Prod.snd +
    min (p / 2 * Real.log (1 + v + v / (1 + s₂)))
      (Real.log 2 / 2 + p / 2 * Real.log (1 + v) - p / 2 * Real.log (1 + 1 / s₂))) / Real.log 2

/-- Cited binary randomized power control at the symmetric benchmark with
mean source power `p * v`, as in the Gaussian source. -/
def GaussianBinaryRpcCoding : Prop :=
  ∀ (p v s₂ : ℝ), 0 < p → p < 1 → 0 < v → p * v ≤ 1 → 0 < s₂ →
    ∀ R : ℝ, 0 ≤ R → R < rpcRateBits p v s₂ → AveragePowerRelayAchievable (p * v) R

/-- Zero rate satisfies the two strict bounds for a feasible binary power
control law, and the operational zero-rate code meets the power budget. -/
theorem gaussianBinaryRpcCoding_zero : 0 < rpcRateBits (1 / 2) 2 1 ∧ Achievable 1 1 (1 / 2) 0 := by
  refine ⟨?_, achievable_zero 1 1 (1 / 2) (by norm_num)⟩
  letI := rpcLabelOutputLaw_probability 2 (p := 1 / 2) (by norm_num) (by norm_num)
  have hInfo := mi_nonneg (μ := rpcLabelOutputLaw (1 / 2) 2) measurable_fst measurable_snd
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hLog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold rpcRateBits
  apply div_pos _ hLog2
  apply add_pos_of_nonneg_of_pos hInfo
  apply lt_min
  · rw [show (1 + 2 + 2 / (1 + 1) : ℝ) = 4 by norm_num]
    positivity
  · rw [show (1 + 2 : ℝ) = 3 by norm_num, show (1 + 1 / 1 : ℝ) = 2 by norm_num]
    linarith

private theorem benchmark_achievable_bddAbove : BddAbove {R : ℝ | Achievable 1 1 (1 / 2) R} := by
  refine ⟨4, ?_⟩
  intro R hR
  have hAch : Achievable 1 1 (1 / 2) R := hR
  have hLarge := hAch.2 (1 / 2) (by norm_num)
  obtain ⟨n, ⟨M, K, hM, hK, c, hSize, hRelay, hErr⟩, hn⟩ :=
    (hLarge.and (eventually_ge_atTop 1)).exists
  letI : NeZero M := hM
  letI : NeZero K := hK
  have hn0 : 0 < n := hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRate := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hSize
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hRate
  have hPipe := Real.log_le_log (show (0 : ℝ) < K by exact_mod_cast (NeZero.pos K)) hRelay
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hPipe
  have hRate' : R * Real.log 2 ≤ Real.log (M : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn', show R * Real.log 2 * (n : ℝ) = (n : ℝ) * R * Real.log 2 by ring]
    exact hRate
  have hPipe' : Real.log (K : ℝ) / (n : ℝ) ≤ Real.log 2 / 2 := by
    rw [div_le_iff₀ hn', show Real.log 2 / 2 * (n : ℝ) = (n : ℝ) * (1 / 2) * Real.log 2 by ring]
    exact hPipe
  have hEntropy := condEnt_nonneg (μ := codeLaw n M) (c.measurable_J 1) measurable_fst
  have hInfo := c.rateMI_le_relay_entropy hn0 1 (S13 := 1) (by norm_num)
  rw [show (1 + 1 : ℝ) = 2 by norm_num, sub_div] at hInfo
  have hInfo' : c.rateMI 1 1 ≤ Real.log 2 := by
    linarith [div_nonneg hEntropy hn'.le]
  have hFano := c.fano_bound 1 1 hn0
  have hErrHalf : 1 / 2 ≤ 1 - c.perr 1 1 := by linarith
  have hNonneg : 0 ≤ R * Real.log 2 := mul_nonneg hAch.1 hLog2.le
  have hMiddle := mul_le_mul hErrHalf hRate' hNonneg (by linarith)
  have hLast : Real.log 2 / (n : ℝ) ≤ Real.log 2 :=
    (div_le_iff₀ hn').2 (le_mul_of_one_le_right hLog2.le hn1)
  have hProduct : R * Real.log 2 ≤ 4 * Real.log 2 := by linarith
  exact le_of_mul_le_mul_right hProduct hLog2

/-- The strict-power certificate leaves enough rate to expurgate at the same
blocklength and achieve the printed lower endpoint. -/
theorem benchmark_rpc_capacity_lower (hCoding : GaussianBinaryRpcCoding)
    (hCert : 0.6328713 < rpcRateBits 0.8515 (0.9999999 / 0.8515) 1.2252) :
    (0.632871 : ℝ) ≤ Capacity 1 1 (1 / 2) := by
  have hAverage := hCoding 0.8515 (0.9999999 / 0.8515) 1.2252
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0.6328713 (by norm_num) hCert
  have hAch : Achievable 1 1 (1 / 2) 0.632871 :=
    achievable_of_average_power_slack (by norm_num) (by norm_num) (by norm_num) hAverage
  exact le_csSup benchmark_achievable_bddAbove hAch

/-- Corollary 1 with the cited coding result and certified numerical inputs. -/
theorem corollary_1_certified_benchmark (hCoding : GaussianBinaryRpcCoding)
    (hLower : 0.6328713 < rpcRateBits 0.8515 (0.9999999 / 0.8515) 1.2252)
    (hConverse : Capacity benchmarkRelayParams.S12 benchmarkRelayParams.S13 benchmarkRelayParams.C0 ≤
      benchmarkRelayParams.CEGN - (0.0000238 : ℝ) / Real.log 2)
    (hUpper : (1 / 2 : ℝ) * Real.logb 2 (8 / 3) - (0.0000238 : ℝ) / Real.log 2 ≤ 0.7074845) :
    (0.632871 : ℝ) ≤ Capacity 1 1 (1 / 2) ∧ Capacity 1 1 (1 / 2) ≤ 0.7074845 :=
  corollary_1_benchmark (benchmark_rpc_capacity_lower hCoding hLower) le_rfl hConverse hUpper

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
