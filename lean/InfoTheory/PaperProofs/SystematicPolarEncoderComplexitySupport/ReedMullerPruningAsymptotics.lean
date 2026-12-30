import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerPruningMoment
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralBandCard
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BinomialNormalLimit
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RateLocalization

/-! Constant-rate Reed–Muller pruning asymptotics for the exact gate count. -/

open Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

open ReedMullerGeneralDmc ReedMullerWeightPlateaus

private theorem pruning_expect_weight (m : ℕ) (f : ℕ → ℝ) :
    (𝔼 w : Word m, f (wordWeight w)) =
      (∑ j ∈ range (m + 1), (m.choose j : ℝ) * f j) / 2 ^ m := by
  rw [pruningWord_expect_eq_sum]
  congr 1
  classical
  have hrange : ∀ w ∈ (univ : Finset (Word m)), wordWeight w ∈ range (m + 1) := by
    intro w _
    rw [mem_range, Nat.lt_succ_iff]
    unfold wordWeight
    calc
      _ ≤ ∑ _i : Fin m, (1 : ℕ) := Finset.sum_le_sum fun i _ => by cases w i <;> simp
      _ = m := by simp
  rw [← Finset.sum_fiberwise_of_maps_to' hrange f]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, wordWeight_fintypeCard]

theorem reedMullerPruning_wordRate {m r : ℕ} :
    (Fintype.card {w : Word m // wordWeight w ≤ r} : ℝ) / 2 ^ m = binomialRate m r := by
  classical
  have he := wordBand_fintypeCard m (range (r + 1))
  simp only [Finset.mem_range, Nat.lt_succ_iff] at he
  rw [he, binomialRate, Nat.cast_sum]

private theorem pruning_expect_cdf (m : ℕ) (a : ℝ) :
    (𝔼 w : Word m, if standardizedBinomialCutoff m (wordWeight w) ≤ a then (1 : ℝ) else 0) =
      standardizedBinomialCdf m a := by
  classical
  rw [pruning_expect_weight m (fun j => if standardizedBinomialCutoff m j ≤ a then 1 else 0)]
  simp [standardizedBinomialCdf, mul_ite]

private theorem pruningDeficit_lower_of_window {m r : ℕ} (hm : 0 < m) (hr : r ≤ m)
    {C : ℝ} (hC : |2 * (r : ℝ) + 1 - m| ≤ C * Real.sqrt m) :
    standardizedBinomialCdf m (-C - 1) * Real.sqrt m ≤ reedMullerPruningDeficit m r + 1 := by
  classical
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [reedMullerPruningDeficit_eq_expect hr, ← pruning_expect_cdf, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro w _
  split_ifs with hw
  · simp only [one_mul]
    change pruningCenteredWeight w / Real.sqrt m ≤ -C - 1 at hw
    have hw' := (div_le_iff₀ hs).mp hw
    have hz := (abs_le.mp hC).1
    have hi : Real.sqrt m ≤ (2 * (r : ℝ) + 1 - m) - pruningCenteredWeight w := by
      linarith [show (-C - 1) * Real.sqrt m = -(C * Real.sqrt m) - Real.sqrt m by ring]
    linarith only [hi, neg_le_abs (pruningCenteredWeight w - (2 * (r : ℝ) + 1 - m))]
  · simp only [zero_mul]
    exact abs_nonneg _

/-- Under an interior limiting rate, the order has the printed central
quantile expansion, the gate deficit is of order the square root of the
depth, and the actual normalized gate count tends to one. -/
theorem reedMullerPruning_constantRate (r : ℕ → ℕ) {R : ℝ}
    (hR : R ∈ Set.Ioo 0 1) (hr : ∀ m, r m ≤ m)
    (hRate : Tendsto (fun m => (Fintype.card {w : Word m // wordWeight w ≤ r m} : ℝ) / 2 ^ m)
      atTop (𝓝 R)) :
    (∃ c : ℝ, Tendsto (fun m => ((r m : ℝ) - (m : ℝ) / 2) / Real.sqrt m) atTop (𝓝 c)) ∧
    (∃ a b : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop,
      a * Real.sqrt m ≤ reedMullerPruningDeficit m (r m) ∧
      reedMullerPruningDeficit m (r m) ≤ b * Real.sqrt m) ∧
    Tendsto (fun m => ((PrunedCircuit.compile m (reedMullerPruningPredicate (r m : ℤ))).gates : ℝ) /
      ((m : ℝ) * 2 ^ m)) atTop (𝓝 1) := by
  have hBin : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R) :=
    hRate.congr fun _ => reedMullerPruning_wordRate
  obtain ⟨q, hq⟩ := exists_standardNormalCdf_eq hR
  have hquantile : Tendsto (fun m => standardizedBinomialCutoff m (r m)) atTop (𝓝 q) :=
    standardized_cutoff_from_rate standardNormalCdf_strictMono
      standardizedBinomialCdf_tendsto_standardNormal (m := id) (r := r) (q := q)
      tendsto_id (Eventually.of_forall hr) (by rw [hq]; exact hBin)
  have hhalf : Tendsto (fun m => ((r m : ℝ) - (m : ℝ) / 2) / Real.sqrt m) atTop (𝓝 (q / 2)) := by
    refine (hquantile.div_const 2).congr fun m => ?_
    simp only [standardizedBinomialCutoff]
    ring
  refine ⟨⟨q / 2, hhalf⟩, ?_⟩
  obtain ⟨K, hK, hwindow⟩ := eventual_order_window_of_binomial_rate_limit r hR.1 hR.2
    (fun m _ => hr m) hBin
  let C := 2 * K + 1
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hshift : ∀ᶠ m : ℕ in atTop, |2 * (r m : ℝ) + 1 - m| ≤ C * Real.sqrt m := by
    filter_upwards [hwindow, hsqrt.eventually_ge_atTop 1] with m hw hs
    rw [show 2 * (r m : ℝ) + 1 - m = 2 * ((r m : ℝ) - (m : ℝ) / 2) + 1 by ring]
    have ht := abs_add_le (2 * ((r m : ℝ) - (m : ℝ) / 2)) (1 : ℝ)
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_one] at ht
    dsimp [C]
    nlinarith only [ht, hw, hs]
  let p := standardNormalCdf (-C - 1)
  have hp : 0 < p := (standardNormalCdf_mem_Ioo _).1
  have hcdf := (standardizedBinomialCdf_tendsto_standardNormal (-C - 1)).eventually
    (eventually_gt_nhds (show p / 2 < p by linarith))
  have hbds : ∀ᶠ m : ℕ in atTop, (p / 4) * Real.sqrt m ≤ reedMullerPruningDeficit m (r m) ∧
      reedMullerPruningDeficit m (r m) ≤ (C + 1) * Real.sqrt m := by
    filter_upwards [hshift, hcdf, hsqrt.eventually_ge_atTop (4 / p), eventually_ge_atTop 1]
      with m hw hprob hs hm
    have hlow := pruningDeficit_lower_of_window hm (hr m) hw
    have hup := reedMullerPruningDeficit_upper (hr m)
    have hone : 1 ≤ (p / 4) * Real.sqrt m := by
      calc
        1 = (p / 4) * (4 / p) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    have hmass := mul_le_mul_of_nonneg_right hprob.le (Real.sqrt_nonneg (m : ℝ))
    constructor <;> nlinarith only [hlow, hup, hw, hone, hmass]
  refine ⟨⟨p / 4, C + 1, by positivity, hbds⟩, ?_⟩
  have hsmall : Tendsto (fun m : ℕ => (C + 1) / Real.sqrt m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hfrac : Tendsto (fun m => reedMullerPruningDeficit m (r m) / (m : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    · filter_upwards [hbds] with m hm
      exact div_nonneg ((by positivity : 0 ≤ (p / 4) * Real.sqrt m).trans hm.1) (by positivity)
    · filter_upwards [hbds, eventually_ge_atTop 1] with m hm hn
      have hc : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hn)
      calc
        _ ≤ ((C + 1) * Real.sqrt m) / (m : ℝ) := div_le_div_of_nonneg_right hm.2 hc.le
        _ = _ := by
          have hs := Real.sq_sqrt hc.le
          have hs₀ := Real.sqrt_pos.2 hc
          field_simp
          nlinarith only [congrArg (fun z : ℝ => (C + 1) * z) hs]
  have hLead : Tendsto (fun m => (1 : ℝ) - reedMullerPruningDeficit m (r m) / (m : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using hfrac.const_sub 1
  refine hLead.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hm)
  unfold reedMullerPruningDeficit
  field_simp
  ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
