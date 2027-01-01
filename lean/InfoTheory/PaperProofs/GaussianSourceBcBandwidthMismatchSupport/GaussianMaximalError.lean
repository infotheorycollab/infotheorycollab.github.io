import InfoTheory.Known.GaussianAchievability

/-! AWGN code expurgation for a nonuniform Wyner--Ziv bin index. -/

noncomputable section

open MeasureTheory InfoTheory InfoTheory.Known.GaussianChannel
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- At least half the messages of a code with average error at most
ε/2 have conditional error at most ε. Subcoding preserves the original
per-codeword power constraint. -/
theorem awgnCode_exists_maximalError_subcode {n M K : ℕ} (C : AwgnCode n M)
    {P N ε : ℝ} (hK : 0 < K) (hSize : 2 * K ≤ M) (hε : 0 < ε)
    (hPow : C.SatisfiesPower P) (hError : awgnAvgErrorProb C N ≤ ENNReal.ofReal (ε / 2)) :
    ∃ C' : AwgnCode n K, C'.SatisfiesPower P ∧ ∀ m, awgnErrorProb C' N m ≤ ENNReal.ofReal ε := by
  classical
  let e (m : Fin M) := (awgnErrorProb C N m).toReal
  let good := (Finset.univ : Finset (Fin M)).filter (fun m => e m ≤ ε)
  let bad := (Finset.univ : Finset (Fin M)) \ good
  have hM : 0 < M := by omega
  have he (m : Fin M) : 0 ≤ e m := ENNReal.toReal_nonneg
  have hAvg := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ ε / 2) hError
  rw [awgnAvgErrorProb_toReal, one_div, ← div_eq_inv_mul] at hAvg
  have hSum : (∑ m : Fin M, e m) ≤ (ε / 2) * (M : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hM)).mp hAvg
  have hBad : (bad.card : ℝ) * ε ≤ ∑ m ∈ bad, e m := by
    have hCount : (∑ _m ∈ bad, ε) = (bad.card : ℝ) * ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hCount]
    refine Finset.sum_le_sum fun m hm => ?_
    by_contra! h
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩)
  have hBSum : (bad.card : ℝ) * ε ≤ (ε / 2) * (M : ℝ) :=
    hBad.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
      (fun m _ _ => he m)).trans hSum)
  have hCard : bad.card + good.card = M := by
    simpa only [bad, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
  have hBadN : 2 * bad.card ≤ M := by
    exact_mod_cast (show (2 : ℝ) * (bad.card : ℝ) ≤ (M : ℝ) from
      (mul_le_mul_iff_right₀ hε).mp (by nlinarith only [hBSum]))
  have hG : K ≤ good.card := by omega
  obtain ⟨j⟩ : Nonempty (Fin K ↪ {m : Fin M // m ∈ good}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe] using hG)
  let ι (m : Fin K) : Fin M := (j m).1
  have hι : Function.Injective ι := fun _ _ h => j.injective (Subtype.ext h)
  haveI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  let r : Fin M → Fin K := Function.invFun ι
  have hInv : Function.LeftInverse r ι := Function.leftInverse_invFun hι
  let C' : AwgnCode n K := {
    encoder := C.encoder ∘ ι
    decoder := r ∘ C.decoder
    measurable_decoder := (measurable_of_finite r).comp C.measurable_decoder }
  refine ⟨C', fun m => hPow (ι m), fun m => ?_⟩
  have hOld : awgnErrorProb C N (ι m) ≤ ENNReal.ofReal ε := by
    rw [ENNReal.le_ofReal_iff_toReal_le
      (ne_top_of_le_ne_top ENNReal.one_ne_top (awgnErrorProb_le_one C N (ι m))) hε.le]
    exact (Finset.mem_filter.mp (j m).2).2
  refine le_trans (measure_mono ?_) hOld
  intro z hz hCorrect
  change r (C.decoder (C.encoder (ι m) + z)) ≠ m at hz
  exact hz ((congrArg r hCorrect).trans (hInv m))

/-- At any rate below capacity, every sufficiently long AWGN block
supports every positive message count under that rate with maximal error
at most ε and deterministic per-codeword power. -/
theorem awgn_exists_maximalError_codes {P N rate ε : ℝ}
    (hN : 0 < N) (hP : 0 ≤ P) (hRate₀ : 0 ≤ rate)
    (hRate : rate < awgnCapacityFormula P N) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K : ℕ, 0 < K →
      (K : ℝ) ≤ (2 : ℝ)^((n : ℝ) * rate) →
      ∃ C : AwgnCode n K, C.SatisfiesPower P ∧ ∀ m, awgnErrorProb C N m ≤ ENNReal.ofReal ε := by
  let rate' := (rate + awgnCapacityFormula P N) / 2
  have hlt : rate < rate' := by dsimp [rate']; linarith
  have hlt' : rate' < awgnCapacityFormula P N := by dsimp [rate']; linarith
  have hAch := InfoTheory.Known.GaussianAchievability.isAwgnAchievable_of_lt_capacity
    hN hP (hRate₀.trans hlt.le) hlt'
  obtain ⟨n₁, hn₁⟩ := hAch.2 (ε / 2) (by positivity)
  let n₂ : ℕ := ⌈1 / (rate' - rate)⌉₊
  refine ⟨max n₁ n₂, fun n hn K hK hRateK => ?_⟩
  have h2 : 1 / (rate' - rate) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hGap : 1 ≤ (n : ℝ) * (rate' - rate) := (div_le_iff₀ (sub_pos.mpr hlt)).mp h2
  have hPow : (2 : ℝ) ≤ (2 : ℝ)^((n : ℝ) * (rate' - rate)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hGap
  have hSize' : ((2 * K : ℕ) : ℝ) ≤ (2 : ℝ)^((n : ℝ) * rate') := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ (2 : ℝ)^((n : ℝ) * (rate' - rate)) * (2 : ℝ)^((n : ℝ) * rate) :=
        mul_le_mul hPow hRateK (Nat.cast_nonneg K) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  have hSize : 2 * K ≤ max 1 ⌊(2 : ℝ)^((n : ℝ) * rate')⌋₊ :=
    (Nat.le_floor hSize').trans (le_max_right _ _)
  obtain ⟨C, hPower, hError⟩ := hn₁ n ((le_max_left _ _).trans hn)
  exact awgnCode_exists_maximalError_subcode C hK hSize hε hPower hError

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
