import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.GeometricLaplaceEnvelope

/-! A second geometric weight can account for smaller boundary
amplitudes, provided the chosen derivative order offsets its growth
in the negative tail. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The attenuated rate majorant is summable when its effective moment
is positive on the negative tail. -/
theorem summable_attenuated_geometricLaplace {Q ρ a b : ℝ} (hQ : 1 < Q) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : 0 < m)
    (hTail : 1 < Q ^ m * ρ) :
    Summable (fun n : ℤ => (b * Q ^ n) ^ m * Real.exp (-(a * (b * Q ^ n))) * ρ ^ n) := by
  have hQ' : 0 < Q := zero_lt_one.trans hQ
  let rate := fun n : ℤ => b * Q ^ n
  let val := fun n : ℤ => (rate n) ^ m * Real.exp (-(a * rate n))
  have hRate (n : ℤ) : 0 < rate n := mul_pos hb (zpow_pos hQ' _)
  have hVal (n : ℤ) : 0 ≤ val n :=
    mul_nonneg (pow_nonneg (hRate n).le _) (Real.exp_nonneg _)
  have hBase : Summable val := summable_geometricRate_pow_mul_exp hQ ha hb hm
  have hTail' : 0 < Q ^ m * ρ := zero_lt_one.trans hTail
  have hGeom : Summable (fun n : ℕ => ((Q ^ m * ρ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hTail'.le) (inv_lt_one_of_one_lt₀ hTail)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · have hSummable : Summable (fun n : ℕ => val (n : ℤ)) :=
      hBase.comp_injective (fun _ _ h => Int.ofNat.inj h)
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hVal (n : ℤ)) (zpow_nonneg hρ.le _)) (fun n => ?_) hSummable
    change val (n : ℤ) * ρ ^ (n : ℤ) ≤ val (n : ℤ)
    rw [zpow_natCast]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.le hρ₁) (hVal _)).trans_eq (mul_one _)
  · refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hVal (-(n : ℤ))) (zpow_nonneg hρ.le _)) (fun n => ?_) (hGeom.mul_left (b ^ m))
    have hExp : Real.exp (-(a * rate (-(n : ℤ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (hRate _).le))
    calc
      _ ≤ (rate (-(n : ℤ))) ^ m * 1 * ρ ^ (-(n : ℤ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hExp (pow_nonneg (hRate _).le _)) (zpow_nonneg hρ.le _)
      _ = _ := by
        simp only [rate, mul_one, zpow_neg, zpow_natCast, mul_pow, mul_inv_rev, inv_pow, ← pow_mul]
        rw [Nat.mul_comm n m]
        ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
