import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerInjective
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SpernerCodeProduct

/-! The short-code peeling comparison used to control the vertex frequencies. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem short_rate_factor_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    (2 : ℝ) ^ (j + 1) * (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * k) := by
  have hjpow : ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ (j - 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [show j + 1 - 1 = j - 1 + 1 by omega, pow_succ]
      omega
  have hjR : (j : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by exact_mod_cast hjpow j hj
  calc
    _ ≤ (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j - 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hjR _) (by positivity)
    _ = (2 : ℝ) ^ ((j + 1) + (j - 1) * 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- On the short-length injective upper-bound event, each codeword frequency is
controlled through the ratio in the small-length variance estimate. The cutoff
constant leaves room for a uniform elementary bound on all peeling factors. -/
theorem rate_ratio_from_short_injective_bound {V : Type*} [Fintype V] [Nonempty V]
    {D : DiGraph V} (hD : IsTournament D) {k : ℕ} (hk : 2 ≤ k)
    {L t : ℝ} (hL : 1 ≤ L) (hLt : L ≤ t)
    (hkLog : (k : ℝ) ^ 2 ≤ Real.log t / 16) (hkSmall : (k : ℝ) ≤ t ^ (1 / 4 : ℝ))
    (hSlice : t ^ (k - 1) / (k : ℝ) ≤ spernerMaxCode D k)
    (hGood : ∀ j : ℕ, 2 ≤ j → j < k →
      (j : ℝ) * (injectiveSpernerMax D j : ℝ) ≤ (2 : ℝ) ^ (j + 1) * (j : ℝ) ^ 2 * L) :
    (spernerMaxCode D (k - 1) : ℝ) / (spernerMaxCode D k : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) := by
  have ht : 0 < t := zero_lt_one.trans_le (hL.trans hLt)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hPeel : ∀ j : ℕ, 1 ≤ j → j < k → (spernerMaxCode D j : ℝ) ≤
      ((2 : ℝ) ^ (3 * k) * t) ^ (j - 1) := by
    intro j hj hjk
    induction j, hj using Nat.le_induction with
    | base => simp [spernerMaxCode_one_tournament hD]
    | succ j hj ih =>
      have hj2 : 2 ≤ j + 1 := by omega
      have hP : (spernerMaxCode D (j + 1) : ℝ) ≤
          ((j + 1 : ℕ) : ℝ) * (injectiveSpernerMax D (j + 1) : ℝ) * (spernerMaxCode D j : ℝ) := by
        exact_mod_cast peeling_inequality D hj2
      have hF : ((j + 1 : ℕ) : ℝ) * (injectiveSpernerMax D (j + 1) : ℝ) ≤ (2 : ℝ) ^ (3 * k) * t :=
        (hGood (j + 1) hj2 hjk).trans (mul_le_mul (short_rate_factor_le (by omega) hjk.le) hLt
          (zero_le_one.trans hL) (by positivity))
      have hW := ih (by omega)
      calc
        _ ≤ _ := hP
        _ ≤ ((2 : ℝ) ^ (3 * k) * t) * ((2 : ℝ) ^ (3 * k) * t) ^ (j - 1) :=
          mul_le_mul hF hW (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [← pow_succ', show j - 1 + 1 = j + 1 - 1 by omega]
  have hW := hPeel (k - 1) (by omega) (by omega)
  have hExp : (2 : ℝ) ^ (3 * k * (k - 1 - 1)) ≤ t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos ht]
    apply Real.exp_le_exp.mpr
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog2₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hkl : ((k - 1 - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - 1 - 1 ≤ k by omega)
    push_cast
    calc
      _ ≤ Real.log 2 * (3 * (k : ℝ) * k) := by gcongr
      _ ≤ 3 * (k : ℝ) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlog2) (sq_nonneg (k : ℝ))]
      _ ≤ Real.log t * (1 / 4) := by linarith [Real.log_nonneg (hL.trans hLt)]
  have hW' : (spernerMaxCode D (k - 1) : ℝ) ≤ t ^ (1 / 4 : ℝ) * t ^ (k - 1 - 1) := by
    rw [mul_pow, ← pow_mul] at hW
    exact hW.trans (mul_le_mul_of_nonneg_right hExp (by positivity))
  have hWk : (0 : ℝ) < spernerMaxCode D k := zero_lt_one.trans_le (by exact_mod_cast one_le_spernerMaxCode D k)
  apply (div_le_iff₀ hWk).mpr
  have hpow : t ^ (k - 1) = t * t ^ (k - 1 - 1) := by rw [← pow_succ', show k - 1 - 1 + 1 = k - 1 by omega]
  have hcancel : (t ^ (1 / 4 : ℝ)) * (t ^ (1 / 4 : ℝ)) = t ^ (-(1 / 2 : ℝ)) * t := by
    calc
      _ = t ^ (1 / 4 + 1 / 4 : ℝ) := (Real.rpow_add ht _ _).symm
      _ = t ^ (-(1 / 2) + 1 : ℝ) := by norm_num
      _ = t ^ (-(1 / 2 : ℝ)) * t := by rw [Real.rpow_add ht, Real.rpow_one]
  have hS := (div_le_iff₀ hkpos).mp hSlice
  calc
    _ ≤ _ := hW'
    _ = (t ^ (1 / 4 : ℝ) * t ^ (k - 1 - 1) * (k : ℝ)) / (k : ℝ) := by rw [mul_div_cancel_right₀ _ hkpos.ne']
    _ ≤ (t ^ (-(1 / 2 : ℝ)) * ((spernerMaxCode D k : ℝ) * (k : ℝ))) / (k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hkpos.le
      calc
        _ ≤ t ^ (1 / 4 : ℝ) * t ^ (k - 1 - 1) * t ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hkSmall (by positivity)
        _ = t ^ (-(1 / 2 : ℝ)) * t ^ (k - 1) := by rw [hpow, ← mul_assoc, ← hcancel]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel_right₀ _ hkpos.ne']

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
