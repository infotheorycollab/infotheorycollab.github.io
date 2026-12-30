import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowOutput

/-! Relate the optimal output correlation to the capacity deficit. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open scoped BigOperators

variable {n : ℕ}

private theorem logOdds_ge_argument {x : ℝ} (hx : 0 ≤ x) (h₁ : x < 1) : x ≤ logOdds x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [logOdds]
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) x) : HasDerivAt logOdds (1 / (1 - t ^ 2)) t :=
    logOdds_hasDerivAt (by linarith only [ht.1]) (ht.2.trans_lt h₁)
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope logOdds (fun t => 1 / (1 - t ^ 2)) hx
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt) (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have hden : 0 < 1 - t ^ 2 := by
    have hlt : t < 1 := ht.2.trans h₁
    nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0 < 1+t by linarith only [ht.1])]
  have ht' : 1 ≤ 1 / (1 - t ^ 2) := (le_div_iff₀ hden).mpr (by nlinarith only [sq_nonneg t])
  have hq : 1 ≤ logOdds x / x := by
    calc
      1 ≤ 1 / (1 - t ^ 2) := ht'
      _ = logOdds x / x := by simpa [logOdds] using h
  simpa only [one_mul] using (le_div_iff₀ hx).mp hq

/-- The centered Bernoulli divergence controls half the square of its bias. -/
theorem half_square_le_bitBiasDivergence {x : ℝ} (hx₀ : -1 < x) (hx₁ : x < 1) :
    x ^ 2 / 2 ≤ bitBiasDivergence x := by
  have hnonneg {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1) : s ^ 2 / 2 ≤ bitBiasDivergence s := by
    have hzero : bitBiasDivergence 0 = 0 := by
      unfold bitBiasDivergence
      rw [show (1+0)/2 = (2 : ℝ)⁻¹ by norm_num, binEntropy_two_inv, sub_self]
    rcases eq_or_lt_of_le hs₀ with rfl | hpos
    · simp [hzero]
    let F := fun y : ℝ => bitBiasDivergence y - y ^ 2 / 2
    have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : HasDerivAt F (logOdds t - t) t := by
      have h := (bitBiasDivergence_hasDerivAt (by linarith only [ht.1]) (ht.2.trans_lt hs₁)).sub
        ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1 <;> ring
    obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope F (fun t => logOdds t - t) hpos
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt) (fun t ht => hD t (Ioo_subset_Icc_self ht))
    have ht' : 0 ≤ logOdds t - t := sub_nonneg.mpr (logOdds_ge_argument ht.1.le (ht.2.trans hs₁))
    have hF₀ : F 0 = 0 := by simp [F, hzero]
    rw [hF₀, sub_zero, sub_zero] at h
    have hposF : 0 ≤ F s / s := h ▸ ht'
    have hn := (le_div_iff₀ hpos).mp hposF
    simpa only [F, zero_mul, sub_nonneg] using hn
  have heven (t : ℝ) : bitBiasDivergence (-t) = bitBiasDivergence t := by
    unfold bitBiasDivergence
    rw [show (1 + -t) / 2 = 1 - (1 + t) / 2 by ring, binEntropy_one_sub]
  rcases le_total 0 x with hx | hx
  · exact hnonneg hx hx₁
  · have h := hnonneg (neg_nonneg.mpr hx) (show -x < 1 by linarith only [hx₀])
    simpa only [neg_sq, heven] using h

/-- The optimal two-bit output entropy is `log 2` plus the entropy of its parity. -/
theorem twoRow_optimal_output_entropy (a₁ a₂ : Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    ∑ y, negMulLog (gaussianMimoOutputMass ![a₁, a₂] μ y) =
      log 2 + binEntropy ((1 + twoOutputCorrelation a₁ a₂ μ) / 2) := by
  let r := twoOutputCorrelation a₁ a₂ μ
  let p := (1 + r) / 2
  have hsum : (∑ y, negMulLog (gaussianMimoOutputMass ![a₁, a₂] μ y)) =
      ∑ y : Bool × Bool, negMulLog ((1 + r * outputSign y.1 * outputSign y.2) / 4) := by
    apply Fintype.sum_equiv (finTwoArrowEquiv Bool)
    intro y
    have hy : ![y 0, y 1] = y := (finTwoArrowEquiv Bool).left_inv y
    have h := congrArg negMulLog (twoOutput_eq_of_optimal a₁ a₂ hP hμ hC (y 0) (y 1))
    change negMulLog (gaussianMimoOutputMass ![a₁, a₂] μ y) =
      negMulLog ((1 + twoOutputCorrelation a₁ a₂ μ * outputSign (y 0) * outputSign (y 1)) / 4)
    simpa only [hy] using h
  rw [hsum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, outputSign, Bool.false_eq_true, if_true, if_false, mul_one, mul_neg, neg_neg]
  rw [show (1 + r) / 4 = p * (2 : ℝ)⁻¹ by dsimp [p]; ring,
    show (1 + -r) / 4 = (1 - p) * (2 : ℝ)⁻¹ by dsimp [p]; ring,
    negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [show negMulLog (2 : ℝ)⁻¹ = log 2 / 2 by rw [negMulLog, log_inv]; ring]
  ring

/-- Capacity deficit bounds the square of the optimal sign correlation. -/
theorem twoRow_correlation_half_square_le_deficit (a₁ a₂ : Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    twoOutputCorrelation a₁ a₂ μ ^ 2 / 2 ≤ 2 * log 2 - gaussianMimoCapacity ![a₁, a₂] P := by
  have hr := twoOutputCorrelation_mem a₁ a₂ μ
  refine (half_square_le_bitBiasDivergence hr.1 hr.2).trans ?_
  have h := twoRow_optimal_output_entropy a₁ a₂ hP hμ hC
  unfold gaussianMimoInformation at hC
  rw [h] at hC
  have hn : 0 ≤ ∫ x, conditionalSignEntropy ![a₁, a₂] x ∂μ.toMeasure := by
    apply integral_nonneg
    intro x
    unfold conditionalSignEntropy
    refine Finset.sum_nonneg fun y _ => negMulLog_nonneg (gaussianMimoMass_pos _ x y).le ?_
    rw [← gaussianMimoMass_sum ![a₁, a₂] x]
    exact Finset.single_le_sum (fun v _ => (gaussianMimoMass_pos _ x v).le) (Finset.mem_univ y)
  unfold bitBiasDivergence
  linarith only [hC, hn]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``half_square_le_bitBiasDivergence, ``twoRow_optimal_output_entropy,
      ``twoRow_correlation_half_square_le_deficit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
