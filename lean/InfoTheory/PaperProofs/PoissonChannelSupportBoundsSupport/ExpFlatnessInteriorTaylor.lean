import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessPerturb

/-!
# Near and far bounds for a truncated gamma-ratio expansion
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- On the far region the finite polynomial grows at most exponentially in
its coefficient majorant when the normalized displacement is bounded. -/
theorem phi_truncation_abs_le_exp (pos : Bool) {a b t L R : ℝ} {k N : ℕ}
    (hL : |a| + |b| / 2 + 4 * (k : ℝ) ≤ L) (hN : (N : ℝ) ≤ L)
    (ht : |t| ≤ R) :
    |∑ m ∈ Finset.range (N + 1), phiCoeff pos a b k m * t ^ m| ≤
      Real.exp (((3 / 2 : ℝ) + Real.log (max 1 (2 * R))) * L) := by
  let U := max 1 (2 * R)
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hL₀ : 0 ≤ L := (Nat.cast_nonneg N).trans hN
  have hcm (m : ℕ) :
      |phiCoeff pos a b k m * t ^ m| ≤ Real.exp (L / 2) * U ^ m := by
    have hc := abs_phiCoeff_mul_pow_le_of_majorant pos hL
      (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl m
    rw [show L * (1 / 2 : ℝ) = L / 2 by ring] at hc
    rw [abs_mul, abs_pow]
    calc
      _ = (|phiCoeff pos a b k m| * (1 / 2 : ℝ) ^ m) * (2 * |t|) ^ m := by
        rw [mul_assoc, ← mul_pow]
        congr 2
        ring
      _ ≤ Real.exp (L / 2) * U ^ m :=
        mul_le_mul hc (pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans (le_max_right _ _)) m)
          (by positivity) (Real.exp_nonneg _)
  have hcm' (m : ℕ) (hm : m ∈ Finset.range (N + 1)) :
      |phiCoeff pos a b k m * t ^ m| ≤ Real.exp (L / 2) * U ^ N :=
    (hcm m).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hU (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (Real.exp_nonneg _))
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ Real.exp L := by
    push_cast
    linarith [Real.add_one_le_exp L]
  have hUN : U ^ N ≤ Real.exp (Real.log U * L) := by
    rw [← Real.exp_log hU₀, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [Real.log_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hN (Real.log_nonneg hU)]
  calc
    _ ≤ ∑ m ∈ Finset.range (N + 1), |phiCoeff pos a b k m * t ^ m| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (N + 1), Real.exp (L / 2) * U ^ N := Finset.sum_le_sum hcm'
    _ = ((N + 1 : ℕ) : ℝ) * Real.exp (L / 2) * U ^ N := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ Real.exp L * Real.exp (L / 2) * Real.exp (Real.log U * L) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hN' (Real.exp_nonneg _)) hUN (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- On a smaller near region, the first omitted Taylor term absorbs
any prescribed exponential factor in the coefficient majorant. -/
theorem phi_truncation_remainder_le_exp (pos : Bool) {a b t L K : ℝ} {k N : ℕ}
    (hL : |a| + |b| / 2 + 4 * (k : ℝ) ≤ L) (hK : 0 ≤ K)
    (hN : L ≤ 2 * ((N + 1 : ℕ) : ℝ)) (ht : |t| ≤ 1 / 4)
    (hsmall : 2 * |t| ≤ Real.exp (-(1 + 2 * K))) :
    |(Real.exp (a * t + b * t ^ 2) * if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹) -
      ∑ m ∈ Finset.range (N + 1), phiCoeff pos a b k m * t ^ m| ≤
      2 * Real.exp (-(K * L)) := by
  refine (phi_tail_sum_le_of_majorant pos hL ht N).trans ?_
  calc
    _ ≤ 2 * Real.exp (L / 2) * (Real.exp (-(1 + 2 * K))) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall _) (by positivity)
    _ = 2 * Real.exp (L / 2 - (1 + 2 * K) * ((N + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hN (show 0 ≤ (1 / 2 : ℝ) + K by positivity)]

run_cmd do
  for result in #[``phi_truncation_abs_le_exp, ``phi_truncation_remainder_le_exp] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
