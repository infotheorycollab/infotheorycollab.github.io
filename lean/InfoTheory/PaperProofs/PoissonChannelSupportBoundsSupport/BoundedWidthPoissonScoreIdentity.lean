import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs

/-! # The Poisson score as a forward difference -/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma poissonPmf_mul_succ (u : ℝ) (n : ℕ) :
    poissonPmf u (n + 1) * ((n + 1 : ℕ) : ℝ) = u * poissonPmf u n := by
  unfold poissonPmf
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn' : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn, hn']

private lemma summable_poissonPmf_mul_bounded {u C : ℝ} {f : ℕ → ℝ}
    (hu : 0 ≤ u) (hf : ∀ n, |f n| ≤ C) : Summable (fun n => poissonPmf u n * f n) := by
  apply ((poissonPmf_hasSum_one hu).mul_right C).summable.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu n)]
  exact mul_le_mul_of_nonneg_left (hf n) (poissonPmf_nonneg hu n)

private lemma summable_poissonPmf_mul_nat_mul_bounded {u C : ℝ} {f : ℕ → ℝ}
    (hu : 0 ≤ u) (hf : ∀ n, |f n| ≤ C) :
    Summable (fun n => (poissonPmf u n * (n : ℝ)) * f n) := by
  apply ((poissonPmf_hasSum_mean hu).mul_right C).summable.of_norm_bounded
  intro n
  have hn : 0 ≤ poissonPmf u n * (n : ℝ) := mul_nonneg (poissonPmf_nonneg hu n) (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hf n) hn

/-- Poisson score identity for any bounded statistic. -/
theorem poissonPmf_bounded_score_shift {u C m : ℝ} {f : ℕ → ℝ}
    (hu : 0 ≤ u) (hf : ∀ n, |f n| ≤ C) :
    (∑' n, poissonPmf u n * (((n : ℝ) - m) * f n)) =
      u * (∑' n, poissonPmf u n * (f (n + 1) - f n)) +
        (u - m) * (∑' n, poissonPmf u n * f n) := by
  have hsum := summable_poissonPmf_mul_bounded hu hf
  have hsucc := summable_poissonPmf_mul_bounded hu (fun n => hf (n + 1))
  have hmoment := summable_poissonPmf_mul_nat_mul_bounded hu hf
  have hshift : (∑' n, (poissonPmf u n * (n : ℝ)) * f n) =
      u * (∑' n, poissonPmf u n * f (n + 1)) := by
    rw [hmoment.tsum_eq_zero_add, Nat.cast_zero, mul_zero, zero_mul, zero_add, ← tsum_mul_left]
    simp_rw [poissonPmf_mul_succ, mul_assoc]
  have hpoint (n : ℕ) : poissonPmf u n * (((n : ℝ) - m) * f n) =
      (poissonPmf u n * (n : ℝ)) * f n - m * (poissonPmf u n * f n) := by ring
  simp_rw [hpoint, mul_sub]
  rw [Summable.tsum_sub hmoment (hsum.mul_left _), tsum_mul_left, hshift,
    Summable.tsum_sub hsucc hsum]
  ring

/-- The expectation preserves a pointwise absolute bound. -/
theorem poisson_sum_abs_le_const {u C : ℝ} {F : ℕ → ℝ}
    (hu : 0 ≤ u) (hF : ∀ n, |F n| ≤ C) :
    Summable (fun n => poissonPmf u n * F n) ∧
      |∑' n, poissonPmf u n * F n| ≤ C := by
  have hmajor := (poissonPmf_hasSum_one hu).mul_right C
  have hbd (n : ℕ) : ‖poissonPmf u n * F n‖ ≤ poissonPmf u n * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu n)]
    exact mul_le_mul_of_nonneg_left (hF n) (poissonPmf_nonneg hu n)
  have hsum := hmajor.summable.of_norm_bounded hbd
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' n, ‖poissonPmf u n * F n‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n, poissonPmf u n * C := Summable.tsum_le_tsum hbd hsum.norm hmajor.summable
    _ = _ := hmajor.tsum_eq.trans (one_mul _)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonPmf_bounded_score_shift,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_sum_abs_le_const] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
