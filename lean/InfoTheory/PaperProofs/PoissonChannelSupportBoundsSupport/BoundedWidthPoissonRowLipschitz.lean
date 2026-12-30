import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurvature

/-! # Variation of the Poisson row in square-root coordinates -/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The `ℓ¹` distance of Poisson rows is at most twice their square-root intensity gap. -/
theorem poissonPmf_sum_abs_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑' n, |poissonPmf u n - poissonPmf v n|) ≤ 2 * |Real.sqrt u - Real.sqrt v| := by
  let d := |Real.sqrt u - Real.sqrt v|
  by_cases hd : d = 0
  · have hs : Real.sqrt u = Real.sqrt v := sub_eq_zero.mp (abs_eq_zero.mp hd)
    obtain rfl : u = v := by
      calc
        u = Real.sqrt u ^ 2 := (Real.sq_sqrt hu).symm
        _ = Real.sqrt v ^ 2 := by rw [hs]
        _ = v := Real.sq_sqrt hv
    simp
  have hd' : 0 < d := lt_of_le_of_ne (abs_nonneg _) (fun h => hd h.symm)
  let E := Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2)
  let P := poissonPmf u
  let Q := poissonPmf v
  let U := fun n => Real.sqrt (P n)
  let V := fun n => Real.sqrt (Q n)
  have hp (n : ℕ) : 0 ≤ P n := poissonPmf_nonneg hu n
  have hq (n : ℕ) : 0 ≤ Q n := poissonPmf_nonneg hv n
  have hmass : HasSum (fun n => P n + Q n) 2 := by
    convert (poissonPmf_hasSum_one hu).add (poissonPmf_hasSum_one hv) using 1 <;> norm_num
  have hprod : HasSum (fun n => U n * V n) E := by
    change HasSum (fun n => Real.sqrt (poissonPmf u n) * Real.sqrt (poissonPmf v n)) _
    simp_rw [← Real.sqrt_mul (poissonPmf_nonneg hu _)]
    exact poissonPmf_sqrt_affinity hu hv
  have hminus (n : ℕ) : (U n - V n) ^ 2 = P n + Q n - 2 * (U n * V n) := by
    rw [sub_sq, show U n ^ 2 = P n from Real.sq_sqrt (hp n),
      show V n ^ 2 = Q n from Real.sq_sqrt (hq n)]
    ring
  have hplus (n : ℕ) : (U n + V n) ^ 2 = P n + Q n + 2 * (U n * V n) := by
    rw [add_sq, show U n ^ 2 = P n from Real.sq_sqrt (hp n),
      show V n ^ 2 = Q n from Real.sq_sqrt (hq n)]
    ring
  have hm : HasSum (fun n => (U n - V n) ^ 2) (2 - 2 * E) := by
    simpa only [hminus] using hmass.sub (hprod.mul_left 2)
  have hS : HasSum (fun n => (U n + V n) ^ 2) (2 + 2 * E) := by
    simpa only [hplus] using hmass.add (hprod.mul_left 2)
  have hlo : 2 - 2 * E ≤ d ^ 2 := by
    unfold d E
    rw [sq_abs]
    linarith [Real.add_one_le_exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2)]
  have hhi : 2 + 2 * E ≤ 4 := by
    have hl : E ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    linarith
  have hpoint (n : ℕ) : |P n - Q n| ≤
      d⁻¹ * (U n - V n) ^ 2 + (d / 4) * (U n + V n) ^ 2 := by
    have heq : P n - Q n = (U n - V n) * (U n + V n) := by
      calc
        _ = U n ^ 2 - V n ^ 2 := by rw [Real.sq_sqrt (hp n), Real.sq_sqrt (hq n)]
        _ = _ := by ring
    have hs : 0 ≤ U n + V n := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [heq, abs_mul, abs_of_nonneg hs]
    apply (mul_le_mul_iff_right₀ hd').mp
    have h := sq_nonneg (|U n - V n| - d * (U n + V n) / 2)
    rw [sub_sq, sq_abs] at h
    conv_rhs =>
      rw [mul_add, show d * (d⁻¹ * (U n - V n) ^ 2) = (U n - V n) ^ 2 by
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]]
    nlinarith
  have habs := Summable.of_nonneg_of_le (fun n => abs_nonneg (P n - Q n)) hpoint
    ((hm.mul_left d⁻¹).add (hS.mul_left (d / 4))).summable
  calc
    _ ≤ ∑' n, (d⁻¹ * (U n - V n) ^ 2 + (d / 4) * (U n + V n) ^ 2) :=
      Summable.tsum_le_tsum hpoint habs ((hm.mul_left d⁻¹).add (hS.mul_left (d / 4))).summable
    _ = d⁻¹ * (2 - 2 * E) + (d / 4) * (2 + 2 * E) :=
      ((hm.mul_left d⁻¹).add (hS.mul_left (d / 4))).tsum_eq
    _ ≤ d⁻¹ * d ^ 2 + (d / 4) * 4 :=
      add_le_add (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hd'.le))
        (mul_le_mul_of_nonneg_left hhi (by positivity))
    _ = 2 * d := by field_simp [hd] <;> ring

/-- A statistic bounded by one changes in expectation by at most the row distance. -/
theorem poissonPmf_bounded_expectation_abs_sub_le {u v : ℝ} {f : ℕ → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : ∀ n, |f n| ≤ 1) :
    |(∑' n, poissonPmf u n * f n) - (∑' n, poissonPmf v n * f n)| ≤
      2 * |Real.sqrt u - Real.sqrt v| := by
  have hs {x : ℝ} (hx : 0 ≤ x) : Summable (fun n => poissonPmf x n * f n) := by
    apply (poissonPmf_hasSum_one hx).summable.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hx n)]
    exact mul_le_of_le_one_right (poissonPmf_nonneg hx n) (hf n)
  let r := fun n => (poissonPmf u n - poissonPmf v n) * f n
  have hr : Summable r := ((hs hu).sub (hs hv)).congr (fun n => (sub_mul _ _ _).symm)
  have hP : Summable (fun n => |poissonPmf u n - poissonPmf v n|) :=
    ((poissonPmf_hasSum_one hu).summable.sub (poissonPmf_hasSum_one hv).summable).abs
  rw [← Summable.tsum_sub (hs hu) (hs hv)]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑' n, |r n| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hr.norm
    _ ≤ ∑' n, |poissonPmf u n - poissonPmf v n| := by
      apply Summable.tsum_le_tsum _ hr.abs hP
      intro n
      unfold r
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf n)
    _ ≤ _ := poissonPmf_sum_abs_sub_le hu hv

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonPmf_sum_abs_sub_le,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonPmf_bounded_expectation_abs_sub_le] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
