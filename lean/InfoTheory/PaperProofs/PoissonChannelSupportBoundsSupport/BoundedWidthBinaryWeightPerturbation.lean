import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.PeakLocalLimit
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointOptimality

/-!
# Second-order perturbation of the binary Poisson contrast in its weight

The average of the endpoint rows annihilates the first variation of its own
log likelihood. The remaining first-order term is the skew of the testing row.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Difference of the two endpoint rows normalized by their sum. -/
noncomputable def poissonBinaryRowSkew (lo A : ℝ) (n : ℕ) : ℝ :=
  (poissonPmf (lo + A) n - poissonPmf lo n) / (poissonPmf lo n + poissonPmf (lo + A) n)

/-- Divergence of the testing row minus the average endpoint divergence. -/
noncomputable def poissonBinaryRowContrast (lo A u p : ℝ) : ℝ :=
  poissonKL u (twoPointQ lo A p) -
    (poissonKL lo (twoPointQ lo A p) + poissonKL (lo + A) (twoPointQ lo A p)) / 2

private lemma poissonBinaryRowSkew_abs_le {lo A : ℝ} (hlo : 0 < lo) (hA : 0 < A) (n : ℕ) :
    |poissonBinaryRowSkew lo A n| ≤ 1 := by
  have h₁ := poissonPmf_pos hlo n
  have h₂ := poissonPmf_pos (add_pos hlo hA) n
  unfold poissonBinaryRowSkew
  rw [abs_div, abs_of_pos (add_pos h₁ h₂), div_le_one (add_pos h₁ h₂)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma poissonBinaryRowSkew_summable {lo A v : ℝ} (hlo : 0 < lo) (hA : 0 < A)
    (hv : 0 ≤ v) :
    Summable (fun n => poissonPmf v n * poissonBinaryRowSkew lo A n) := by
  refine (poissonPmf_hasSum_one hv).summable.of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hv n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (poissonBinaryRowSkew_abs_le hlo hA n)
    (poissonPmf_nonneg hv n)

private lemma poissonBinaryRowSkew_endpoint_cancel {lo A : ℝ} (hlo : 0 < lo) (hA : 0 < A) :
    (∑' n, poissonPmf lo n * poissonBinaryRowSkew lo A n) +
      (∑' n, poissonPmf (lo + A) n * poissonBinaryRowSkew lo A n) = 0 := by
  have hhi := (add_pos hlo hA).le
  rw [← Summable.tsum_add (poissonBinaryRowSkew_summable hlo hA hlo.le)
    (poissonBinaryRowSkew_summable hlo hA hhi)]
  have hpoint (n : ℕ) : poissonPmf lo n * poissonBinaryRowSkew lo A n +
      poissonPmf (lo + A) n * poissonBinaryRowSkew lo A n =
        poissonPmf (lo + A) n - poissonPmf lo n := by
    rw [← add_mul, poissonBinaryRowSkew, mul_div_cancel₀]
    exact (add_pos (poissonPmf_pos hlo n) (poissonPmf_pos (add_pos hlo hA) n)).ne'
  simp_rw [hpoint]
  rw [Summable.tsum_sub (poissonPmf_hasSum_one hhi).summable
    (poissonPmf_hasSum_one hlo.le).summable, (poissonPmf_hasSum_one hhi).tsum_eq,
    (poissonPmf_hasSum_one hlo.le).tsum_eq, sub_self]

private lemma poissonKL_binary_weight_perturbation {lo A v p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hv : 0 < v) (hp : |p - 1 / 2| ≤ 1 / 4) :
    |poissonKL v (twoPointQ lo A p) - poissonKL v (twoPointQ lo A (1 / 2)) +
      2 * (p - 1 / 2) * (∑' n, poissonPmf v n * poissonBinaryRowSkew lo A n)| ≤
      4 * (p - 1 / 2) ^ 2 := by
  let d := 2 * (p - 1 / 2)
  let τ := poissonBinaryRowSkew lo A
  let ψ := twoPointPsi lo A
  let Q := twoPointQ lo A
  have hp₀ : 0 < p := by linarith [(abs_le.mp hp).1]
  have hp₁ : p < 1 := by linarith [(abs_le.mp hp).2]
  have hδ (n : ℕ) : |d * τ n| ≤ 1 / 2 := by
    rw [abs_mul, show d = 2 * (p - 1 / 2) from rfl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul hp (poissonBinaryRowSkew_abs_le hlo hA n) (abs_nonneg _) (by norm_num)
    nlinarith
  have hψ (n : ℕ) : ψ p n - ψ (1 / 2) n = Real.log (1 + d * τ n) := by
    have hQ : Q p n = Q (1 / 2) n * (1 + d * τ n) := by
      unfold Q d τ twoPointQ poissonBinaryRowSkew
      field_simp [(add_pos (poissonPmf_pos hlo n) (poissonPmf_pos (add_pos hlo hA) n)).ne']
      ring
    have hl (w : ℝ) (hw₀ : 0 < w) (hw₁ : w < 1) :
        Real.log (Q w n) = Real.log (poissonPmf lo n) + ψ w n := by
      unfold Q ψ
      rw [twoPointQ_eq_mul_exp_psi hlo hA hw₀ hw₁ n,
        Real.log_mul (poissonPmf_pos hlo n).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hp' := hl p hp₀ hp₁
    have hh' := hl (1 / 2) (by norm_num) (by norm_num)
    have hQhalf : 0 < Q (1 / 2) n := by
      unfold Q twoPointQ
      have h₁ := poissonPmf_pos hlo n
      have h₂ := poissonPmf_pos (add_pos hlo hA) n
      linarith
    have hlogpos : 0 < 1 + d * τ n := by linarith [(abs_le.mp (hδ n)).1]
    rw [hQ, Real.log_mul hQhalf.ne' hlogpos.ne', hh'] at hp'
    linarith
  let R := fun n => ψ p n - ψ (1 / 2) n - d * τ n
  have hR (n : ℕ) : |R n| ≤ d ^ 2 := by
    rw [show R n = Real.log (1 + d * τ n) - d * τ n by unfold R; rw [hψ]]
    have h := abs_log_one_add_sub_quad_le (hδ n)
    have h₂ : |d * τ n| ^ 2 ≤ d ^ 2 := by
      rw [sq_abs, mul_pow]
      have ht : τ n ^ 2 ≤ 1 := by
        rw [← sq_abs (τ n)]
        exact pow_le_one₀ (abs_nonneg _) (poissonBinaryRowSkew_abs_le hlo hA n)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (sq_nonneg d)
    have h₃ := mul_le_mul_of_nonneg_left (hδ n) (sq_nonneg |d * τ n|)
    have heq : Real.log (1 + d * τ n) - d * τ n =
        (Real.log (1 + d * τ n) - (d * τ n - (d * τ n) ^ 2 / 2)) - (d * τ n) ^ 2 / 2 := by ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (d * τ n) ^ 2 / 2)]
    rw [sq_abs] at h₂ h₃
    have h₃' : |d * τ n| ^ 3 ≤ (d * τ n) ^ 2 / 2 := by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, sq_abs]
      linarith
    linarith [h]
  obtain ⟨_, _, hψp⟩ := twoPointPsi_linear_bound hlo hA hp₀ hp₁
  obtain ⟨_, _, hψh⟩ := twoPointPsi_linear_bound hlo hA (p := 1 / 2) (by norm_num) (by norm_num)
  have h₁ := summable_poissonPmf_mul_of_linear hv.le hψp
  have h₂ := summable_poissonPmf_mul_of_linear hv.le hψh
  have hτ := poissonBinaryRowSkew_summable hlo hA hv.le
  have hsum : Summable (fun n => poissonPmf v n * R n) :=
    ((h₁.sub h₂).sub (hτ.mul_left d)).congr (fun n => by unfold R τ ψ; ring)
  have hsum_eq : ∑' n, poissonPmf v n * R n =
      (∑' n, poissonPmf v n * ψ p n) - (∑' n, poissonPmf v n * ψ (1 / 2) n) -
        d * (∑' n, poissonPmf v n * τ n) := by
    have heq (n : ℕ) : poissonPmf v n * R n =
        (poissonPmf v n * ψ p n - poissonPmf v n * ψ (1 / 2) n) -
          d * (poissonPmf v n * τ n) := by unfold R; ring
    simp_rw [heq]
    rw [Summable.tsum_sub (h₁.sub h₂) (hτ.mul_left d), Summable.tsum_sub h₁ h₂, tsum_mul_left]
  have hle (n : ℕ) : |poissonPmf v n * R n| ≤ d ^ 2 * poissonPmf v n := by
    rw [abs_mul, abs_of_nonneg (poissonPmf_nonneg hv.le n), mul_comm (d ^ 2)]
    exact mul_le_mul_of_nonneg_left (hR n) (poissonPmf_nonneg hv.le n)
  have hnorm : |∑' n, poissonPmf v n * R n| ≤ d ^ 2 := calc
    _ ≤ ∑' n, |poissonPmf v n * R n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n, d ^ 2 * poissonPmf v n := Summable.tsum_le_tsum hle hsum.abs
      ((poissonPmf_hasSum_one hv.le).summable.mul_left _)
    _ = d ^ 2 := by rw [tsum_mul_left, (poissonPmf_hasSum_one hv.le).tsum_eq, mul_one]
  rw [poissonKL_twoPointQ_eq hlo hA hp₀ hp₁ hv,
    poissonKL_twoPointQ_eq hlo hA (by norm_num) (by norm_num) hv]
  rw [← abs_neg, hsum_eq] at hnorm
  convert hnorm using 1 <;> simp only [d, τ, ψ] <;> ring

/-- Changing the endpoint weight affects the contrast to second order up to the testing
row's expected skew. The two endpoint contributions to the linear term cancel exactly. -/
theorem poisson_binary_row_contrast_weight_perturbation {lo A u p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hu : 0 < u) (hp : |p - 1 / 2| ≤ 1 / 4) :
    |poissonBinaryRowContrast lo A u p - poissonBinaryRowContrast lo A u (1 / 2)| ≤
      2 * |p - 1 / 2| * |∑' n, poissonPmf u n * poissonBinaryRowSkew lo A n| +
        8 * (p - 1 / 2) ^ 2 := by
  let d := 2 * (p - 1 / 2)
  let S := fun v => ∑' n, poissonPmf v n * poissonBinaryRowSkew lo A n
  let E := fun v => poissonKL v (twoPointQ lo A p) - poissonKL v (twoPointQ lo A (1 / 2)) + d * S v
  have hE₀ : |E lo| ≤ 4 * (p - 1 / 2) ^ 2 := poissonKL_binary_weight_perturbation hlo hA hlo hp
  have hE₁ : |E (lo + A)| ≤ 4 * (p - 1 / 2) ^ 2 :=
    poissonKL_binary_weight_perturbation hlo hA (add_pos hlo hA) hp
  have hEu : |E u| ≤ 4 * (p - 1 / 2) ^ 2 := poissonKL_binary_weight_perturbation hlo hA hu hp
  have hcancel : S lo + S (lo + A) = 0 := poissonBinaryRowSkew_endpoint_cancel hlo hA
  have heq : poissonBinaryRowContrast lo A u p - poissonBinaryRowContrast lo A u (1 / 2) =
      -d * S u + (E u - (E lo + E (lo + A)) / 2) := by
    have h := congrArg (fun x => d * x) hcancel
    unfold poissonBinaryRowContrast E
    linear_combination h / 2
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, show |d| = 2 * |p - 1 / 2| by unfold d; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
  have h₂ : |(E lo + E (lo + A)) / 2| ≤ 4 * (p - 1 / 2) ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (abs_add_le _ _).trans (by linarith)
  linarith [abs_sub (E u) ((E lo + E (lo + A)) / 2)]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_binary_row_contrast_weight_perturbation
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
