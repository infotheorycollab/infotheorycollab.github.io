import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWeightPerturbation
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryWeightDerivatives

/-! # Local dependence of the binary contrast on its weight -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma rowSkew_bound {lo A : ℝ} (hlo : 0 < lo) (hA : 0 < A) (n : ℕ) :
    |poissonBinaryRowSkew lo A n| ≤ 1 := by
  have h₁ := poissonPmf_pos hlo n
  have h₂ := poissonPmf_pos (add_pos hlo hA) n
  unfold poissonBinaryRowSkew
  rw [abs_div, abs_of_pos (add_pos h₁ h₂), div_le_one (add_pos h₁ h₂)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma rowSkew_summable {lo A v : ℝ} (hlo : 0 < lo) (hA : 0 < A) (hv : 0 ≤ v) :
    Summable (fun n => poissonPmf v n * poissonBinaryRowSkew lo A n) := by
  refine (poissonPmf_hasSum_one hv).summable.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hv n)]
  exact mul_le_of_le_one_right (poissonPmf_nonneg hv n) (rowSkew_bound hlo hA n)

private lemma hasDerivAt_poisson_binary_relative_endpoint {lo A u p : ℝ} (hlo : 0 < lo)
    (hA : 0 < A) (hu₀ : lo ≤ u) (hu₁ : u ≤ lo + A) (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    HasDerivAt (fun w => poissonKL u (twoPointQ lo A w) - poissonKL lo (twoPointQ lo A w))
      (-(∑' y, (poissonPmf u y - poissonPmf lo y) *
        (poissonPmf (lo + A) y - poissonPmf lo y) / twoPointQ lo A p y)) p := by
  have h := poissonTernaryContrast_hasDerivAt_weights (lo := lo) (hi := lo + A)
    (u := lo) (v := u) (p' := 1) (q' := 0) hlo le_rfl (le_add_of_nonneg_right hA.le)
    hu₀ hu₁ hp.1 hp.2
  dsimp only at h
  simp only [one_mul, zero_mul, add_zero] at h
  have hshift : HasDerivAt (fun w : ℝ => w - p) 1 p := (hasDerivAt_id p).sub_const p
  have hcomp := h.comp_of_eq p hshift (sub_self p).symm
  simp only [mul_one] at hcomp
  have heq (w : ℝ) : (fun y => (1 - p) * poissonPmf lo y + p * poissonPmf (lo + A) y +
      (w - p) * (poissonPmf (lo + A) y - poissonPmf lo y)) = twoPointQ lo A w := by
    funext y
    unfold twoPointQ
    ring
  simp only [Function.comp_def, heq] at hcomp
  exact hcomp

/-- The derivative in the endpoint weight is small whenever the testing row has
small mean skew and the weight is close to one half. -/
theorem poisson_binary_row_contrast_weight_derivative_bound {lo A u p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hu₀ : lo ≤ u) (hu₁ : u ≤ lo + A)
    (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    DifferentiableAt ℝ (poissonBinaryRowContrast lo A u) p ∧
      |deriv (poissonBinaryRowContrast lo A u) p| ≤
        2 * |∑' n, poissonPmf u n * poissonBinaryRowSkew lo A n| + 16 * |p - 1 / 2| := by
  let Q := twoPointQ lo A p
  let P₀ := poissonPmf lo
  let P₁ := poissonPmf (lo + A)
  let P := poissonPmf u
  let S := fun n => P₀ n + P₁ n
  let H := fun n => P n - S n / 2
  let T := fun n => P n + S n / 2
  let d := fun n => P₁ n - P₀ n
  let τ := poissonBinaryRowSkew lo A
  let R := fun n => d n / Q n - 2 * τ n
  have hP₀ := poissonPmf_hasSum_one hlo.le
  have hP₁ := poissonPmf_hasSum_one (add_nonneg hlo.le hA.le)
  have hP := poissonPmf_hasSum_one (hlo.le.trans hu₀)
  have hS : HasSum S 2 := by convert hP₀.add hP₁ using 1 <;> norm_num
  have hT : HasSum T 2 := by
    have h := hP.add (hS.mul_right (1 / 2))
    convert h using 1
    · funext n
      unfold T P
      ring
    · norm_num
  have hposit (n : ℕ) : 0 < S n := add_pos (poissonPmf_pos hlo n) (poissonPmf_pos (add_pos hlo hA) n)
  have hQ (n : ℕ) : S n / 4 ≤ Q n := by
    dsimp [S, Q, twoPointQ, P₀, P₁]
    nlinarith only [mul_nonneg (show 0 ≤ 1 - p - 1 / 4 by linarith [hp.2])
      (poissonPmf_nonneg hlo.le n),
      mul_nonneg (show 0 ≤ p - 1 / 4 from sub_nonneg.mpr hp.1)
        (poissonPmf_nonneg (add_nonneg hlo.le hA.le) n)]
  have hQpos (n : ℕ) : 0 < Q n :=
    (div_pos (hposit n) (by norm_num : (0 : ℝ) < 4)).trans_le (hQ n)
  have hτ (n : ℕ) : |τ n| ≤ 1 := rowSkew_bound hlo hA n
  have hratio (n : ℕ) : |d n / Q n| ≤ 4 := by
    rw [abs_div, abs_of_pos (hQpos n), div_le_iff₀ (hQpos n)]
    have h₀ : 0 ≤ P₀ n := poissonPmf_nonneg hlo.le n
    have h₁ : 0 ≤ P₁ n := poissonPmf_nonneg (add_nonneg hlo.le hA.le) n
    have hs : |d n| ≤ S n := by
      unfold d S
      exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₀]⟩
    exact hs.trans (by linarith [hQ n])
  have hR (n : ℕ) : |R n| ≤ 8 * |p - 1 / 2| := by
    have he : R n = -2 * (p - 1 / 2) * τ n * (d n / Q n) := by
      have hQeq : Q n = S n / 2 + (p - 1 / 2) * d n := by
        unfold Q S P₀ P₁ d twoPointQ
        ring
      have hτeq : τ n * S n = d n := by
        change d n / S n * S n = d n
        exact div_mul_cancel₀ _ (hposit n).ne'
      have hnum : d n - 2 * τ n * Q n = -2 * (p - 1 / 2) * τ n * d n := by
        calc
          _ = τ n * S n - 2 * τ n * Q n := by rw [hτeq]
          _ = _ := by rw [hQeq]; ring
      calc
        R n = (d n - 2 * τ n * Q n) / Q n := by unfold R; field_simp [(hQpos n).ne']
        _ = _ := by rw [hnum]; ring
    rw [he, abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
    calc
      _ ≤ (2 * |p - 1 / 2| * 1) * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hτ n) (by positivity)) (hratio n)
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hH (n : ℕ) : |H n| ≤ T n := by
    have hp' := poissonPmf_nonneg (hlo.le.trans hu₀) n
    have hs := (hposit n).le
    unfold H T
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbounded {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C) :
      Summable (fun n => H n * f n) ∧ |∑' n, H n * f n| ≤ 2 * C := by
    have hpt (n : ℕ) : |H n * f n| ≤ T n * C := by
      rw [abs_mul]
      exact mul_le_mul (hH n) (hf n) (abs_nonneg _) ((abs_nonneg _).trans (hH n))
    have hsum := (hT.mul_right C).summable.of_norm_bounded (fun n => Real.norm_eq_abs _ ▸ hpt n)
    refine ⟨hsum, ?_⟩
    calc
      _ ≤ ∑' n, |H n * f n| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' n, T n * C := Summable.tsum_le_tsum hpt hsum.abs (hT.mul_right C).summable
      _ = _ := (hT.mul_right C).tsum_eq
  have hSτ (n : ℕ) : S n * τ n = d n := by
    change S n * (d n / S n) = d n
    rw [mul_div_cancel₀ _ (hposit n).ne']
  have hHτ : ∑' n, H n * τ n = ∑' n, P n * τ n := by
    have he (n : ℕ) : H n * τ n = P n * τ n - d n / 2 := by
      unfold H
      linear_combination (-1 / 2) * hSτ n
    simp_rw [he]
    rw [Summable.tsum_sub (rowSkew_summable hlo hA (hlo.le.trans hu₀))
      ((hP₁.summable.sub hP₀.summable).div_const 2)]
    have ht : ∑' n, d n / 2 = 0 := by
      exact (((hP₁.sub hP₀).mul_right (1 / 2)).congr_fun
        (fun n => by simp only [d, P₀, P₁, div_eq_mul_inv, one_mul, one_div])).tsum_eq.trans (by norm_num)
    rw [ht, sub_zero]
  have hC₀ := hasDerivAt_poisson_binary_relative_endpoint hlo hA hu₀ hu₁ hp
  have hC₁ := hasDerivAt_poisson_binary_relative_endpoint hlo hA
    (le_add_of_nonneg_right hA.le) le_rfl hp
  have hder := hC₀.sub (hC₁.div_const 2)
  have heq : (fun w => (poissonKL u (twoPointQ lo A w) - poissonKL lo (twoPointQ lo A w)) -
      (poissonKL (lo + A) (twoPointQ lo A w) - poissonKL lo (twoPointQ lo A w)) / 2) =
      poissonBinaryRowContrast lo A u := by
    funext w
    unfold poissonBinaryRowContrast
    ring
  simp only [Pi.sub_def] at hder
  rw [heq] at hder
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]
  have hsums (v : ℝ) (hv : 0 ≤ v) : Summable (fun n => poissonPmf v n * (d n / Q n)) := by
    apply ((poissonPmf_hasSum_one hv).mul_right (4 : ℝ)).summable.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hv n)]
    exact mul_le_mul_of_nonneg_left (hratio n) (poissonPmf_nonneg hv n)
  have hbase : Summable (fun n => (P n - P₀ n) * d n / Q n) := ((hsums u (hlo.le.trans hu₀)).sub (hsums lo hlo.le)).congr
    (fun n => by rw [← sub_mul, mul_div_assoc])
  have hupper : Summable (fun n => d n * d n / Q n) := ((hsums (lo + A) (add_nonneg hlo.le hA.le)).sub (hsums lo hlo.le)).congr
    (fun n => by rw [← sub_mul, mul_div_assoc])
  have hsum : (∑' n, (P n - P₀ n) * d n / Q n) - (∑' n, d n * d n / Q n) / 2 =
      ∑' n, H n * (d n / Q n) := by
    rw [div_eq_mul_inv, ← tsum_mul_right, ← Summable.tsum_sub hbase
      (hupper.mul_right (2 : ℝ)⁻¹)]
    congr 1
    funext n
    unfold P P₀ H S d
    ring
  change |-(∑' n, (P n - P₀ n) * d n / Q n) - -(∑' n, d n * d n / Q n) / 2| ≤ _
  rw [show -(∑' n, (P n - P₀ n) * d n / Q n) - -(∑' n, d n * d n / Q n) / 2 =
    -((∑' n, (P n - P₀ n) * d n / Q n) - (∑' n, d n * d n / Q n) / 2) by ring,
    abs_neg, hsum]
  have hRsum := hbounded (by positivity : 0 ≤ 8 * |p - 1 / 2|) hR
  have hτsum := hbounded zero_le_one hτ
  have hsep : (∑' n, H n * (d n / Q n)) =
      2 * (∑' n, H n * τ n) + (∑' n, H n * R n) := by
    have he (n : ℕ) : H n * (d n / Q n) = 2 * (H n * τ n) + H n * R n := by unfold R; ring
    simp_rw [he]
    rw [Summable.tsum_add (hτsum.1.mul_left _) hRsum.1, tsum_mul_left]
  rw [hsep, hHτ]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact add_le_add le_rfl (hRsum.2.trans_eq (by ring))

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_binary_row_contrast_weight_derivative_bound
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
