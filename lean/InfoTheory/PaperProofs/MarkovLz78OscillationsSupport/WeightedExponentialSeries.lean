import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall

/-! A summable signed family of exponentials with rates in `[0,1]`
can be expanded using its moments at every real argument. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

variable {ι : Type*} {weight rate : ι → ℝ}

/-- Powers of the rates preserve absolute summability. -/
theorem summable_weightRate_pow (hw : Summable fun i => |weight i|)
    (hr : ∀ i, rate i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    Summable fun i => ‖weight i * rate i ^ k‖ := by
  apply hw.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (hr i).1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hr i).1 (hr i).2)

/-- Every signed moment is bounded by the total variation of the weights. -/
theorem abs_tsum_weightRate_pow_le (hw : Summable fun i => |weight i|)
    (hr : ∀ i, rate i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |∑' i, weight i * rate i ^ k| ≤ ∑' i, |weight i| := by
  rw [← Real.norm_eq_abs]
  have hs := summable_weightRate_pow hw hr k
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun i => ?_) hw)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (hr i).1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hr i).1 (hr i).2)

/-- Expanding all the exponentials and interchanging the absolutely
summable double series gives the generating series of the moments. -/
theorem tsum_weight_exp_eq_moment_series (hw : Summable fun i => |weight i|)
    (hr : ∀ i, rate i ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    (∑' i, weight i * Real.exp (-(rate i * z))) =
      ∑' k : ℕ, (∑' i, weight i * rate i ^ k) * (-z) ^ k / k.factorial := by
  let coeff : ℕ → ℝ := fun k => (-z) ^ k / k.factorial
  let terms : ι → ℕ → ℝ := fun i k => (weight i * rate i ^ k) * coeff k
  have hc : Summable fun k => ‖coeff k‖ := NormedSpace.norm_expSeries_div_summable (-z)
  let bound : ι × ℕ → ℝ := fun p => |weight p.1| * ‖coeff p.2‖
  have hb : 0 ≤ bound := fun p => mul_nonneg (abs_nonneg (weight p.1)) (norm_nonneg (coeff p.2))
  have hrows (i : ι) : Summable (fun k => bound (i, k)) := hc.mul_left |weight i|
  have hprod : Summable bound := (summable_prod_of_nonneg hb).2 ⟨hrows, by
    simp only [bound, tsum_mul_left]
    exact hw.mul_right (∑' k, ‖coeff k‖)⟩
  have habs : Summable (fun p : ι × ℕ => ‖Function.uncurry terms p‖) := by
    apply hprod.of_nonneg_of_le (fun _ => norm_nonneg _)
    rintro ⟨i, k⟩
    change ‖(weight i * rate i ^ k) * coeff k‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_eq_abs (weight i),
      Real.norm_of_nonneg (pow_nonneg (hr i).1 _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hr i).1 (hr i).2)) (norm_nonneg _)
  have hswap := habs.of_norm.tsum_comm (f := terms)
  calc
    (∑' i, weight i * Real.exp (-(rate i * z))) = ∑' i, ∑' k, terms i k := by
      apply tsum_congr
      intro i
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [← mul_neg, mul_pow]
      simp only [terms, coeff]
      ring
    _ = ∑' k, ∑' i, terms i k := hswap.symm
    _ = ∑' k : ℕ, (∑' i, weight i * rate i ^ k) * (-z) ^ k / k.factorial := by
      apply tsum_congr
      intro k
      simp only [terms, coeff, tsum_mul_right, mul_div_assoc]

/-- A real-analytic function whose signed derivatives at zero equal
these moments is the corresponding exponential mixture on all of `ℝ`. -/
theorem analytic_eq_tsum_weight_exp (hw : Summable fun i => |weight i|)
    (hr : ∀ i, rate i ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : AnalyticOn ℝ f Set.univ)
    (hMom : ∀ k : ℕ, (-1 : ℝ) ^ k * iteratedDeriv k f 0 = ∑' i, weight i * rate i ^ k)
    (z : ℝ) : f z = ∑' i, weight i * Real.exp (-(rate i * z)) := by
  let moments : ℕ → ℝ := fun k => ∑' i, weight i * rate i ^ k
  have hDeriv (k : ℕ) : iteratedDeriv k f 0 = (-1 : ℝ) ^ k * moments k := by
    change iteratedDeriv k f 0 = (-1 : ℝ) ^ k * (∑' i, weight i * rate i ^ k)
    rw [← hMom k, ← mul_assoc, ← mul_pow]
    norm_num
  let p := FormalMultilinearSeries.ofScalars ℝ
    (fun n : ℕ => iteratedDeriv n f 0 / (n.factorial : ℝ))
  have hp : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    have hs := (NormedSpace.expSeries_div_summable (r : ℝ)).mul_left (∑' i, |weight i|)
    apply hs.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg n))
    intro n
    simp only [p, FormalMultilinearSeries.ofScalars_norm, norm_div, hDeriv, norm_mul,
      norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_tsum_weightRate_pow_le hw hr n) (pow_nonneg r.coe_nonneg n))
      (Nat.cast_nonneg _)
  have hp_series : HasFPowerSeriesOnBall f p 0 ⊤ := by
    apply (hf.mono (Set.subset_univ _)).hasFPowerSeriesOnSubball (by simp)
    exact hp.ge
  have hs := (hp_series.hasSum_sub (y := z) (by simp)).tsum_eq
  rw [tsum_weight_exp_eq_moment_series hw hr]
  calc
    f z = ∑' n, p n (fun _ => z - 0) := hs.symm
    _ = ∑' k : ℕ, (∑' i, weight i * rate i ^ k) * (-z) ^ k / k.factorial := by
      apply tsum_congr
      intro k
      simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, sub_zero, smul_eq_mul,
        hDeriv, mul_pow, ← neg_one_mul z, moments]
      ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
