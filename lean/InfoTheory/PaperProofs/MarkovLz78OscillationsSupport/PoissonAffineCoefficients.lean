import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars

/-! The canonical coefficients of the affine Poisson equations. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Derivatives at the origin for the affine Poisson equations, with
empty-tree value zero. -/
def poissonAffineCoeff {s : ℕ} (M : PosMarkov s) (a b : Fin s → ℝ) :
    ℕ → Fin s → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i =>
      (if n = 0 then a i else if n = 1 then b i else 0) +
        (∑ j, M.P i j ^ n * poissonAffineCoeff M a b n j) -
        poissonAffineCoeff M a b n i

theorem poissonAffineCoeff_bound {s : ℕ} (M : PosMarkov s) (a b : Fin s → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ A) :
    ∀ n i, |poissonAffineCoeff M a b n i| ≤ A * 3 ^ n := by
  intro n
  induction n with
  | zero =>
    intro i
    simpa only [poissonAffineCoeff, abs_zero, pow_zero, mul_one] using hA
  | succ n ih =>
    intro i
    rw [poissonAffineCoeff]
    by_cases hn : n = 0
    · subst n
      refine (by simpa only [↓reduceIte, poissonAffineCoeff, mul_zero, Finset.sum_const_zero,
        add_zero, sub_zero] using ha i : _ ≤ A).trans ?_
      norm_num
      linarith
    · have hforces : |(if n = 0 then a i else if n = 1 then b i else 0)| ≤ A := by
        simp only [ite_eq_right hn]
        split
        · exact hb i
        · simpa only [abs_zero] using hA
      have hp (j : Fin s) : M.P i j ^ n ≤ M.P i j := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [pow_succ]
        exact mul_le_of_le_one_left (M.pos i j).le
          (pow_le_one₀ (M.pos i j).le (M.P_lt_one i j).le)
      have hsum : |∑ j, M.P i j ^ n * poissonAffineCoeff M a b n j| ≤ A * 3 ^ n := by
        calc
          _ ≤ ∑ j, |M.P i j ^ n * poissonAffineCoeff M a b n j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, M.P i j * (A * 3 ^ n) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg (M.pos i j).le _)]
            exact mul_le_mul (hp j) (ih j) (abs_nonneg _) (M.pos i j).le
          _ = _ := by rw [← Finset.sum_mul, M.row_sum, one_mul]
      have hB : A ≤ A * (3 : ℝ) ^ n :=
        le_mul_of_one_le_right hA (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
      have htriangle :
          |(if n = 0 then a i else if n = 1 then b i else 0) +
              (∑ j, M.P i j ^ n * poissonAffineCoeff M a b n j) -
              poissonAffineCoeff M a b n i| ≤
            |(if n = 0 then a i else if n = 1 then b i else 0)| +
              |∑ j, M.P i j ^ n * poissonAffineCoeff M a b n j| +
              |poissonAffineCoeff M a b n i| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans (add_le_add
          (abs_add_le _ _) (by rw [abs_neg]))
      refine htriangle.trans ((add_le_add (add_le_add hforces hsum) (ih i)).trans ?_)
      rw [pow_succ]
      linarith only [hB]

/-- The exponential generating series of the canonical coefficients
converges absolutely at every real Poisson parameter. -/
theorem summable_poissonAffineCoeff_egf {s : ℕ} (M : PosMarkov s) (a b : Fin s → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ A)
    (i : Fin s) (z : ℝ) :
    Summable (fun n : ℕ => ‖poissonAffineCoeff M a b n i * z ^ n / n.factorial‖) := by
  refine ((Real.summable_pow_div_factorial (3 * |z|)).mul_left A).of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_
  have hn : (0 : ℝ) ≤ n.factorial := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hn, mul_pow, ← mul_div_assoc,
    ← mul_assoc]
  have h := mul_le_mul_of_nonneg_right (poissonAffineCoeff_bound M a b hA ha hb n i)
    (pow_nonneg (abs_nonneg z) n)
  exact div_le_div_of_nonneg_right h hn

/-- The exponential generating series associated with the affine equations. -/
def poissonAffineSeries {s : ℕ} (M : PosMarkov s) (a b : Fin s → ℝ) (i : Fin s) (z : ℝ) : ℝ :=
  ∑' n : ℕ, poissonAffineCoeff M a b n i * z ^ n / n.factorial

/-- The canonical series is analytic over the entire real line. -/
theorem poissonAffineSeries_analytic {s : ℕ} (M : PosMarkov s) (a b : Fin s → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ A)
    (i : Fin s) :
    AnalyticOnNhd ℝ (poissonAffineSeries M a b i) Set.univ := by
  let p := FormalMultilinearSeries.ofScalars ℝ
    (fun n : ℕ => poissonAffineCoeff M a b n i / (n.factorial : ℝ))
  have hp : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    have h := summable_poissonAffineCoeff_egf M a b hA ha hb i (r : ℝ)
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow,
      Real.norm_of_nonneg r.coe_nonneg, div_mul_eq_mul_div] using h
  have hpower : HasFPowerSeriesOnBall (poissonAffineSeries M a b i) p 0 ⊤ := by
    refine ⟨hp.ge, by simp, ?_⟩
    intro y _
    have hs := (summable_poissonAffineCoeff_egf M a b hA ha hb i y).of_norm.hasSum
    simpa only [p, poissonAffineSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, div_mul_eq_mul_div, zero_add] using hs
  intro x _
  exact hpower.analyticAt_of_mem (by simp)

@[simp] theorem poissonAffineSeries_zero {s : ℕ} (M : PosMarkov s)
    (a b : Fin s → ℝ) (i : Fin s) : poissonAffineSeries M a b i 0 = 0 := by
  unfold poissonAffineSeries
  have hz : (fun n : ℕ => poissonAffineCoeff M a b n i * (0 : ℝ) ^ n / n.factorial) =
      fun _ => 0 := by
    funext n
    cases n <;> simp [poissonAffineCoeff]
  rw [hz, tsum_zero]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
