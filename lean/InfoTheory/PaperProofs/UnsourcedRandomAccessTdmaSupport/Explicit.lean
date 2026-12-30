import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Penalty

/-! A numerical value for the constant in the linear penalty. It is extremely small. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

lemma exp_le_three_pow (n : ℕ) : exp (n:ℝ) ≤ 3 ^ n := by
  have h : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc exp (n:ℝ) = exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ n := pow_le_pow_left₀ (exp_pos _).le h n

lemma weightC_le {lo hi : ℝ} (h1 : 1 ≤ lo) (h2 : 0 < hi) (h3 : hi ≤ 5) : weightC lo hi ≤ 14 * 3 ^ 25 := by
  have a : 1 / lo ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  have a0 : 0 ≤ 1 / lo := by positivity
  have b : exp (hi * (1 + 1 / lo + 1) ^ 2 / 2 + 2 / lo) ≤ 3 ^ 25 := by
    refine le_trans (exp_le_exp.2 ?_) (exp_le_three_pow 25)
    have c : (1 + 1 / lo + 1) ^ 2 ≤ 9 := by nlinarith
    have d : 2 / lo = 2 * (1 / lo) := by ring
    have e : hi * (1 + 1 / lo + 1) ^ 2 ≤ 5 * 9 := mul_le_mul h3 c (sq_nonneg _) (by norm_num)
    rw [d]; push_cast; linarith
  have p := exp_pos (hi * (1 + 1 / lo + 1) ^ 2 / 2 + 2 / lo)
  unfold weightC
  calc _ = exp (hi * (1 + 1 / lo + 1) ^ 2 / 2 + 2 / lo) * (4 + 2 * hi) := by ring
    _ ≤ 3 ^ 25 * 14 := mul_le_mul b (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

lemma freqC_bounds {lo hi : ℝ} (h1 : 1 ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ 5) : 1 / 50 ≤ freqC lo hi ∧ freqC lo hi * hi ≤ 1 / 4 := by
  have hhi : 0 < hi := by linarith
  have a : 1 / 10 ≤ min 1 (√(lo / (16 * hi))) := by
    refine le_min (by norm_num) (le_sqrt_of_sq_le ?_)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have b : min 1 (√(lo / (16 * hi))) ≤ 1 / 4 := by
    refine (min_le_right _ _).trans ((sqrt_le_left (by norm_num)).2 ?_)
    rw [div_le_iff₀ (by positivity)]; linarith
  constructor
  · rw [freqC, le_div_iff₀ hhi]; nlinarith
  · rw [freqC, div_mul_cancel₀ _ hhi.ne']; exact b

lemma ampC_le {lo hi : ℝ} (h1 : 1 ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ 5) : 0 < ampC lo hi ∧ ampC lo hi ≤ 125 := by
  obtain ⟨a, b⟩ := freqC_bounds h1 h2 h3
  have hf : 0 < freqC lo hi := by linarith
  have hhi : 0 < hi := by linarith
  have c : 1 / 2 ≤ cos 1 := by
    have := Real.cos_one_pos
    have h := Real.one_sub_sq_div_two_le_cos (x := 1)
    linarith
  have hu : freqC lo hi ≤ 1 / 4 := by nlinarith
  have d : 4 / 5 ≤ exp (-(freqC lo hi ^ 2 * hi / 2)) := by
    have := Real.add_one_le_exp (-(freqC lo hi ^ 2 * hi / 2))
    nlinarith
  have e : 2 / 5 ≤ exp (-(freqC lo hi ^ 2 * hi / 2)) * cos 1 := by nlinarith
  have g : 1 / 125 ≤ freqC lo hi * (exp (-(freqC lo hi ^ 2 * hi / 2)) * cos 1) := by nlinarith
  unfold ampC
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith

lemma varC_ge {lo hi : ℝ} (h1 : 1 ≤ lo) (h2 : 2 ≤ hi) (h3 : hi ≤ 5) : 1 / 10 ^ 6 ≤ varC lo hi := by
  have hhi : 0 < hi := by linarith
  have a : exp hi ≤ 243 := by
    refine (exp_le_exp.2 h3).trans ?_
    have := exp_le_three_pow 5; norm_num at this; exact this
  have b : sinh hi ≤ 243 := by rw [sinh_eq]; linarith [exp_pos (-hi), exp_pos hi]
  have b0 : 0 ≤ sinh hi := sinh_nonneg_iff.2 hhi.le
  have c : sinh hi / hi ≤ 122 := by rw [div_le_iff₀ hhi]; linarith
  have d : exp hi / hi ≤ 122 := by rw [div_le_iff₀ hhi]; linarith
  have e : (sinh hi / hi + exp hi / hi + 1) * (2 * hi + 2) ≤ 245 * 12 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have f : 0 < (sinh hi / hi + exp hi / hi + 1) * (2 * hi + 2) := by positivity
  have g : min (lo / 4) (1 / 4) = 1 / 4 := min_eq_right (by linarith)
  unfold varC
  rw [g, le_div_iff₀ (by positivity)]
  linarith

/-- For single-user energies between `2` and `4`, every excess user costs at least `10⁻²⁷`. -/
theorem excessC_ge {A₀ H : ℝ} (h1 : 2 ≤ A₀) (h2 : A₀ ≤ 4) (h3 : A₀ ≤ H) (h4 : H ≤ 5) : 1 / 10 ^ 27 ≤ excessC A₀ H := by
  have lo1 : 1 ≤ A₀ / 2 := by linarith
  have hw := weightC_le lo1 (show 0 < H by linarith) h4
  have hw0 : 0 < weightC (A₀ / 2) H := by have : 0 < H := by linarith
                                          unfold weightC; positivity
  obtain ⟨f1, f2⟩ := freqC_bounds lo1 (show A₀ / 2 ≤ H by linarith) h4
  obtain ⟨a0, a1⟩ := ampC_le lo1 (show A₀ / 2 ≤ H by linarith) h4
  have hv := varC_ge lo1 (show 2 ≤ H by linarith) h4
  have hf : freqC (A₀ / 2) H ≤ 1 / 4 := by nlinarith
  refine le_min ?_ ?_
  · have s1 : √(A₀ / 2) ≤ √2 := sqrt_le_sqrt (by linarith)
    have s2 : √A₀ ≤ 2 := by rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]; exact sqrt_le_sqrt h2
    have s3 : √A₀ = √2 * √(A₀ / 2) := by rw [← sqrt_mul (by norm_num)]; congr 1; ring
    have s4 : 1 ≤ √(A₀ / 2) := le_sqrt_of_sq_le (by linarith)
    have s5 : (7 / 5 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    have s6 : 2 / 5 ≤ √A₀ - √(A₀ / 2) := by rw [s3]; nlinarith
    have p := Phi_lower (sqrt_nonneg (A₀ / 2)) (by linarith) s2
    have q : 1 / 1000 ≤ gaussianPDFReal 0 1 2 := by
      rw [gaussianPDFReal]
      have e1 : exp (-((2:ℝ) - 0) ^ 2 / (2 * ((1:ℝ≥0):ℝ))) = (exp 2)⁻¹ := by rw [← exp_neg]; congr 1; norm_num
      have e2 : exp 2 ≤ 9 := by have := exp_le_three_pow 2; norm_num at this; exact this
      have e3 : √(2 * π * ((1:ℝ≥0):ℝ)) ≤ 3 := by
        rw [sqrt_le_left (by norm_num)]; simp; linarith [Real.pi_le_four]
      have e4 : 0 < √(2 * π * ((1:ℝ≥0):ℝ)) := sqrt_pos.2 (by simp; positivity)
      rw [e1, ← mul_inv, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc _ ≤ (3:ℝ) * 9 := mul_le_mul e3 e2 (exp_pos _).le (by norm_num)
        _ ≤ 1000 := by norm_num
    have : 1 / 1000 * (2 / 5) ≤ gaussianPDFReal 0 1 2 * (√A₀ - √(A₀ / 2)) := mul_le_mul q s6 (by norm_num) (by linarith)
    refine le_trans ?_ (this.trans p)
    norm_num
  · have d1 : ampC (A₀ / 2) H ^ 2 * (4 + freqC (A₀ / 2) H ^ 2) ≤ 125 ^ 2 * 5 :=
      mul_le_mul (pow_le_pow_left₀ a0.le a1 2) (by nlinarith) (by positivity) (by norm_num)
    have d2 : 128 * (ampC (A₀ / 2) H ^ 2 * (4 + freqC (A₀ / 2) H ^ 2)) * weightC (A₀ / 2) H ≤ 128 * (125 ^ 2 * 5) * (14 * 3 ^ 25) :=
      mul_le_mul (mul_le_mul_of_nonneg_left d1 (by norm_num)) hw hw0.le (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left d2 (by positivity)) (le_trans ?_ hv)
    norm_num

/-- **Linear penalty with an explicit constant**, for single-user energies between `2` and `4`. -/
theorem penalty_explicit {ε A₀ : ℝ} (h1 : 2 ≤ A₀) (h2 : A₀ ≤ 4) (hP : Phi (√A₀) = 1 - ε) :
    ∀ μ > 1, ENNReal.ofReal (A₀ + 1 / 10 ^ 27 * (1 - 1 / μ)) ≤ limitEnergy 2 μ ε := by
  intro μ hμ
  obtain ⟨c, -, ec, h⟩ := penalty_lower_explicit (show 0 < A₀ by linarith) hP
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h μ hμ)
  have hc := excessC_ge h1 h2 (show A₀ ≤ A₀ + 1 by linarith) (by linarith)
  have s : 1 ≤ √A₀ := le_sqrt_of_sq_le (by linarith)
  have hc' : 1 / 10 ^ 27 ≤ c := by
    rw [ec]; refine le_min (by norm_num) ?_
    have : (0:ℝ) < 1 / 10 ^ 27 := by positivity
    nlinarith
  have : 0 ≤ 1 - 1 / μ := by rw [sub_nonneg, div_le_one (by linarith)]; exact hμ.le
  have := mul_le_mul_of_nonneg_right hc' this
  linarith

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
