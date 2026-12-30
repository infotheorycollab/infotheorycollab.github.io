import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Annulus

/-! # Fourth and sixth moments of a random shell codeword -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

lemma shellLaw_prob {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 4 ≤ n) :
    IsProbabilityMeasure (shellLaw P n) := cond_isProbabilityMeasure (shell_ne_zero hP hn)

lemma shellLaw_ae {P : ℝ} {n : ℕ} : ∀ᵐ x ∂shellLaw P n, x ∈ shell P n := by
  rw [shellLaw, ProbabilityTheory.cond]
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_shell P n)) _

lemma Integrable.shellLaw {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 4 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f (gaussBlock P n)) : Integrable f (shellLaw P n) := by
  rw [Fading.shellLaw, ProbabilityTheory.cond]
  exact hf.restrict.smul_measure (ENNReal.inv_ne_top.2 (shell_ne_zero hP hn))

lemma shell_integral_le {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 4 ≤ n) {W : (Fin n → ℝ) → ℝ}
    (hW : Measurable W) (hW0 : ∀ g, 0 ≤ W g) (hWi : Integrable W (gaussBlock P n)) (k : ℕ)
    (hom : ∀ r : ℝ, 0 < r → ∀ g, W (fun i => r * g i) = r ^ (2 * k) * W g) :
    ∫ g, W g ∂shellLaw P n ≤ ∫ g, W g ∂gaussBlock P n := by
  have h := shell_lintegral_le hP hn (W := fun g => ENNReal.ofReal (W g)) hW.ennreal_ofReal k
    fun r hr g => by rw [hom r hr, ENNReal.ofReal_mul (by positivity)]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hW0) hW.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hW0) hW.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ h
  rw [← ofReal_integral_eq_lintegral_ofReal hWi (.of_forall hW0)]
  exact ENNReal.ofReal_ne_top

/-- The two shape moments of a random shell codeword have the order seen for Gaussian words. -/
theorem shell_moments {P : ℝ} (hP : 0 < P) : ∃ K > (0 : ℝ), ∀ n : ℕ, 4 ≤ n →
    Integrable (fun x : Fin n → ℝ => ∑ i, (1 + x i ^ 2) ^ 3) (shellLaw P n) ∧
    ∫ x : Fin n → ℝ, ∑ i, (1 + x i ^ 2) ^ 3 ∂shellLaw P n ≤ K * n ∧
    Integrable (fun x : Fin n → ℝ => |∑ i, x i ^ 4 - 3 * n * P ^ 2|) (shellLaw P n) ∧
    ∫ x : Fin n → ℝ, |∑ i, x i ^ 4 - 3 * n * P ^ 2| ∂shellLaw P n ≤ K * √n := by
  set m6 := ∫ z, z ^ 6 ∂gaussP P with hm6
  have hm60 : 0 ≤ m6 := integral_nonneg fun z => by positivity
  set V4 := Var[fun z : ℝ => z ^ 4; gaussP P] with hV4
  have hV40 : 0 ≤ V4 := variance_nonneg _ _
  obtain ⟨mm2, mm4⟩ := gaussP_moments hP.le
  refine ⟨4 * (1 + m6) + (V4 + 1) + 6 * P ^ 2 + 6 * P * (2 * P ^ 2 + 1) + 12 * P ^ 2,
    by positivity, fun n hn => ?_⟩
  have := shellLaw_prob hP hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsn : 1 ≤ √(n : ℝ) := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hsn0 : 0 < √(n : ℝ) := by linarith
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  obtain ⟨p1, p2, -⟩ := block_sum_moments P (n := n) (f := fun z => z ^ 6) (by fun_prop)
    (memLp_pow_gaussP P 6)
  obtain ⟨q1, q2, q3⟩ := block_sum_moments P (n := n) (f := fun z => z ^ 4) (by fun_prop)
    (memLp_pow_gaussP P 4)
  obtain ⟨e1, e2, e3⟩ := energy_moments hP.le n
  rw [mm4] at q2
  have i6 := p1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have i4 := q1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have i6Q := Integrable.shellLaw hP hn i6
  have i4Q := Integrable.shellLaw hP hn i4
  have hc (x : Fin n → ℝ) : ∑ i, (1 + x i ^ 2) ^ 3 ≤ 4 * n + 4 * ∑ i, x i ^ 6 := by
    calc _ ≤ ∑ i, (4 + 4 * x i ^ 6) := Finset.sum_le_sum fun i _ => by
          nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + x i ^ 2) (sq_nonneg (1 - x i ^ 2))]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  have hj : Integrable (fun x : Fin n → ℝ => 4 * (n : ℝ) + 4 * ∑ i, x i ^ 6) (shellLaw P n) :=
    (integrable_const _).add (i6Q.const_mul 4)
  have i3 : Integrable (fun x : Fin n → ℝ => ∑ i, (1 + x i ^ 2) ^ 3) (shellLaw P n) :=
    hj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]; exact hc x)
  have i5 : Integrable (fun x : Fin n → ℝ => |∑ i, x i ^ 4 - 3 * n * P ^ 2|) (shellLaw P n) :=
    (i4Q.sub (integrable_const _)).abs
  have hrest : 0 ≤ (V4 + 1) + 6 * P ^ 2 + 6 * P * (2 * P ^ 2 + 1) + 12 * P ^ 2 := by positivity
  refine ⟨i3, ?_, i5, ?_⟩
  · refine (integral_mono i3 hj hc).trans ?_
    have e4 : ∫ x : Fin n → ℝ, 4 * ∑ i, x i ^ 6 ∂shellLaw P n =
        4 * ∫ x : Fin n → ℝ, ∑ i, x i ^ 6 ∂shellLaw P n := integral_const_mul _ _
    rw [integral_add (integrable_const _) (i6Q.const_mul 4), e4]
    have h1 := shell_integral_le hP hn (W := fun x : Fin n → ℝ => ∑ i, x i ^ 6) (by fun_prop)
      (fun g => Finset.sum_nonneg fun i _ => by positivity) i6 3 fun r _ g => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [p2, ← hm6] at h1
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [mul_nonneg hrest hn0.le]
  · set W : (Fin n → ℝ) → ℝ := fun x => |∑ i, x i ^ 4 - 3 / n * energy x ^ 2| with hW
    have hen := measurable_energy (n := n)
    have hWm : Measurable W := by simp only [hW]; fun_prop
    set Y : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i ^ 4 - 3 * n * P ^ 2 with hY
    set a : (Fin n → ℝ) → ℝ := fun x => energy x - n * P with ha
    have hYsq : ∫ x, Y x ^ 2 ∂gaussBlock P n = n * V4 := by
      rw [← q3, variance_eq_integral q1.aestronglyMeasurable.aemeasurable, q2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hY]; ring
    have hasq : ∫ x, a x ^ 2 ∂gaussBlock P n = 2 * n * P ^ 2 := by
      rw [← e3, variance_eq_integral e1.aestronglyMeasurable.aemeasurable, e2]
    have iY : Integrable (fun x => Y x ^ 2) (gaussBlock P n) :=
      (q1.sub (memLp_const (3 * n * P ^ 2))).integrable_sq
    have ia : Integrable (fun x => a x ^ 2) (gaussBlock P n) :=
      (e1.sub (memLp_const (n * P))).integrable_sq
    have habs : ∀ v : ℝ, |v| ≤ v ^ 2 / √n + √n := fun v => by
      rw [← sub_nonneg]
      have : v ^ 2 / √n + √n - |v| = ((|v| - √n) ^ 2 + |v| * √n) / √n := by
        field_simp; rw [← sq_abs v]; ring
      rw [this]; positivity
    set Z : (Fin n → ℝ) → ℝ := fun x => (Y x ^ 2 / √n + √n) +
      3 / n * (a x ^ 2 + 2 * n * P * (a x ^ 2 / √n + √n)) with hZ
    have hWZ : ∀ x, W x ≤ Z x := fun x => by
      have h1 : W x ≤ |Y x| + 3 / n * (|a x| * |energy x + n * P|) := by
        have h2 : ∑ i, x i ^ 4 - 3 / n * energy x ^ 2 = Y x - 3 / n * (a x * (energy x + n * P)) := by
          simp only [hY, ha]; field_simp; ring
        simp only [hW]
        rw [h2, ← abs_mul]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul (3 / (n : ℝ)), abs_of_nonneg (by positivity : 0 ≤ 3 / (n : ℝ))]
      have h3 : |energy x + n * P| ≤ |a x| + 2 * n * P := by
        have h4 : energy x + n * P = a x + 2 * n * P := by simp only [ha]; ring
        rw [h4]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * n * P)]
      have h5 : |a x| * |energy x + n * P| ≤ a x ^ 2 + 2 * n * P * (a x ^ 2 / √n + √n) := by
        calc _ ≤ |a x| * (|a x| + 2 * n * P) := by gcongr
          _ = a x ^ 2 + 2 * n * P * |a x| := by rw [← sq_abs (a x)]; ring
          _ ≤ _ := by gcongr; exact habs _
      calc W x ≤ _ := h1
        _ ≤ _ := by
          simp only [hZ]
          gcongr
          exact habs _
    have j1 : Integrable (fun x => Y x ^ 2 / √n + √n) (gaussBlock P n) :=
      (iY.div_const _).add (integrable_const _)
    have j2 : Integrable (fun x => a x ^ 2 / √n + √n) (gaussBlock P n) :=
      (ia.div_const _).add (integrable_const _)
    have j3 : Integrable (fun x => a x ^ 2 + 2 * n * P * (a x ^ 2 / √n + √n)) (gaussBlock P n) :=
      ia.add (j2.const_mul _)
    have iZ : Integrable Z (gaussBlock P n) := j1.add (j3.const_mul _)
    have iW : Integrable W (gaussBlock P n) := iZ.mono' hWm.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hWZ x)
    have hEZ : ∫ x, Z x ∂gaussBlock P n = (n * V4 / √n + √n) +
        3 / n * (2 * n * P ^ 2 + 2 * n * P * (2 * n * P ^ 2 / √n + √n)) := by
      have k1 : ∫ x, (Y x ^ 2 / √n + √n) ∂gaussBlock P n = n * V4 / √n + √n := by
        rw [integral_add (iY.div_const _) (integrable_const _), integral_div, hYsq]; simp
      have k2 : ∫ x, (a x ^ 2 / √n + √n) ∂gaussBlock P n = 2 * n * P ^ 2 / √n + √n := by
        rw [integral_add (ia.div_const _) (integrable_const _), integral_div, hasq]; simp
      simp only [hZ]
      rw [integral_add j1 (j3.const_mul _), integral_const_mul, integral_add ia (j2.const_mul _),
        integral_const_mul, k1, k2, hasq]
    have hEZ' : ∫ x, Z x ∂gaussBlock P n ≤
        ((V4 + 1) + 6 * P ^ 2 + 6 * P * (2 * P ^ 2 + 1)) * √n := by
      rw [hEZ]
      have h1 : (n : ℝ) / √n = √n := by rw [div_eq_iff hsn0.ne', ← sq, hsn2]
      have h2 : (n * V4 / √n + √n) + 3 / n * (2 * n * P ^ 2 + 2 * n * P * (2 * n * P ^ 2 / √n + √n))
          = (V4 * (n / √n) + √n) + (6 * P ^ 2 + 6 * P * (2 * P ^ 2 * (n / √n) + √n)) := by
        field_simp; ring
      rw [h2, h1]
      nlinarith [mul_nonneg (sq_nonneg P) (sub_nonneg.2 hsn)]
    have h1 := shell_integral_le hP hn hWm (fun g => abs_nonneg _) iW 2 fun r hr g => by
      simp only [hW]
      have : energy (fun i => r * g i) = r ^ 2 * energy g := by
        simp only [energy, mul_pow, Finset.mul_sum]
      rw [this, ← abs_of_nonneg (by positivity : 0 ≤ r ^ (2 * 2)), ← abs_mul]
      congr 1
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    have iWQ := Integrable.shellLaw hP hn iW
    have h2 : ∫ x : Fin n → ℝ, |∑ i, x i ^ 4 - 3 * n * P ^ 2| ∂shellLaw P n ≤
        ∫ x, (W x + 12 * P ^ 2) ∂shellLaw P n := by
      refine integral_mono_ae i5 (iWQ.add (integrable_const _)) ?_
      filter_upwards [shellLaw_ae] with x hx
      have h3 : ∑ i, x i ^ 4 - 3 * n * P ^ 2 = (∑ i, x i ^ 4 - 3 / n * energy x ^ 2) +
          3 / n * ((energy x - n * P) * (energy x + n * P)) := by field_simp; ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      have h4 : |3 / (n : ℝ) * ((energy x - n * P) * (energy x + n * P))| ≤ 12 * P ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / (n : ℝ))]
        have h5 : |energy x - n * P| ≤ 2 * P := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        have h6 : |energy x + n * P| ≤ 2 * n * P := by
          rw [abs_of_nonneg (by have := energy_nonneg x; positivity)]; linarith [hx.2]
        calc _ ≤ 3 / (n : ℝ) * (2 * P * (2 * n * P)) := by gcongr
          _ = _ := by field_simp; ring
      linarith
    rw [integral_add iWQ (integrable_const _)] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    have h7 : 12 * P ^ 2 ≤ 12 * P ^ 2 * √n := le_mul_of_one_le_right (by positivity) hsn
    have h8 : 0 ≤ 4 * (1 + m6) * √n := by positivity
    have h9 := integral_mono iW iZ hWZ
    linarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
