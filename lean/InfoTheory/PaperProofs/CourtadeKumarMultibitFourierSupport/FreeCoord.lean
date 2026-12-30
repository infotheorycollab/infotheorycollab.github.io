import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Elementary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Lemma 4 (free coordinates)

For `H : {-1,1}^n → {-1,0,1}` with `d = Pr(H ≠ 0) > 0` and any `U ⊆ [n]`,
`∑_{i∈U} Ĥ(i)² ≤ 2 d² ln(2/d)`.
-/

open scoped BigOperators
open Real InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- `E[H · S] = ∑ m_i Ĥ(i)` for a linear form `S`. -/
theorem avg_mul_rsum {n : ℕ} (H : Cube n → ℝ) (m : Fin n → ℝ) :
    avg (fun x => H x * rsum m x) = ∑ i, m i * avg (fun x => H x * sgn (x i)) := by
  unfold rsum
  simp_rw [Finset.mul_sum]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun x : Cube n => H x * (m i * sgn (x i))) =
    fun x => m i * (H x * sgn (x i)) from funext fun x => by ring, avg_mul_left]

/-- Sub-Gaussian bound for `E e^{t|S|}`. -/
theorem avg_exp_abs_rsum_le {n : ℕ} (m : Fin n → ℝ) (t : ℝ) :
    avg (fun x => Real.exp (t * |rsum m x|)) ≤ 2 * Real.exp (t ^ 2 * (∑ i, m i ^ 2) / 2) := by
  have hpt : ∀ x, Real.exp (t * |rsum m x|) ≤
      Real.exp (t * rsum m x) + Real.exp ((-t) * rsum m x) := by
    intro x
    rcases le_total 0 (rsum m x) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-t) * rsum m x)]
    · rw [abs_of_nonpos h, show t * -rsum m x = (-t) * rsum m x by ring]
      linarith [Real.exp_pos (t * rsum m x)]
  have hprod : ∀ s : ℝ, ∏ i, Real.cosh (s * m i) ≤ Real.exp (s ^ 2 * (∑ i, m i ^ 2) / 2) := by
    intro s
    have e : s ^ 2 * (∑ i, m i ^ 2) / 2 = ∑ i, (s * m i) ^ 2 / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
      (fun i _ => Real.cosh_le_exp_half_sq _)
  calc avg (fun x => Real.exp (t * |rsum m x|))
      ≤ avg (fun x => Real.exp (t * rsum m x) + Real.exp ((-t) * rsum m x)) := avg_mono hpt
    _ = ∏ i, Real.cosh (t * m i) + ∏ i, Real.cosh ((-t) * m i) := by
        rw [avg_add, avg_exp_rsum, avg_exp_rsum]
    _ ≤ Real.exp (t ^ 2 * (∑ i, m i ^ 2) / 2) + Real.exp ((-t) ^ 2 * (∑ i, m i ^ 2) / 2) :=
        add_le_add (hprod t) (hprod (-t))
    _ = 2 * Real.exp (t ^ 2 * (∑ i, m i ^ 2) / 2) := by rw [neg_sq]; ring

/-- **Lemma 4 (free coordinates).** -/
theorem free_coords {n : ℕ} (H : Cube n → ℝ) (hH : ∀ x, H x = -1 ∨ H x = 0 ∨ H x = 1)
    (U : Finset (Fin n)) (hd : 0 < avg (fun x => H x ^ 2)) :
    ∑ i ∈ U, avg (fun x => H x * sgn (x i)) ^ 2 ≤
      2 * avg (fun x => H x ^ 2) ^ 2 * Real.log (2 / avg (fun x => H x ^ 2)) := by
  classical
  set d := avg (fun x => H x ^ 2) with hd_def
  have hH2 : ∀ x, H x ^ 2 ≤ 1 := fun x => by
    rcases hH x with h | h | h <;> rw [h] <;> norm_num
  have hd1 : d ≤ 1 := by
    calc d ≤ avg (fun _ : Cube n => (1 : ℝ)) := avg_mono hH2
      _ = 1 := avg_const 1
  have hL : 0 < Real.log (2 / d) := Real.log_pos (by rw [lt_div_iff₀ hd]; linarith)
  set c : Fin n → ℝ := fun i => if i ∈ U then avg (fun x => H x * sgn (x i)) else 0 with hc
  have hN2 : ∑ i ∈ U, avg (fun x => H x * sgn (x i)) ^ 2 = ∑ i, c i ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
    have h1 : ∑ i ∈ Finset.univ.filter (· ∈ U), c i ^ 2 =
        ∑ i ∈ U, avg (fun x => H x * sgn (x i)) ^ 2 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i hi => by simp [hc, hi]
    have h2 : ∑ i ∈ Finset.univ.filter (· ∉ U), c i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hc, (Finset.mem_filter.mp hi).2]
    rw [h1, h2, add_zero]
  rw [hN2]
  set N2 := ∑ i, c i ^ 2
  have hN20 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hN20 with h0 | hpos
  · rw [← h0]; positivity
  set N := Real.sqrt N2
  have hN : 0 < N := Real.sqrt_pos.mpr hpos
  set u : Fin n → ℝ := fun i => c i / N
  have hu2 : ∑ i, u i ^ 2 = 1 := by
    simp only [u, div_pow]; rw [← Finset.sum_div, Real.sq_sqrt hN20, div_self hpos.ne']
  -- `E[H Z] = N`
  have hHZ : avg (fun x => H x * rsum u x) = N := by
    rw [avg_mul_rsum]
    have : ∀ i, u i * avg (fun x => H x * sgn (x i)) = c i ^ 2 / N := fun i => by
      simp only [u, hc]; split_ifs <;> ring
    simp_rw [this]; rw [← Finset.sum_div]
    rw [show (∑ i, c i ^ 2) = N ^ 2 from (Real.sq_sqrt hN20).symm]; field_simp
  -- pointwise Young-type bound
  set t := Real.sqrt (2 * Real.log (2 / d))
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = 2 * Real.log (2 / d) := Real.sq_sqrt (by linarith)
  set A := 2 * Real.exp (t ^ 2 / 2) / d
  have hA : 0 < A := by positivity
  have hpt : ∀ x, t * (H x * rsum u x) ≤
      H x ^ 2 * (Real.log A - 1) + Real.exp (t * |rsum u x|) / A := by
    intro x
    have hy : t * |rsum u x| ≤ Real.log A + Real.exp (t * |rsum u x|) / A - 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp (t * |rsum u x|) / A)
      rw [Real.log_div (Real.exp_pos _).ne' hA.ne', Real.log_exp] at this
      linarith
    have hE : 0 ≤ Real.exp (t * |rsum u x|) / A := by positivity
    rcases hH x with h | h | h
    · rw [h]
      have : t * (-1 * rsum u x) ≤ t * |rsum u x| := by
        apply mul_le_mul_of_nonneg_left _ ht.le; linarith [neg_abs_le (rsum u x)]
      norm_num at this ⊢; linarith
    · rw [h]; simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]; exact hE
    · rw [h]
      have : t * (1 * rsum u x) ≤ t * |rsum u x| := by
        apply mul_le_mul_of_nonneg_left _ ht.le; linarith [le_abs_self (rsum u x)]
      norm_num at this ⊢; linarith
  have havg := avg_mono hpt
  rw [avg_mul_left, hHZ] at havg
  have h1 : avg (fun x => H x ^ 2 * (Real.log A - 1) + Real.exp (t * |rsum u x|) / A) =
      d * (Real.log A - 1) + avg (fun x => Real.exp (t * |rsum u x|)) / A := by
    rw [avg_add]
    congr 1
    · rw [show (fun x => H x ^ 2 * (Real.log A - 1)) = fun x => (Real.log A - 1) * H x ^ 2 from
        funext fun x => by ring, avg_mul_left]; ring
    · rw [show (fun x => Real.exp (t * |rsum u x|) / A) =
        fun x => A⁻¹ * Real.exp (t * |rsum u x|) from funext fun x => by ring, avg_mul_left]
      ring
  have h2 := avg_exp_abs_rsum_le u t
  rw [hu2, mul_one] at h2
  have hAd : 2 * Real.exp (t ^ 2 / 2) / A = d := by
    simp only [A]; field_simp
  have hlogA : Real.log A = Real.log (2 / d) + t ^ 2 / 2 := by
    simp only [A]
    rw [Real.log_div (by positivity) hd.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div (by norm_num) hd.ne']
    ring
  have h3 : avg (fun x => Real.exp (t * |rsum u x|)) / A ≤ d := by
    rw [← hAd]; exact div_le_div_of_nonneg_right h2 hA.le
  have htN : t * N ≤ 2 * d * Real.log (2 / d) := by
    rw [h1] at havg
    have : d * (Real.log A - 1) + d = 2 * d * Real.log (2 / d) := by
      rw [hlogA, ht2]; ring
    linarith
  have hsq : (t * N) ^ 2 ≤ (2 * d * Real.log (2 / d)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) htN 2
  rw [mul_pow, ht2, Real.sq_sqrt hN20] at hsq
  have hL2 : 0 < 2 * Real.log (2 / d) := by linarith
  have : 2 * Real.log (2 / d) * N2 ≤ 2 * Real.log (2 / d) * (2 * d ^ 2 * Real.log (2 / d)) := by
    nlinarith
  exact le_of_mul_le_mul_left this hL2

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
