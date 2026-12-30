import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Scheme
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.SumRate
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.CeoParams

/-!
# Certified constants for `M = 256`, `k = 11/2`

`γ₀(256, 11/2) ≤ 3.216 · 10⁻⁴`, `H̄(256, 11/2) ≤ 6.65`, and the quantity
`X = 2πe((M/(2k) + 1)² + 1/12) = 2^{2H̄}` is at most `X̄ = 2 · 3.1416 · 2.7182818286 · 855589/1452`.
All bounds use only the rational enclosures of `π`, `e` and `log 2` available in Mathlib.
-/

open Real MeasureTheory

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

lemma log2_two_pow (m : ℕ) : log2 ((2 : ℝ) ^ m) = m := by
  unfold log2; rw [Real.log_pow]; field_simp

lemma log2_pow' (y : ℝ) (n : ℕ) : log2 (y ^ n) = n * log2 y := by
  unfold log2; rw [Real.log_pow]; ring

lemma log2_le_of_pow_le {y : ℝ} (hy : 0 < y) {n m : ℕ} (hn : 0 < n) (h : y ^ n ≤ 2 ^ m) :
    log2 y ≤ (m : ℝ) / n := by
  have h1 := log2_le_log2 (pow_pos hy n) h
  rw [log2_two_pow, log2_pow'] at h1
  rw [le_div_iff₀ (by exact_mod_cast hn)]; linarith

lemma le_log2_of_pow_le {y : ℝ} (hy : 0 < y) {n m : ℕ} (hn : 0 < n) (h : 2 ^ m ≤ y ^ n) :
    (m : ℝ) / n ≤ log2 y := by
  have h1 := log2_le_log2 (by positivity) h
  rw [log2_two_pow, log2_pow'] at h1
  rw [div_le_iff₀ (by exact_mod_cast hn)]; linarith

lemma log2_lt_log2 {a b : ℝ} (ha : 0 < a) (hab : a < b) : log2 a < log2 b := by
  unfold log2
  exact div_lt_div_of_pos_right (Real.log_lt_log ha hab) (Real.log_pos (by norm_num))

lemma log2_256 : log2 (256 : ℝ) = 8 := by
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, log2_two_pow]; norm_num

/-! ### The Gaussian tail at `a = 1397/256` -/

lemma exp_half_a_sq_ge : (2920000 : ℝ) ≤ Real.exp (1951609 / 131072) := by
  have h14 : Real.exp (1951609 / 131072) = Real.exp 1 ^ 14 * Real.exp (116601 / 131072) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he : (2.7182818283 : ℝ) ^ 14 ≤ Real.exp 1 ^ 14 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 14
  have hx := Real.sum_le_exp_of_nonneg (x := (116601 / 131072 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hx
  rw [h14]
  have hpos : (0 : ℝ) ≤ 2.7182818283 ^ 14 := by positivity
  calc (2920000 : ℝ) ≤ 2.7182818283 ^ 14 * (1 + 116601 / 131072 + (116601 / 131072) ^ 2 / 2 +
        (116601 / 131072) ^ 3 / 6 + (116601 / 131072) ^ 4 / 24) := by norm_num
    _ ≤ Real.exp 1 ^ 14 * Real.exp (116601 / 131072) :=
        mul_le_mul he (by norm_num; linarith) (by norm_num) (by positivity)

lemma sqrt_two_pi_ge : (2.50659 : ℝ) ≤ √(2 * π) := by
  rw [show (2.50659 : ℝ) = √(2.50659 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by have := Real.pi_gt_d4; nlinarith)

lemma stdPdf_a_le : stdPdf (1397 / 256) ≤ (2.50659 : ℝ)⁻¹ * (2920000 : ℝ)⁻¹ := by
  unfold stdPdf
  have he : Real.exp (-(1 / 2) * (1397 / 256 : ℝ) ^ 2) = (Real.exp (1951609 / 131072))⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [he]
  exact mul_le_mul (inv_anti₀ (by norm_num) sqrt_two_pi_ge)
    (inv_anti₀ (by norm_num) exp_half_a_sq_ge) (by positivity) (by positivity)

/-- `γ₀(256, 11/2) ≤ 3.216 · 10⁻⁴`. -/
theorem gamma0_le : gamma0 256 (11 / 2) ≤ 3216 / 10 ^ 7 := by
  unfold gamma0 stdTail
  have ha : (11 / 2 : ℝ) * (1 - 2 / 256) = 1397 / 256 := by norm_num
  rw [ha]
  have ht := tail_le (1397 / 256 : ℝ) (by norm_num)
  have hp := stdPdf_a_le
  have hp0 := stdPdf_nonneg (1397 / 256 : ℝ)
  have hT : (∫ x in Set.Ioi (1397 / 256 : ℝ), stdPdf x) ≤ stdPdf (1397 / 256) * (256 / 1397) := by
    calc _ ≤ stdPdf (1397 / 256) / (1397 / 256) := ht
      _ = stdPdf (1397 / 256) * (256 / 1397) := by ring
  norm_num at hp ⊢
  linarith

lemma stdTail_nonneg (a : ℝ) : 0 ≤ stdTail a :=
  setIntegral_nonneg measurableSet_Ioi fun x _ => stdPdf_nonneg x

lemma gamma0_pos : 0 < gamma0 256 (11 / 2) := by
  unfold gamma0
  have h1 := stdPdf_nonneg ((11 / 2 : ℝ) * (1 - 2 / 256))
  have h2 := stdTail_nonneg ((11 / 2 : ℝ) * (1 - 2 / 256))
  have h3 : (0 : ℝ) ≤ 11 / 2 * (1 - 2 / 256) := by norm_num
  have : 0 ≤ 11 / 2 * (1 - 2 / 256) * stdPdf (11 / 2 * (1 - 2 / 256)) := mul_nonneg h3 h1
  have : (0 : ℝ) < 2 * (11 / 2) ^ 2 / (3 * 256 ^ 2) := by norm_num
  linarith

/-! ### The rate constant -/

/-- `X = 2πe((M/(2k) + 1)² + 1/12)` at `M = 256`, `k = 11/2`, so that `H̄ = ½ log₂ X`. -/
def Xc : ℝ := 2 * π * Real.exp 1 * (((256 : ℝ) / (2 * (11 / 2)) + 1) ^ 2 + 1 / 12)

/-- Rational upper bound on `X`. -/
def Xbar : ℝ := 2 * 3.1416 * 2.7182818286 * (855589 / 1452)

lemma hBar_eq : hBar 256 (11 / 2) = (1 / 2) * log2 Xc := rfl

lemma Xc_pos : 0 < Xc := by unfold Xc; have := Real.pi_pos; positivity

lemma Xc_le : Xc ≤ Xbar := by
  unfold Xc Xbar
  have hq : ((256 : ℝ) / (2 * (11 / 2)) + 1) ^ 2 + 1 / 12 = 855589 / 1452 := by norm_num
  rw [hq]
  have h1 : π * Real.exp 1 ≤ 3.1416 * 2.7182818286 :=
    mul_le_mul Real.pi_lt_d4.le Real.exp_one_lt_d9.le (Real.exp_pos 1).le (by norm_num)
  nlinarith [h1]

/-- `H̄(256, 11/2) ≤ 6.65`. -/
theorem hBar_le : hBar 256 (11 / 2) ≤ 133 / 20 := by
  rw [hBar_eq]
  have h1 : log2 Xc ≤ log2 (8192 * 1.2286) :=
    log2_le_log2 Xc_pos (Xc_le.trans (by unfold Xbar; norm_num))
  rw [log2_mul' (by norm_num) (by norm_num),
    show (8192 : ℝ) = 2 ^ 13 by norm_num, log2_two_pow] at h1
  have hy := log2_le_of_pow_le (y := (1.2286 : ℝ)) (by norm_num) (n := 10) (m := 3)
    (by norm_num) (by norm_num)
  norm_num at hy h1 ⊢
  linarith

/-- The symmetric scheme pair `((log₂ M + H̄)/2, (log₂ M + H̄)/2)`. -/
def Rstar : ℝ × ℝ := ((8 + hBar 256 (11 / 2)) / 2, (8 + hBar 256 (11 / 2)) / 2)

/-- `2 (8 + H̄) = log₂ (2¹⁶ X)`. -/
lemma two_Rsum_eq : 2 * (Rstar.1 + Rstar.2) = log2 (2 ^ 16 * Xc) := by
  unfold Rstar
  rw [log2_mul' (by norm_num) Xc_pos, log2_two_pow, hBar_eq]
  push_cast; ring

/-- Scheme membership at `M = 256`, `k = 11/2` for any difference instance. -/
theorem scheme_mem_256 {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {R : ℝ × ℝ}
    (h1 : hBar 256 (11 / 2) ≤ R.1) (h2 : hBar 256 (11 / 2) ≤ R.2)
    (h12 : 8 + hBar 256 (11 / 2) ≤ R.1 + R.2) :
    R ∈ sqRegion r c (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)) := by
  have e : ((255 + 1 : ℕ) : ℝ) = 256 := by norm_num
  have := scheme_mem 255 (by rw [e]; norm_num) (k := 11 / 2) (by norm_num) hr0 hr1
    (R := R) (c := c) (by rw [e]; exact h1) (by rw [e]; exact h2)
    (by rw [e, log2_256]; exact h12)
  rwa [e] at this

lemma Rstar_mem {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Rstar ∈ sqRegion r c (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)) := by
  have h := hBar_le
  exact scheme_mem_256 hr0 hr1 (by unfold Rstar; dsimp only; linarith)
    (by unfold Rstar; dsimp only; linarith) (by unfold Rstar; dsimp only; linarith)

/-! ### Comparison with the Gaussian Berger–Tung sum-rate bound -/

/-- `4(K - m D)/D² ≤ 4(K - m d)/d²` for `0 < d ≤ D`, `m ≥ 0`, `m D < K`. -/
lemma ratio_mono {K m d D : ℝ} (hm : 0 ≤ m) (hd : 0 < d) (hdD : d ≤ D) (hK : m * D < K) :
    4 * (K - m * D) / D ^ 2 ≤ 4 * (K - m * d) / d ^ 2 := by
  have hD : 0 < D := lt_of_lt_of_le hd hdD
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hKpos : 0 < K := lt_of_le_of_lt (by positivity) hK
  have hmd : m * d ≤ m * D := mul_le_mul_of_nonneg_left hdD hm
  have hb : 0 ≤ K * (D + d) - m * d * D := by
    have := mul_pos hD (show 0 < K - m * d by linarith)
    have := mul_pos hKpos hd
    nlinarith
  have := mul_nonneg (sub_nonneg.mpr hdD) hb
  nlinarith [this]

/-- Sum-rate lower bound on `RBTG` from an upper bound `D` on the distortion. -/
theorem RBTG_sum_lb {r c d D B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hd : 0 < d)
    (hdD : d ≤ D) (hpos : c * r * D < c ^ 2 * (1 - r ^ 2)) (hB : 0 < B)
    (hBle : B ≤ 4 * (c ^ 2 * (1 - r ^ 2) - c * r * D) / D ^ 2) {R : ℝ × ℝ}
    (hR : R ∈ RBTG r c d) : (1 / 2) * log2 B ≤ R.1 + R.2 := by
  have hm : 0 ≤ c * r := by positivity
  have hposd : c * r * d < c ^ 2 * (1 - r ^ 2) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdD hm) hpos
  have h := RBTG_sum_ge hr0 hr1 hc hd hposd hR
  have hmono := ratio_mono hm hd hdD hpos
  have := log2_le_log2 hB (hBle.trans hmono)
  linarith

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
