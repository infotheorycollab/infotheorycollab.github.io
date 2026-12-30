import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-! # Scalar trigonometric and algebraic facts used in the sign analysis -/

open Real Set

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- `cos x ≤ exp(-x²/2)` for `|x| ≤ π/2`. -/
theorem cos_le_exp_neg_sq {x : ℝ} (hx : |x| ≤ π / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun t => Real.cos t * Real.exp (t ^ 2 / 2)
  have hderiv : ∀ t, HasDerivAt f (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun t => Real.exp (t ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).exp
      convert this using 1; push_cast; ring
    convert h1.mul h2 using 1; ring
  have hanti : AntitoneOn f (Icc 0 (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
    · exact (Continuous.continuousOn (by fun_prop))
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hc : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have htan := Real.le_tan ht.1.le ht.2
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at htan
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hax : |x| ∈ Icc 0 (π / 2) := ⟨abs_nonneg x, hx⟩
  have h0 : (0:ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have key := hanti h0 hax (abs_nonneg x)
  simp only [f, Real.cos_abs, sq_abs, Real.cos_zero, one_mul] at key
  norm_num at key
  have he := Real.exp_pos (x ^ 2 / 2)
  calc Real.cos x = Real.cos x * Real.exp (x ^ 2 / 2) / Real.exp (x ^ 2 / 2) := by field_simp
    _ ≤ 1 / Real.exp (x ^ 2 / 2) := by gcongr
    _ = Real.exp (-(x ^ 2 / 2)) := by rw [Real.exp_neg, one_div]

theorem abs_cos_le_exp_neg_sq {x : ℝ} (hx : |x| ≤ π / 2) :
    |Real.cos x| ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hc : 0 ≤ Real.cos x := by
    rw [← Real.cos_abs]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg x, Real.pi_pos], hx⟩
  rw [abs_of_nonneg hc]; exact cos_le_exp_neg_sq hx

/-- `|cos(π w / 2)| ≤ exp(-π² w²/8)` for `|w| ≤ 1`. -/
theorem abs_cos_half_le {w : ℝ} (hw : |w| ≤ 1) :
    |Real.cos (π * w / 2)| ≤ Real.exp (-(π ^ 2 * w ^ 2 / 8)) := by
  have h : |π * w / 2| ≤ π / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    have := mul_le_mul_of_nonneg_left hw Real.pi_pos.le
    linarith
  have := abs_cos_le_exp_neg_sq h
  rwa [show (π * w / 2) ^ 2 / 2 = π ^ 2 * w ^ 2 / 8 by ring] at this

/-- `|cos(π w)| ≤ exp(-π² w²/2)` for `|w| ≤ 1/2`. -/
theorem abs_cos_full_le {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.cos (π * w)| ≤ Real.exp (-(π ^ 2 * w ^ 2 / 2)) := by
  have h : |π * w| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hw Real.pi_pos.le
    linarith
  have := abs_cos_le_exp_neg_sq h
  rwa [show (π * w) ^ 2 / 2 = π ^ 2 * w ^ 2 / 2 by ring] at this

/-- `cos(π w/2) ≥ 0` for `|w| ≤ 1`. -/
theorem cos_half_nonneg {w : ℝ} (hw : |w| ≤ 1) : 0 ≤ Real.cos (π * w / 2) := by
  apply Real.cos_nonneg_of_mem_Icc
  have := abs_le.mp hw
  constructor <;> nlinarith [Real.pi_pos]

/-- `cos(π w/2) < 0` for `1 < |w| < 3`. -/
theorem cos_half_neg {w : ℝ} (h1 : 1 < |w|) (h3 : |w| < 3) : Real.cos (π * w / 2) < 0 := by
  rw [← Real.cos_abs, show |π * w / 2| = π * |w| / 2 by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]]
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- For `1 ≤ |w| ≤ α ≤ 2`: `|cos(π w/2)| ≤ sin(π(α-1)/2)`. -/
theorem abs_cos_half_le_sin {w α : ℝ} (h1 : 1 ≤ |w|) (hα : |w| ≤ α) (h2 : α ≤ 2) :
    |Real.cos (π * w / 2)| ≤ Real.sin (π * (α - 1) / 2) := by
  rw [← Real.cos_abs, show |π * w / 2| = π * |w| / 2 by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]]
  have e : Real.cos (π * |w| / 2) = - Real.sin (π * (|w| - 1) / 2) := by
    rw [show π * |w| / 2 = π * (|w| - 1) / 2 + π / 2 by ring, Real.cos_add_pi_div_two]
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ Real.sin (π * (|w| - 1) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  rw [e, abs_neg, abs_of_nonneg hs0]
  apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith

/-- `cos²(πw/2) = (1 + cos(πw))/2`. -/
theorem cos_half_sq (w : ℝ) : Real.cos (π * w / 2) ^ 2 = (1 + Real.cos (π * w)) / 2 := by
  rw [Real.cos_sq]; ring_nf

/-- Three-term AM–GM in the form `(1-q₁)(1-q₂)(1-q₃) ≤ (1-G)³` with
`G = (q₁q₂q₃)^{1/3}`, and `q₁q₂q₃ = G³`. -/
theorem amgm_three {q₁ q₂ q₃ : ℝ} (h1 : 0 ≤ q₁) (h2 : 0 ≤ q₂) (h3 : 0 ≤ q₃)
    (h1' : q₁ ≤ 1) (h2' : q₂ ≤ 1) (h3' : q₃ ≤ 1) :
    ∃ G : ℝ, 0 ≤ G ∧ G ≤ 1 ∧ q₁ * q₂ * q₃ = G ^ 3 ∧
      (1 - q₁) * (1 - q₂) * (1 - q₃) ≤ (1 - G) ^ 3 := by
  set G := (q₁ * q₂ * q₃) ^ ((1:ℝ)/3) with hG
  set H := ((1 - q₁) * (1 - q₂) * (1 - q₃)) ^ ((1:ℝ)/3) with hH
  have hp : 0 ≤ q₁ * q₂ * q₃ := by positivity
  have hp' : 0 ≤ (1 - q₁) * (1 - q₂) * (1 - q₃) := by
    have := sub_nonneg.mpr h1'; have := sub_nonneg.mpr h2'; have := sub_nonneg.mpr h3'
    positivity
  have hG3 : G ^ 3 = q₁ * q₂ * q₃ := by
    rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hp]; norm_num
  have hH3 : H ^ 3 = (1 - q₁) * (1 - q₂) * (1 - q₃) := by
    rw [hH, ← Real.rpow_natCast, ← Real.rpow_mul hp']; norm_num
  have hG0 : 0 ≤ G := Real.rpow_nonneg hp _
  have hH0 : 0 ≤ H := Real.rpow_nonneg hp' _
  have amg := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (p₁ := q₁) (p₂ := q₂) (p₃ := q₃) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    (by norm_num)
  have amh := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (p₁ := 1 - q₁) (p₂ := 1 - q₂) (p₃ := 1 - q₃) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by norm_num)
  rw [← Real.mul_rpow h1 h2, ← Real.mul_rpow (by positivity) h3] at amg
  rw [← Real.mul_rpow (by linarith) (by linarith),
    ← Real.mul_rpow (by nlinarith) (by linarith)] at amh
  rw [← hG] at amg
  rw [← hH] at amh
  have hsum : G + H ≤ 1 := by linarith
  refine ⟨G, hG0, by linarith, hG3.symm, ?_⟩
  rw [← hH3]
  exact pow_le_pow_left₀ hH0 (by linarith) 3

/-- The scalar minimization behind the `r ≥ 3` case:
`1 - G³ - 12 min(P̂, √(((1-G)/2)³)) ≥ min(1 - q₀³ - 12 P̂, 0)` whenever
`((1-q₀)/2)³ ≤ P̂²`. -/
theorem g_lower {G q₀ P : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1)
    (hP : 0 ≤ P) (hcert : ((1 - q₀) / 2) ^ 3 ≤ P ^ 2) :
    min (1 - q₀ ^ 3 - 12 * P) 0 ≤
      1 - G ^ 3 - 12 * min P (Real.sqrt (((1 - G) / 2) ^ 3)) := by
  have hsq0 : Real.sqrt (((1 - q₀) / 2) ^ 3) ≤ P := by
    rw [Real.sqrt_le_left hP]; exact hcert
  -- φ(q) = 1 + q + q² - 12 √((1-q)/8), and 1 - q³ - 12 √(((1-q)/2)³) = (1-q) φ(q)
  have hfac : ∀ q, 0 ≤ q → q ≤ 1 → 1 - q ^ 3 - 12 * Real.sqrt (((1 - q) / 2) ^ 3) =
      (1 - q) * (1 + q + q ^ 2 - 12 * Real.sqrt ((1 - q) / 8)) := by
    intro q _ hq1
    have : Real.sqrt (((1 - q) / 2) ^ 3) = (1 - q) * Real.sqrt ((1 - q) / 8) := by
      rw [show ((1 - q) / 2) ^ 3 = (1 - q) ^ 2 * ((1 - q) / 8) by ring,
        Real.sqrt_mul (by nlinarith), Real.sqrt_sq (by linarith)]
    rw [this]; ring
  rcases le_total G q₀ with hGq | hGq
  · have : 1 - q₀ ^ 3 - 12 * P ≤ 1 - G ^ 3 - 12 * min P (Real.sqrt (((1 - G) / 2) ^ 3)) := by
      have := min_le_left P (Real.sqrt (((1 - G) / 2) ^ 3))
      have : G ^ 3 ≤ q₀ ^ 3 := pow_le_pow_left₀ hG0 hGq 3
      linarith
    exact (min_le_left _ _).trans this
  · have hmono : Real.sqrt (((1 - G) / 2) ^ 3) ≤ Real.sqrt (((1 - q₀) / 2) ^ 3) := by
      apply Real.sqrt_le_sqrt
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    have hmin : min P (Real.sqrt (((1 - G) / 2) ^ 3)) = Real.sqrt (((1 - G) / 2) ^ 3) :=
      min_eq_right (hmono.trans hsq0)
    rw [hmin, hfac G hG0 hG1]
    set φG := 1 + G + G ^ 2 - 12 * Real.sqrt ((1 - G) / 8)
    set φq := 1 + q₀ + q₀ ^ 2 - 12 * Real.sqrt ((1 - q₀) / 8)
    have hφ : φq ≤ φG := by
      have : Real.sqrt ((1 - G) / 8) ≤ Real.sqrt ((1 - q₀) / 8) :=
        Real.sqrt_le_sqrt (by linarith)
      nlinarith
    rcases le_total 0 φG with hpos | hneg
    · exact (min_le_right _ _).trans (mul_nonneg (by linarith) hpos)
    · have h1 : (1 - q₀) * φq ≤ (1 - G) * φG := by nlinarith
      have h2 : 1 - q₀ ^ 3 - 12 * P ≤ (1 - q₀) * φq := by
        rw [← hfac q₀ hq0 hq1]; linarith
      exact (min_le_left _ _).trans (h2.trans h1)

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
