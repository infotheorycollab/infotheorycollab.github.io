import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineCommutator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A positive Gaussian Schur complement at the binary face

For the symmetric endpoint law, the first weight direction vanishes at
zero output and the middle-weight direction is positive there. Thus
subtracting any multiple of the first direction leaves positive energy.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem gaussPdf_mid_le_endpoints (a v : ℝ) :
    gaussPdf v ≤ Real.exp (a ^ 2 / 2) * (gaussPdf (v + a) + gaussPdf (v - a)) := by
  have hhalf : (gaussPdf (v + a) + gaussPdf (v - a)) / 2 =
      gaussPdf v * Real.exp (-a ^ 2 / 2) * Real.cosh (a * v) := by
    unfold gaussPdf
    rw [Real.cosh_eq]
    rw [show -(v + a) ^ 2 / 2 = -v ^ 2 / 2 + -a ^ 2 / 2 + -(a * v) by ring,
      show -(v - a) ^ 2 / 2 = -v ^ 2 / 2 + -a ^ 2 / 2 + a * v by ring]
    simp only [Real.exp_add]
    ring
  have hsum : 0 ≤ gaussPdf (v + a) + gaussPdf (v - a) :=
    add_nonneg (gaussPdf_pos _).le (gaussPdf_pos _).le
  calc
    gaussPdf v ≤ gaussPdf v * Real.cosh (a * v) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.one_le_cosh _) (gaussPdf_pos v).le
    _ = Real.exp (a ^ 2 / 2) * ((gaussPdf (v + a) + gaussPdf (v - a)) / 2) := by
      rw [hhalf, show -a ^ 2 / 2 = -(a ^ 2 / 2) by ring, Real.exp_neg]
      field_simp [Real.exp_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private theorem gaussianGram_energy_integrable {a : ℝ} (c₁ c₂ : ℝ) :
    let S := fun y => gaussPdf (y + a) + gaussPdf (y - a)
    let d₁ := fun y => gaussPdf (y - a) - gaussPdf (y + a)
    let d₂ := fun y => gaussPdf y - gaussPdf (y + a)
    Integrable (fun y => (c₁ * d₁ y + c₂ * d₂ y) ^ 2 / (S y / 2)) volume := by
  intro S d₁ d₂
  let M := Real.exp (a ^ 2 / 2)
  let C := |c₁| + |c₂| * M
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hS (y : ℝ) : 0 < S y := add_pos (gaussPdf_pos _) (gaussPdf_pos _)
  have hD₁ (y : ℝ) : |d₁ y| ≤ S y := by
    apply abs_le.mpr
    dsimp [S, d₁]
    constructor <;> linarith [gaussPdf_pos (y + a), gaussPdf_pos (y - a)]
  have hD₂ (y : ℝ) : |d₂ y| ≤ M * S y := by
    have hm := gaussPdf_mid_le_endpoints a y
    have hl : gaussPdf (y + a) ≤ M * S y := calc
      _ ≤ S y := le_add_of_nonneg_right (gaussPdf_pos _).le
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hM (hS y).le
    apply abs_le.mpr
    dsimp [d₂]
    exact ⟨by linarith [hl, gaussPdf_pos y], by linarith [hm, gaussPdf_pos (y + a)]⟩
  have hdir (y : ℝ) : |c₁ * d₁ y + c₂ * d₂ y| ≤ C * S y := by
    calc
      _ ≤ |c₁ * d₁ y| + |c₂ * d₂ y| := abs_add_le _ _
      _ ≤ |c₁| * S y + |c₂| * (M * S y) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hD₁ y) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hD₂ y) (abs_nonneg _))
      _ = _ := by unfold C; ring
  have hplus : Integrable (fun y => gaussPdf (y + a)) volume := by
    simpa only [sub_neg_eq_add] using integrable_gaussPdf_shift (-a)
  have hS_int : Integrable S volume := hplus.add (integrable_gaussPdf_shift a)
  have hpos (y : ℝ) : 0 < S y / 2 := half_pos (hS y)
  have hfcont : Continuous (fun y => (c₁ * d₁ y + c₂ * d₂ y) ^ 2 / (S y / 2)) := by
    apply Continuous.div₀
    · simp only [d₁, d₂, gaussPdf]
      fun_prop
    · simp only [S, gaussPdf]
      fun_prop
    · exact fun y => (hpos y).ne'
  refine (hS_int.const_mul (2 * C ^ 2)).mono' hfcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hpos y).le)]
  apply (div_le_iff₀ (hpos y)).2
  calc
    _ = |c₁ * d₁ y + c₂ * d₂ y| ^ 2 := (sq_abs _).symm
    _ ≤ (C * S y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hdir y) 2
    _ = _ := by ring

/-- Positivity and finiteness of the limiting Gaussian Gram Schur
complement, in the actual output density convention. -/
theorem gaussian_binary_gram_schur_pos {a : ℝ} (ha : 0 < a) :
    let Q := fun y => (gaussPdf (y + a) + gaussPdf (y - a)) / 2
    let d₁ := fun y => gaussPdf (y - a) - gaussPdf (y + a)
    let d₂ := fun y => gaussPdf y - gaussPdf (y + a)
    let G₁₁ := ∫ y : ℝ, d₁ y ^ 2 / Q y
    let G₁₂ := ∫ y : ℝ, d₁ y * d₂ y / Q y
    let G₂₂ := ∫ y : ℝ, d₂ y ^ 2 / Q y
    0 < G₁₁ ∧ 0 < G₂₂ - G₁₂ ^ 2 / G₁₁ := by
  intro Q d₁ d₂ G₁₁ G₁₂ G₂₂
  let e (c₁ c₂ : ℝ) (y : ℝ) := (c₁ * d₁ y + c₂ * d₂ y) ^ 2 / Q y
  have hQ (y : ℝ) : 0 < Q y := half_pos (add_pos (gaussPdf_pos _) (gaussPdf_pos _))
  have he_int (c₁ c₂ : ℝ) : Integrable (e c₁ c₂) volume := gaussianGram_energy_integrable c₁ c₂
  have hpos (c₁ c₂ x : ℝ) (hx : c₁ * d₁ x + c₂ * d₂ x ≠ 0) :
      0 < ∫ y, e c₁ c₂ y := by
    have hcont : Continuous (e c₁ c₂) := by
      unfold e
      apply Continuous.div₀
      · simp only [d₁, d₂, gaussPdf]
        fun_prop
      · simp only [Q, gaussPdf]
        fun_prop
      · exact fun y => (hQ y).ne'
    have he₀ : 0 ≤ e c₁ c₂ := fun y => div_nonneg (sq_nonneg _) (hQ y).le
    have he₁ : 0 < e c₁ c₂ x := div_pos (sq_pos_of_ne_zero hx) (hQ x)
    exact integral_pos_of_integrable_nonneg_ne_zero hcont (he_int c₁ c₂) he₀ he₁.ne'
  have hgauss_strict {a : ℝ} (ha : 0 < a) : gaussPdf a < gaussPdf 0 := by
    unfold gaussPdf
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact Real.exp_lt_exp.mpr (by nlinarith [sq_pos_of_pos ha])
  have hd₁a : 0 < d₁ a := by
    dsimp [d₁]
    rw [sub_self]
    exact sub_pos.mpr (hgauss_strict (by linarith))
  have hd₁zero : d₁ 0 = 0 := by simp [d₁, gaussPdf]
  have hd₂zero : 0 < d₂ 0 := by dsimp [d₂]; rw [zero_add]; exact sub_pos.mpr (hgauss_strict ha)
  have h₁₁ : 0 < G₁₁ := by
    have h := hpos 1 0 a (by simpa using hd₁a.ne')
    simpa [G₁₁, e] using h
  let f₁₁ := fun y => d₁ y ^ 2 / Q y
  let f₁₂ := fun y => d₁ y * d₂ y / Q y
  let f₂₂ := fun y => d₂ y ^ 2 / Q y
  have hI₁₁ : Integrable f₁₁ volume := by simpa [f₁₁, e] using he_int 1 0
  have hI₂₂ : Integrable f₂₂ volume := by simpa [f₂₂, e] using he_int 0 1
  have hI₁₂ : Integrable f₁₂ volume := by
    refine (((he_int 1 1).sub hI₁₁).sub hI₂₂).const_mul (1 / 2 : ℝ) |>.congr ?_
    exact Eventually.of_forall fun y => by dsimp [e, f₁₁, f₁₂, f₂₂]; ring
  let r := -G₁₂ / G₁₁
  have hw := hpos r 1 0 (by simpa [hd₁zero] using hd₂zero.ne')
  let g₁ := fun y => r ^ 2 * f₁₁ y
  let g₂ := fun y => 2 * r * f₁₂ y
  have hg₁ : Integrable g₁ volume := hI₁₁.const_mul _
  have hg₂ : Integrable g₂ volume := hI₁₂.const_mul _
  have hes : e r 1 = g₁ + g₂ + f₂₂ := by
    funext y
    dsimp [e, g₁, g₂, f₁₁, f₁₂, f₂₂]
    ring
  have hsplit : (∫ y, e r 1 y) = (∫ y, g₁ y) + (∫ y, g₂ y) + ∫ y, f₂₂ y := by
    calc
      _ = ∫ y, (g₁ + g₂) y + f₂₂ y := congrArg (fun f : ℝ → ℝ => ∫ y, f y) hes
      _ = (∫ y, (g₁ + g₂) y) + ∫ y, f₂₂ y := integral_add (hg₁.add hg₂) hI₂₂
      _ = _ := by rw [show (∫ y, (g₁ + g₂) y) = (∫ y, g₁ y) + ∫ y, g₂ y from integral_add hg₁ hg₂]
  rw [hsplit] at hw
  rw [show (∫ y, g₁ y) = r ^ 2 * G₁₁ from integral_const_mul _ _,
    show (∫ y, g₂ y) = 2 * r * G₁₂ from integral_const_mul _ _] at hw
  change 0 < r ^ 2 * G₁₁ + 2 * r * G₁₂ + G₂₂ at hw
  refine ⟨h₁₁, ?_⟩
  convert hw using 1
  unfold r
  field_simp [h₁₁.ne']
  ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.gaussian_binary_gram_schur_pos
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
