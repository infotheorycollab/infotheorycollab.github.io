import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemmas 1 and 2: Elementary Geometric Tools and Fixed-Dimensional Spherical Shortening

Proves completely from scratch (zero external hypotheses):
- **Lemma 1(1)** (`lemma1_gaussian_tail`):
  `e^{-3/2} / (√(2π)(1 + t)) · e^{-t²/2} ≤ Q(t) ≤ e^{-t²/2}` for all `t ≥ 0`.
- **Lemma 1(2)** (`lemma1_spherical_cap`):
  `e^{-3} / (2n) · (1 - t²)^{(n-1)/2} ≤ σ_n(arccos t) ≤ (1/t) · (1 - t²)^{(n-1)/2}`
  for all `n ≥ 6` and `t ∈ (0, 1)`.
- **Lemma 1(3)** (`lemma1_two_cap_lens_empty`, `lemma1_two_cap_lens_subset`,
  `onUnitSphere_eq_of_innerProd_ge_one`):
  Exact geometric reduction of the two-cap intersection `{ω ∈ S^{n-1} | ⟨ω, u₁⟩ ≥ t, ⟨ω, u₂⟩ ≥ t}`
  to a single cap of threshold `t / cos(ψ/2)` (empty if `t > cos(ψ/2)`, singleton if `t = cos(ψ/2)`).
- **Lemma 1(4)** (`lemma1_rankin_2m`):
  Rankin's `2m` bound: any finite subset of `S^{m-1}` with all pairwise inner products `≤ 0`
  has cardinality at most `2m`.
- **Lemma 2** (`lemma2_spherical_shortening`):
  Fixed-dimensional spherical coordinate shortening with `k = ⌈(ln 8)/R⌉` and `n ≥ 2k + 2`,
  giving both the squared-distance inequality (eq. `eq:shortening-dist`) and the pair-energy
  inequality (eq. `eq:shortening-energy`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-! ### Lemma 1(1): Standard Normal Upper-Tail Bounds -/

/-- `Q_tail t` expressed as an explicit Lebesgue integral of `gaussianPDFReal 0 1`. -/
lemma Q_tail_eq_integral (t : ℝ) :
    Q_tail t = ∫ u in Set.Ici t, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) := by
  unfold Q_tail
  rw [measureReal_def, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
  rw [withDensity_apply _ measurableSet_Ici]
  have hpdf : ∀ u : ℝ, gaussianPDF 0 1 u =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2)) := by
    intro u
    rw [gaussianPDF, gaussianPDFReal]
    simp [sub_zero, NNReal.coe_one, mul_one, div_eq_mul_inv, mul_comm]
  simp_rw [hpdf]
  have hint : IntegrableOn (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2))
      (Set.Ici t) volume := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    have heq : (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2)) =
        (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * u ^ 2)) := by
      ext u; congr 2; ring
    rw [heq]
    exact h.integrableOn
  rw [← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun u => by positivity)) hint.aestronglyMeasurable]

/-- Helper: `∫ u in Ici 0, exp(-u²/2) = √(π/2)`. -/
lemma integral_Ici_zero_exp_neg_sq_div_two :
    ∫ u in Set.Ici (0 : ℝ), Real.exp (-(u ^ 2) / 2) = Real.sqrt (Real.pi / 2) := by
  have hIoi : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
      Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2 :=
    integral_gaussian_Ioi (1 / 2 : ℝ)
  have hcongr : ∫ u in Set.Ici (0 : ℝ), Real.exp (-(u ^ 2) / 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    congr 1; ring
  rw [hcongr, hIoi, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (2 * Real.pi) / Real.sqrt 4 := by rw [← h2]
    _ = Real.sqrt (2 * Real.pi / 4) := (Real.sqrt_div (by positivity) 4).symm
    _ = Real.sqrt (Real.pi / 2) := by congr 1; ring

/-- **Lemma 1(1) (Gaussian tail bounds):** For all `t ≥ 0`,
    `e^{-3/2} / (√(2π)(1 + t)) · e^{-t²/2} ≤ Q(t) ≤ e^{-t²/2}`. -/
theorem lemma1_gaussian_tail {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-3 / 2) / (Real.sqrt (2 * Real.pi) * (1 + t)) * Real.exp (-(t ^ 2) / 2) ≤ Q_tail t ∧
    Q_tail t ≤ Real.exp (-(t ^ 2) / 2) := by
  rw [Q_tail_eq_integral]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hint_full : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) volume := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    convert h using 1; ext u; congr 1; ring
  constructor
  · set δ := (1 + t)⁻¹ with hδ
    have hδpos : 0 < δ := inv_pos.mpr (by linarith)
    have hsub : Set.Icc t (t + δ) ⊆ Set.Ici t := fun u hu => hu.1
    have hmono : ∫ u in Set.Icc t (t + δ), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) ≤
        ∫ u in Set.Ici t, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) :=
      setIntegral_mono_set (hint_full.const_mul _).integrableOn
        (Filter.Eventually.of_forall (fun u => by positivity)) (ae_of_all _ hsub)
    have hlow : ∀ u ∈ Set.Icc t (t + δ),
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2 - 3 / 2) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) := by
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hsq : u ^ 2 ≤ (t + δ) ^ 2 := by nlinarith [hu.1, hu.2]
      have h2tδ : 2 * t * δ ≤ 2 := by
        rw [hδ, mul_inv_le_iff₀ (by linarith : (0 : ℝ) < 1 + t)]
        linarith
      have hδ2 : δ ^ 2 ≤ 1 := by
        have h1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        nlinarith
      linarith [show (t + δ) ^ 2 = t ^ 2 + 2 * t * δ + δ ^ 2 by ring]
    have hconst_int : ∫ _u in Set.Icc t (t + δ),
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2 - 3 / 2) =
        δ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2 - 3 / 2)) := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ t + δ - t), smul_eq_mul]
      ring
    have hstep : δ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2 - 3 / 2)) ≤
        ∫ u in Set.Icc t (t + δ), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) := by
      rw [← hconst_int]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint_full.const_mul _).integrableOn measurableSet_Icc hlow
    have hlhs : Real.exp (-3 / 2) / (Real.sqrt (2 * Real.pi) * (1 + t)) * Real.exp (-(t ^ 2) / 2) =
        δ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2 - 3 / 2)) := by
      rw [hδ, show -(t ^ 2) / 2 - 3 / 2 = -(t ^ 2) / 2 + (-3 / 2) by ring, Real.exp_add]
      field_simp
    rw [hlhs]
    exact hstep.trans hmono
  · rw [MeasureTheory.integral_const_mul]
    have hshift : ∫ u in Set.Ici t, Real.exp (-(u ^ 2) / 2) =
        ∫ s in Set.Ici (0 : ℝ), Real.exp (-((s + t) ^ 2) / 2) := by
      have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun u : ℝ => Set.indicator (Set.Ici t) (fun v => Real.exp (-(v ^ 2) / 2)) u) t
      rw [MeasureTheory.integral_indicator measurableSet_Ici] at h1
      rw [← h1, ← MeasureTheory.integral_indicator measurableSet_Ici]
      congr 1; ext s
      by_cases hs : 0 ≤ s
      · simp [Set.indicator, hs, show t ≤ s + t by linarith]
      · simp [Set.indicator, hs, show ¬ t ≤ s + t by linarith]
    rw [hshift]
    have hle : ∫ s in Set.Ici (0 : ℝ), Real.exp (-((s + t) ^ 2) / 2) ≤
        ∫ s in Set.Ici (0 : ℝ), Real.exp (-(t ^ 2) / 2) * Real.exp (-(s ^ 2) / 2) := by
      have hint_s : Integrable (fun s : ℝ => Real.exp (-((s + t) ^ 2) / 2)) volume :=
        hint_full.comp_add_right t
      refine setIntegral_mono_on hint_s.integrableOn
        (hint_full.const_mul _).integrableOn measurableSet_Ici (fun s hs => ?_)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs0 : 0 ≤ s := hs
      nlinarith
    rw [MeasureTheory.integral_const_mul, integral_Ici_zero_exp_neg_sq_div_two] at hle
    have hcoeff : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / 2) = 1 / 2 := by
      have h1 : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
        calc Real.sqrt (2 * Real.pi)
            = Real.sqrt (2 ^ 2 * (Real.pi / 2)) := by congr 1; ring
          _ = Real.sqrt (2 ^ 2) * Real.sqrt (Real.pi / 2) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (Real.pi / 2) := by rw [Real.sqrt_sq (by norm_num)]
      rw [h1]
      have hsp : Real.sqrt (Real.pi / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsp]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * ∫ s in Set.Ici (0 : ℝ), Real.exp (-((s + t) ^ 2) / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(t ^ 2) / 2) * Real.sqrt (Real.pi / 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / 2)) * Real.exp (-(t ^ 2) / 2) := by ring
      _ = (1 / 2) * Real.exp (-(t ^ 2) / 2) := by rw [hcoeff]
      _ ≤ Real.exp (-(t ^ 2) / 2) := by linarith [Real.exp_pos (-(t ^ 2) / 2)]

/-! ### Lemma 1(2): Spherical Cap Measure Bounds -/

/-- The Beta normalization integral `∫_{-1}^1 (1 - u²)^{(n-3)/2} du` is strictly positive
    and at most `2` for `n ≥ 3`. -/
lemma beta_integral_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 < ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) ∧
    ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) ≤ 2 := by
  have hexp : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcont : ContinuousOn (fun u : ℝ => (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc (-1) 1) :=
    ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
      (fun _ _ => Or.inr hexp)
  have hint : IntegrableOn (fun u : ℝ => (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc (-1) 1) volume :=
    hcont.integrableOn_Icc
  constructor
  · have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (-1) 1 :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlow : (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (((n : ℝ) - 3) / 2) ≤
        ∫ u in Set.Icc (0 : ℝ) (1 / 2), (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      have hc : ∫ _u in Set.Icc (0 : ℝ) (1 / 2), (3 / 4 : ℝ) ^ (((n : ℝ) - 3) / 2) =
          (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (((n : ℝ) - 3) / 2) := by
        rw [setIntegral_const, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
        ring
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint.mono_set hsub) measurableSet_Icc (fun u hu => ?_)
      exact Real.rpow_le_rpow (by norm_num) (by nlinarith [hu.1, hu.2]) hexp
    have hmono' : ∫ u in Set.Icc (0 : ℝ) (1 / 2), (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
        ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      refine setIntegral_mono_set hint ?_ (ae_of_all _ hsub)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
    have hpos : 0 < (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (((n : ℝ) - 3) / 2) := by positivity
    linarith
  · have h1 : ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
        ∫ _u in Set.Icc (-1 : ℝ) 1, (1 : ℝ) := by
      refine setIntegral_mono_on hint (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc (fun u hu => ?_)
      exact Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) hexp
    rw [setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at h1
    linarith

/-- Lower bound `(n - 1) · ∫_{-1}^1 (1 - u²)^{(n-3)/2} du ≥ 1` for `n ≥ 6`. -/
lemma beta_integral_mul_ge_one {n : ℕ} (hn : 6 ≤ n) :
    1 ≤ ((n : ℝ) - 1) * ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : 0 ≤ ((n : ℝ) - 3) / 2 := by linarith
  have hcont : ContinuousOn (fun u : ℝ => (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc (-1) 1) :=
    ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
      (fun _ _ => Or.inr hexp)
  have hint : IntegrableOn (fun u : ℝ => (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc (-1) 1) volume :=
    hcont.integrableOn_Icc
  set r := (Real.sqrt (n : ℝ))⁻¹ with hr
  have hrpos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hrle1 : r ≤ 1 := by
    rw [hr]; exact inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith)
  have hsub : Set.Icc (-r) r ⊆ Set.Icc (-1) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmono : ∫ u in Set.Icc (-r) r, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
      ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    refine setIntegral_mono_set hint ?_ (ae_of_all _ hsub)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  have h1r : Real.exp (-1) ≤ (1 - (n : ℝ)⁻¹) ^ (((n : ℝ) - 3) / 2) := by
    have hpos : 0 < 1 - (n : ℝ)⁻¹ := by
      have : (n : ℝ)⁻¹ ≤ 1 / 6 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      linarith
    rw [Real.rpow_def_of_pos hpos]
    apply Real.exp_le_exp.mpr
    have hlog : -2 * (n : ℝ)⁻¹ ≤ Real.log (1 - (n : ℝ)⁻¹) := by
      have hx : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      have h1 : Real.log ((1 - (n : ℝ)⁻¹)⁻¹) ≤ (1 - (n : ℝ)⁻¹)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      have h2 : (1 - (n : ℝ)⁻¹)⁻¹ - 1 ≤ 2 * (n : ℝ)⁻¹ := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
        have hn_inv : 0 ≤ (n : ℝ)⁻¹ := by positivity
        nlinarith
      linarith
    have hmul : -2 * (n : ℝ)⁻¹ * (((n : ℝ) - 3) / 2) ≤
        Real.log (1 - (n : ℝ)⁻¹) * (((n : ℝ) - 3) / 2) :=
      mul_le_mul_of_nonneg_right hlog hexp
    have hsimp : -2 * (n : ℝ)⁻¹ * (((n : ℝ) - 3) / 2) = -(1 - 3 * (n : ℝ)⁻¹) := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0]
    have h3pos : 0 ≤ 3 * (n : ℝ)⁻¹ := by positivity
    rw [hsimp] at hmul
    linarith
  have hlow : 2 * r * Real.exp (-1) ≤ ∫ u in Set.Icc (-r) r, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    have hc : ∫ _u in Set.Icc (-r) r, Real.exp (-1) = 2 * r * Real.exp (-1) := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [← hc]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Icc (fun u hu => ?_)
    have hu2 : u ^ 2 ≤ (n : ℝ)⁻¹ := by
      have : u ^ 2 ≤ r ^ 2 := by nlinarith [hu.1, hu.2]
      rw [hr, inv_pow, Real.sq_sqrt (by linarith)] at this
      exact this
    exact h1r.trans (Real.rpow_le_rpow (by
      have : (n : ℝ)⁻¹ ≤ 1 / 6 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      linarith) (by linarith) hexp)
  have hexp1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hsqrt : 3 * Real.sqrt (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have hsq : (3 * Real.sqrt (n : ℝ)) ^ 2 ≤ (2 * ((n : ℝ) - 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hprod : 1 ≤ ((n : ℝ) - 1) * (2 * r * Real.exp (-1)) := by
    rw [hr, Real.exp_neg]
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    have hrew : ((n : ℝ) - 1) * (2 * (Real.sqrt (n : ℝ))⁻¹ * (Real.exp 1)⁻¹) =
        (2 * ((n : ℝ) - 1)) / (Real.sqrt (n : ℝ) * Real.exp 1) := by field_simp
    rw [hrew, one_le_div (by positivity)]
    nlinarith
  calc (1 : ℝ) ≤ ((n : ℝ) - 1) * (2 * r * Real.exp (-1)) := hprod
    _ ≤ ((n : ℝ) - 1) * ∫ u in Set.Icc (-r) r, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) :=
        mul_le_mul_of_nonneg_left hlow (by linarith)
    _ ≤ ((n : ℝ) - 1) * ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) :=
        mul_le_mul_of_nonneg_left hmono (by linarith)

/-- **Lemma 1(2) (Spherical cap measure bounds):** For `n ≥ 6` and `t ∈ (0, 1)`,
    `(e⁻³ / (2n)) (1 - t²)^{(n-1)/2} ≤ σ_n(arccos t) ≤ (1/t) (1 - t²)^{(n-1)/2}`. -/
theorem lemma1_spherical_cap {n : ℕ} (hn : 6 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp (-3) / (2 * (n : ℝ)) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) ≤ sphereCapBeta n t ∧
    sphereCapBeta n t ≤ (1 / t) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) := by
  unfold sphereCapBeta
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hB := beta_integral_bounds (by omega : 3 ≤ n)
  set B := ∫ u in Set.Icc (-1 : ℝ) 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) with hBdef
  have hexp : 0 ≤ ((n : ℝ) - 3) / 2 := by linarith
  have hcont : ContinuousOn (fun u : ℝ => (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc t 1) :=
    ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
      (fun _ _ => Or.inr hexp)
  have hint : IntegrableOn (fun u : ℝ => (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) (Set.Icc t 1) volume :=
    hcont.integrableOn_Icc
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  constructor
  · set δ := (1 - t ^ 2) / (n : ℝ) with hδ
    have hδpos : 0 < δ := div_pos h1t2 (by linarith)
    have htd1 : t + δ ≤ 1 := by
      have : (1 - t ^ 2) = (1 - t) * (1 + t) := by ring
      have : δ ≤ (1 - t) * 2 / 6 := by
        rw [hδ, this, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      linarith
    have hsub : Set.Icc t (t + δ) ⊆ Set.Icc t 1 := fun u hu => ⟨hu.1, hu.2.trans htd1⟩
    have hmono : ∫ u in Set.Icc t (t + δ), (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
        ∫ u in Set.Icc t 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      refine setIntegral_mono_set hint ?_ (ae_of_all _ hsub)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
    have h3n : 0 < 1 - 3 / (n : ℝ) := by
      have : 3 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hpow3 : Real.exp (-3) ≤ (1 - 3 / (n : ℝ)) ^ (((n : ℝ) - 3) / 2) := by
      rw [Real.rpow_def_of_pos h3n]
      apply Real.exp_le_exp.mpr
      have hlog : -2 * (3 / (n : ℝ)) ≤ Real.log (1 - 3 / (n : ℝ)) := by
        have h1 : Real.log ((1 - 3 / (n : ℝ))⁻¹) ≤ (1 - 3 / (n : ℝ))⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h3n)
        rw [Real.log_inv] at h1
        have h2 : (1 - 3 / (n : ℝ))⁻¹ - 1 ≤ 2 * (3 / (n : ℝ)) := by
          rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h3n]
          have hle : 3 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hnn : 0 ≤ 3 / (n : ℝ) := by positivity
          nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_right hlog hexp
      have hsimp : -2 * (3 / (n : ℝ)) * (((n : ℝ) - 3) / 2) = -3 * (1 - 3 / (n : ℝ)) := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn0]
      have h3pos : 0 ≤ 3 / (n : ℝ) := by positivity
      rw [hsimp] at hmul
      linarith
    have hlow_pt : ∀ u ∈ Set.Icc t (t + δ),
        Real.exp (-3) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
        (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      intro u hu
      have hu2 : (1 - t ^ 2) * (1 - 3 / (n : ℝ)) ≤ 1 - u ^ 2 := by
        have h1 : u ^ 2 ≤ (t + δ) ^ 2 := by nlinarith [hu.1, hu.2]
        have h2 : 1 - (t + δ) ^ 2 = (1 - t ^ 2) * (1 - 2 * t / (n : ℝ) - (1 - t ^ 2) / (n : ℝ) ^ 2) := by
          rw [hδ]; have hn0 : (n : ℝ) ≠ 0 := by linarith
          field_simp [hn0]; ring
        have h3 : 2 * t / (n : ℝ) + (1 - t ^ 2) / (n : ℝ) ^ 2 ≤ 3 / (n : ℝ) := by
          have ha : 2 * t / (n : ℝ) ≤ 2 / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
          have hb : (1 - t ^ 2) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
          have hadd : 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
          linarith
        have h4 : (1 - t ^ 2) * (1 - 3 / (n : ℝ)) ≤ 1 - (t + δ) ^ 2 := by
          rw [h2]; nlinarith
        linarith
      calc Real.exp (-3) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
          ≤ (1 - 3 / (n : ℝ)) ^ (((n : ℝ) - 3) / 2) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
            mul_le_mul_of_nonneg_right hpow3 (Real.rpow_nonneg h1t2.le _)
        _ = ((1 - t ^ 2) * (1 - 3 / (n : ℝ))) ^ (((n : ℝ) - 3) / 2) := by
            rw [mul_comm, Real.mul_rpow h1t2.le h3n.le]
        _ ≤ (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) :=
            Real.rpow_le_rpow (mul_nonneg h1t2.le h3n.le) hu2 hexp
    have hlow_int : δ * (Real.exp (-3) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) ≤
        ∫ u in Set.Icc t (t + δ), (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      have hc : ∫ _u in Set.Icc t (t + δ), Real.exp (-3) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) =
          δ * (Real.exp (-3) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
        rw [setIntegral_const, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint.mono_set hsub) measurableSet_Icc hlow_pt
    have hrpow_add : (1 - t ^ 2) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) =
        (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - t ^ 2)]
      rw [← Real.rpow_add h1t2]; congr 1; ring
    have hnum : Real.exp (-3) / (n : ℝ) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) ≤
        ∫ u in Set.Icc t 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      have heq : Real.exp (-3) / (n : ℝ) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) =
          δ * (Real.exp (-3) * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
        rw [← hrpow_add, hδ]; ring
      rw [heq]; exact hlow_int.trans hmono
    rw [le_div_iff₀ hB.1]
    calc Real.exp (-3) / (2 * (n : ℝ)) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) * B
        ≤ Real.exp (-3) / (2 * (n : ℝ)) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) * 2 :=
          mul_le_mul_of_nonneg_left hB.2 (by positivity)
      _ = Real.exp (-3) / (n : ℝ) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) := by ring
      _ ≤ ∫ u in Set.Icc t 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := hnum
  · have hftc : ∫ u in t..1, u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
        (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / ((n : ℝ) - 1) := by
      let F : ℝ → ℝ := fun u => -((1 - u ^ 2) ^ (((n : ℝ) - 1) / 2)) / ((n : ℝ) - 1)
      have hderiv : ∀ u ∈ Set.Ioo t 1, HasDerivAt F (u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) u := by
        intro u hu
        have hu1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * u) u := by
          have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
          convert this using 1; ring
        have h2 := h1.rpow_const (p := ((n : ℝ) - 1) / 2) (Or.inl hu1.ne')
        have h3 := (h2.neg).div_const ((n : ℝ) - 1)
        convert h3 using 1
        have hexp' : ((n : ℝ) - 1) / 2 - 1 = ((n : ℝ) - 3) / 2 := by ring
        rw [hexp']
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hn1]
      have hcontF : ContinuousOn F (Set.Icc t 1) :=
        (ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
          (fun _ _ => Or.inr (by linarith))).neg.div_const _
      have hint_u : IntervalIntegrable (fun u : ℝ => u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2))
          volume t 1 := (continuousOn_id.mul hcont).intervalIntegrable_of_Icc ht1.le
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1.le hcontF
        (fun u hu => hderiv u hu) hint_u]
      simp only [F, one_pow, sub_self, Real.zero_rpow (by linarith : ((n : ℝ) - 1) / 2 ≠ 0),
        neg_zero, zero_div, zero_sub, neg_div, neg_neg]
    have hle_u : ∫ u in Set.Icc t 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) ≤
        (1 / t) * ∫ u in t..1, u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      rw [intervalIntegral.integral_of_le ht1.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on hint ?_ measurableSet_Icc (fun u hu => ?_)
      · exact ((continuousOn_id.mul hcont).integrableOn_Icc (μ := volume)).const_mul (1 / t)
      · have htu : 1 ≤ (1 / t) * u := by
          rw [one_div, inv_mul_eq_div, one_le_div ht0]; exact hu.1
        have hnn : 0 ≤ (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) :=
          Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
        have : (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) ≤ (1 / t) * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
          nlinarith
        linarith
    rw [hftc] at hle_u
    have hBmul := beta_integral_mul_ge_one hn
    rw [div_le_iff₀ hB.1]
    calc ∫ u in Set.Icc t 1, (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)
        ≤ (1 / t) * ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / ((n : ℝ) - 1)) := hle_u
      _ = (1 / t) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) * (((n : ℝ) - 1)⁻¹) := by ring
      _ ≤ (1 / t) * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) * B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)]
          linarith [hBmul]

/-! ### Lemma 1(3): Two-Cap Lens Geometric Reduction -/

/-- **Lemma 1(3) (Two-cap lens empty case):** If `t > cos(ψ/2)`, the two-cap intersection is empty. -/
theorem lemma1_two_cap_lens_empty {n : ℕ} {u₁ u₂ : Fin n → ℝ}
    (hu₁ : OnUnitSphere u₁) (hu₂ : OnUnitSphere u₂)
    {ψ t : ℝ} (hψ0 : 0 < ψ) (hψpi : ψ ≤ Real.pi)
    (hip : innerProd u₁ u₂ ≤ Real.cos ψ) (ht0 : 0 < t)
    (hgt : Real.cos (ψ / 2) < t) :
    { ω : Fin n → ℝ | OnUnitSphere ω ∧ t ≤ innerProd ω u₁ ∧ t ≤ innerProd ω u₂ } = ∅ := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hω h1 h2
  have hsum_norm : sqNorm (fun i => u₁ i + u₂ i) = 2 + 2 * innerProd u₁ u₂ := by
    have h1 : sqNorm u₁ = 1 := hu₁
    have h2 : sqNorm u₂ = 1 := hu₂
    unfold sqNorm innerProd at *
    have hpt : ∀ i : Fin n, (u₁ i + u₂ i) ^ 2 = (u₁ i ^ 2 + u₂ i ^ 2) + 2 * (u₁ i * u₂ i) :=
      fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hcos_half : 2 + 2 * Real.cos ψ = 4 * (Real.cos (ψ / 2)) ^ 2 := by
    have h := Real.cos_two_mul (ψ / 2)
    rw [show 2 * (ψ / 2) = ψ by ring] at h
    linarith
  have hnorm_le : sqNorm (fun i => u₁ i + u₂ i) ≤ 4 * (Real.cos (ψ / 2)) ^ 2 := by linarith
  have hcs : (innerProd ω (fun i => u₁ i + u₂ i)) ^ 2 ≤
      sqNorm ω * sqNorm (fun i => u₁ i + u₂ i) := by
    unfold innerProd sqNorm
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ω (fun i => u₁ i + u₂ i)
  have hip_sum : innerProd ω (fun i => u₁ i + u₂ i) = innerProd ω u₁ + innerProd ω u₂ := by
    unfold innerProd
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hcos_nn : 0 ≤ Real.cos (ψ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hω1 : sqNorm ω = 1 := hω
  rw [hip_sum, hω1, one_mul] at hcs
  nlinarith

/-- **Lemma 1(3) (Two-cap lens single-cap containment):** If `t ≤ cos(ψ/2)`, there exists
    `e ∈ S^{n-1}` such that every `ω` in the two-cap intersection satisfies `⟨ω, e⟩ ≥ t / cos(ψ/2)`. -/
theorem lemma1_two_cap_lens_subset {n : ℕ} {u₁ u₂ : Fin n → ℝ}
    (hu₁ : OnUnitSphere u₁) (hu₂ : OnUnitSphere u₂)
    {ψ t : ℝ} (hψ0 : 0 < ψ) (hψpi : ψ ≤ Real.pi)
    (hip : innerProd u₁ u₂ ≤ Real.cos ψ) (ht0 : 0 < t)
    (hle : t ≤ Real.cos (ψ / 2)) :
    ∃ e : Fin n → ℝ, OnUnitSphere e ∧
      ∀ ω : Fin n → ℝ, OnUnitSphere ω → t ≤ innerProd ω u₁ → t ≤ innerProd ω u₂ →
        t / Real.cos (ψ / 2) ≤ innerProd ω e := by
  have hcos_pos : 0 < Real.cos (ψ / 2) := lt_of_lt_of_le ht0 hle
  by_cases hzero : sqNorm (fun i => u₁ i + u₂ i) = 0
  · refine ⟨u₁, hu₁, fun ω _ h1 h2 => ?_⟩
    exfalso
    have h0 : ∀ i : Fin n, u₁ i + u₂ i = 0 := by
      intro i
      have hsq0 : (u₁ i + u₂ i) ^ 2 = 0 := by
        have hle' := Finset.single_le_sum (f := fun j => (u₁ j + u₂ j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        unfold sqNorm at hzero
        nlinarith [sq_nonneg (u₁ i + u₂ i)]
      exact sq_eq_zero_iff.mp hsq0
    have hsum : innerProd ω u₁ + innerProd ω u₂ = 0 := by
      unfold innerProd
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      calc ω i * u₁ i + ω i * u₂ i = ω i * (u₁ i + u₂ i) := by ring
        _ = 0 := by rw [h0 i, mul_zero]
    linarith
  · have hpos : 0 < sqNorm (fun i => u₁ i + u₂ i) :=
      lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hzero)
    set r := Real.sqrt (sqNorm (fun i => u₁ i + u₂ i)) with hr
    have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
    let e : Fin n → ℝ := fun i => (u₁ i + u₂ i) / r
    have he : OnUnitSphere e := by
      unfold OnUnitSphere sqNorm e
      simp_rw [div_pow, ← Finset.sum_div]
      rw [hr, Real.sq_sqrt hpos.le]
      exact div_self hpos.ne'
    refine ⟨e, he, fun ω _ h1 h2 => ?_⟩
    have hsum_norm : sqNorm (fun i => u₁ i + u₂ i) = 2 + 2 * innerProd u₁ u₂ := by
      have h1 : sqNorm u₁ = 1 := hu₁
      have h2 : sqNorm u₂ = 1 := hu₂
      unfold sqNorm innerProd at *
      have hpt : ∀ i : Fin n, (u₁ i + u₂ i) ^ 2 = (u₁ i ^ 2 + u₂ i ^ 2) + 2 * (u₁ i * u₂ i) :=
        fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hcos_half : 2 + 2 * Real.cos ψ = 4 * (Real.cos (ψ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at h
      linarith
    have hrle : r ≤ 2 * Real.cos (ψ / 2) := by
      rw [hr]
      calc Real.sqrt (sqNorm (fun i => u₁ i + u₂ i))
          ≤ Real.sqrt ((2 * Real.cos (ψ / 2)) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * Real.cos (ψ / 2) := Real.sqrt_sq (by linarith)
    have hipe : innerProd ω e = (innerProd ω u₁ + innerProd ω u₂) / r := by
      unfold innerProd e
      simp_rw [← mul_div_assoc, mul_add]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hipe, div_le_div_iff₀ hcos_pos hrpos]
    nlinarith

/-- Boundary case `t = cos(ψ/2)` of Lemma 1(3): `⟨ω, e⟩ ≥ 1` on `S^{n-1}` forces `ω = e`. -/
lemma onUnitSphere_eq_of_innerProd_ge_one {n : ℕ} {ω e : Fin n → ℝ}
    (hω : OnUnitSphere ω) (he : OnUnitSphere e) (h1 : 1 ≤ innerProd ω e) : ω = e := by
  have hd : sqDist ω e = 0 := by
    have hnn := sqDist_nonneg ω e
    have hexp := sqDist_eq_expand ω e
    have hω1 : sqNorm ω = 1 := hω
    have he1 : sqNorm e = 1 := he
    linarith
  ext i
  have hsq : (ω i - e i) ^ 2 = 0 := by
    have hle' := Finset.single_le_sum (f := fun j => (ω j - e j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    unfold sqDist at hd
    nlinarith [sq_nonneg (ω i - e i)]
  linarith [sq_eq_zero_iff.mp hsq]

/-! ### Lemma 1(4): Rankin's `2m` Bound -/

/-- **Lemma 1(4) (Rankin's `2m` bound):** For every `m ≥ 1`, any finite subset of `S^{m-1}`
    whose pairwise inner products are all nonpositive has cardinality at most `2m`. -/
theorem lemma1_rankin_2m :
    ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ) (v : Fin k → Fin m → ℝ),
      (∀ i, OnUnitSphere (v i)) →
      (∀ i j, i ≠ j → innerProd (v i) (v j) ≤ 0) →
      k ≤ 2 * m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro k v hv hip
      by_contra hgt
      push Not at hgt
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      let i2 : Fin k := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1]
      have h02 : i0 ≠ i2 := by simp [i0, i2]
      have h12 : i1 ≠ i2 := by simp [i1, i2]
      have hsq : ∀ i : Fin k, v i 0 ^ 2 = 1 := fun i => by
        have := hv i; unfold OnUnitSphere sqNorm at this; simpa using this
      have hp01 : v i0 0 * v i1 0 ≤ 0 := by simpa [innerProd] using hip i0 i1 h01
      have hp02 : v i0 0 * v i2 0 ≤ 0 := by simpa [innerProd] using hip i0 i2 h02
      have hp12 : v i1 0 * v i2 0 ≤ 0 := by simpa [innerProd] using hip i1 i2 h12
      -- Product of three ≤ 0 numbers is ≤ 0, yet (v0 v1)(v0 v2)(v1 v2) = (v0 v1 v2)² = 1
      have hprod_le : (v i0 0 * v i1 0) * (v i0 0 * v i2 0) * (v i1 0 * v i2 0) ≤ 0 := by
        have hnn : 0 ≤ (v i0 0 * v i1 0) * (v i0 0 * v i2 0) :=
          mul_nonneg_of_nonpos_of_nonpos hp01 hp02
        exact mul_nonpos_of_nonneg_of_nonpos hnn hp12
      have hprod_eq : (v i0 0 * v i1 0) * (v i0 0 * v i2 0) * (v i1 0 * v i2 0) =
          v i0 0 ^ 2 * v i1 0 ^ 2 * v i2 0 ^ 2 := by ring
      rw [hprod_eq, hsq i0, hsq i1, hsq i2] at hprod_le
      norm_num at hprod_le
    | succ m' =>
      intro k v hv hip
      by_cases hk : k ≤ 1
      · omega
      have hk0 : 0 < k := by omega
      let i0 : Fin k := ⟨0, hk0⟩
      let E := EuclideanSpace ℝ (Fin (m' + 2))
      let toE : (Fin (m' + 2) → ℝ) → E := fun x => (WithLp.equiv 2 (Fin (m' + 2) → ℝ)).symm x
      have hinnerE : ∀ x y : Fin (m' + 2) → ℝ, @inner ℝ E _ (toE x) (toE y) = innerProd x y := by
        intro x y
        change ∑ i : Fin (m' + 2), y i * x i = ∑ i : Fin (m' + 2), x i * y i
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      have hv0_ne : toE (v i0) ≠ 0 := by
        intro h0
        have := hinnerE (v i0) (v i0)
        rw [h0, inner_zero_left, innerProd_self] at this
        have h1 : sqNorm (v i0) = 1 := hv i0
        linarith
      let K : Submodule ℝ E := (Submodule.span ℝ {toE (v i0)})ᗮ
      have hfinrank : Module.finrank ℝ K = m' + 1 := by
        have htot : Module.finrank ℝ (Submodule.span ℝ {toE (v i0)}) + Module.finrank ℝ K =
            Module.finrank ℝ E :=
          Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {toE (v i0)})
        have hspan : Module.finrank ℝ (Submodule.span ℝ {toE (v i0)}) = 1 :=
          finrank_span_singleton hv0_ne
        have hE : Module.finrank ℝ E = m' + 2 := by
          change Module.finrank ℝ (EuclideanSpace ℝ (Fin (m' + 2))) = m' + 2
          rw [finrank_euclideanSpace_fin]
        omega
      let b := stdOrthonormalBasis ℝ K
      let coord : K → (Fin (m' + 1) → ℝ) := fun z j =>
        (b.repr z) ((finCongr hfinrank).symm j)
      have hcoord_ip : ∀ z₁ z₂ : K, innerProd (coord z₁) (coord z₂) = @inner ℝ E _ z₁.1 z₂.1 := by
        intro z₁ z₂
        have h1 : @inner ℝ E _ z₁.1 z₂.1 = @inner ℝ K _ z₁ z₂ := rfl
        rw [h1, ← b.repr.inner_map_map z₁ z₂]
        change ∑ j : Fin (m' + 1), (b.repr z₁) ((finCongr hfinrank).symm j) *
            (b.repr z₂) ((finCongr hfinrank).symm j) =
          ∑ i : Fin (Module.finrank ℝ K), (b.repr z₂) i * (b.repr z₁) i
        rw [Equiv.sum_comp (finCongr hfinrank).symm
          (fun i => (b.repr z₁) i * (b.repr z₂) i)]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      let others : Finset (Fin k) := Finset.univ.erase i0
      by_cases hanti : ∃ i1 ∈ others, innerProd (v i0) (v i1) = -1
      · obtain ⟨i1, hi1, hanti_eq⟩ := hanti
        let rest : Finset (Fin k) := others.erase i1
        have hrest_card : rest.card = k - 2 := by
          rw [Finset.card_erase_of_mem hi1, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hv1_eq : v i1 = fun r => -v i0 r := by
          have hd : sqDist (v i1) (fun r => -v i0 r) = 0 := by
            have hexp := sqDist_eq_expand (v i1) (fun r => -v i0 r)
            have hn1 : sqNorm (v i1) = 1 := hv i1
            have hn0 : sqNorm (fun r => -v i0 r) = 1 := by
              have := hv i0; unfold OnUnitSphere sqNorm at *; simpa using this
            have hip' : innerProd (v i1) (fun r => -v i0 r) = -innerProd (v i0) (v i1) := by
              unfold innerProd; simp [mul_neg, Finset.sum_neg_distrib, mul_comm]
            linarith
          ext r
          have hsq : (v i1 r - (-v i0 r)) ^ 2 = 0 := by
            have hle' := Finset.single_le_sum (f := fun c => (v i1 c - (-v i0 c)) ^ 2)
              (fun c _ => sq_nonneg _) (Finset.mem_univ r)
            unfold sqDist at hd
            nlinarith [sq_nonneg (v i1 r - (-v i0 r))]
          linarith [sq_eq_zero_iff.mp hsq]
        have horth : ∀ j ∈ rest, toE (v j) ∈ K := by
          intro j hj
          have hj0 : i0 ≠ j := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
          have hj1 : i1 ≠ j := (Finset.ne_of_mem_erase hj).symm
          have hle1 := hip i0 j hj0
          have hle2 := hip i1 j hj1
          have hneg : innerProd (v i1) (v j) = -innerProd (v i0) (v j) := by
            rw [hv1_eq]; unfold innerProd; simp [neg_mul, Finset.sum_neg_distrib]
          have hzero : innerProd (v i0) (v j) = 0 := by linarith
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hinnerE, innerProd_comm, hzero]
        let eRest := rest.equivFin
        let w : Fin rest.card → Fin (m' + 1) → ℝ := fun idx =>
          coord ⟨toE (v (eRest.symm idx).1), horth _ (eRest.symm idx).2⟩
        have hw_unit : ∀ idx, OnUnitSphere (w idx) := by
          intro idx
          unfold OnUnitSphere
          rw [← innerProd_self, hcoord_ip, hinnerE, innerProd_self]
          exact hv _
        have hw_ip : ∀ a b, a ≠ b → innerProd (w a) (w b) ≤ 0 := by
          intro a b hab
          rw [hcoord_ip, hinnerE]
          exact hip _ _ (fun h => hab (eRest.symm.injective (Subtype.ext h)))
        have hle := ih (by omega) rest.card w hw_unit hw_ip
        omega
      · push Not at hanti
        have hlt_neg1 : ∀ i ∈ others, -1 < innerProd (v i0) (v i) := by
          intro i hi
          have hcs : (innerProd (v i0) (v i)) ^ 2 ≤ sqNorm (v i0) * sqNorm (v i) := by
            unfold innerProd sqNorm
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v i0) (v i)
          have h1 : sqNorm (v i0) = 1 := hv i0
          have h2 : sqNorm (v i) = 1 := hv i
          rw [h1, h2, mul_one] at hcs
          have hge : -1 ≤ innerProd (v i0) (v i) := by nlinarith
          exact lt_of_le_of_ne hge (Ne.symm (hanti i hi))
        let eOth := others.equivFin
        have hoth_card : others.card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        let proj : (i : Fin others.card) → K := fun idx =>
          let vi := v (eOth.symm idx).1
          let α := innerProd (v i0) vi
          ⟨toE vi - α • toE (v i0), by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
              conj_trivial, hinnerE, hinnerE, innerProd_self, innerProd_comm]
            have h1 : sqNorm (v i0) = 1 := hv i0
            rw [h1]; ring⟩
        have hproj_norm : ∀ idx : Fin others.card,
            @inner ℝ E _ (proj idx).1 (proj idx).1 =
              1 - (innerProd (v i0) (v (eOth.symm idx).1)) ^ 2 := by
          intro idx
          simp only [proj, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            conj_trivial, hinnerE, innerProd_self]
          have h1 : sqNorm (v i0) = 1 := hv i0
          have h2 : sqNorm (v (eOth.symm idx).1) = 1 := hv (eOth.symm idx).1
          rw [h1, h2, innerProd_comm (v (eOth.symm idx).1) (v i0)]
          ring
        have hproj_pos : ∀ idx : Fin others.card,
            0 < 1 - (innerProd (v i0) (v (eOth.symm idx).1)) ^ 2 := by
          intro idx
          have hgt := hlt_neg1 _ (eOth.symm idx).2
          have hle0 := hip i0 _ (Finset.ne_of_mem_erase (eOth.symm idx).2).symm
          nlinarith
        let w : Fin others.card → Fin (m' + 1) → ℝ := fun idx =>
          let s := Real.sqrt (1 - (innerProd (v i0) (v (eOth.symm idx).1)) ^ 2)
          fun r => coord (proj idx) r / s
        have hw_unit : ∀ idx, OnUnitSphere (w idx) := by
          intro idx
          unfold OnUnitSphere sqNorm w
          simp_rw [div_pow, ← Finset.sum_div]
          have hs : (Real.sqrt (1 - (innerProd (v i0) (v (eOth.symm idx).1)) ^ 2)) ^ 2 =
              1 - (innerProd (v i0) (v (eOth.symm idx).1)) ^ 2 :=
            Real.sq_sqrt (hproj_pos idx).le
          rw [hs]
          have hnum : ∑ r : Fin (m' + 1), coord (proj idx) r ^ 2 =
              1 - (innerProd (v i0) (v (eOth.symm idx).1)) ^ 2 := by
            change sqNorm (coord (proj idx)) = _
            rw [← innerProd_self, hcoord_ip, hproj_norm]
          rw [hnum]
          exact div_self (hproj_pos idx).ne'
        have hw_ip : ∀ a b, a ≠ b → innerProd (w a) (w b) ≤ 0 := by
          intro a b hab
          set sa := Real.sqrt (1 - (innerProd (v i0) (v (eOth.symm a).1)) ^ 2)
          set sb := Real.sqrt (1 - (innerProd (v i0) (v (eOth.symm b).1)) ^ 2)
          have hsa : 0 < sa := Real.sqrt_pos.mpr (hproj_pos a)
          have hsb : 0 < sb := Real.sqrt_pos.mpr (hproj_pos b)
          have hip_w : innerProd (w a) (w b) =
              innerProd (coord (proj a)) (coord (proj b)) / (sa * sb) := by
            unfold innerProd w
            simp_rw [div_mul_div_comm, ← Finset.sum_div]; rfl
          rw [hip_w, div_nonpos_iff]
          right
          refine ⟨?_, (mul_pos hsa hsb).le⟩
          rw [hcoord_ip]
          simp only [proj, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            conj_trivial, hinnerE, innerProd_self]
          have h1 : sqNorm (v i0) = 1 := hv i0
          rw [h1, innerProd_comm (v (eOth.symm a).1) (v i0)]
          have hca : innerProd (v i0) (v (eOth.symm a).1) ≤ 0 :=
            hip i0 _ (Finset.ne_of_mem_erase (eOth.symm a).2).symm
          have hcb : innerProd (v i0) (v (eOth.symm b).1) ≤ 0 :=
            hip i0 _ (Finset.ne_of_mem_erase (eOth.symm b).2).symm
          have hab_ip : innerProd (v (eOth.symm a).1) (v (eOth.symm b).1) ≤ 0 :=
            hip _ _ (fun h => hab (eOth.symm.injective (Subtype.ext h)))
          nlinarith
        have hle := ih (by omega) others.card w hw_unit hw_ip
        omega

/-! ### Lemma 2: Fixed-Dimensional Spherical Shortening -/

/-- Helper: `d * C(d - 1, r - 1) = r * C(d, r)` for `1 ≤ r ≤ d`. -/
lemma mul_choose_pred {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    d * Nat.choose (d - 1) (r - 1) = r * Nat.choose d r := by
  have h := Nat.add_one_mul_choose_eq (d - 1) (r - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.sub_add_cancel hr] at h
  linarith

/-- Some set of `r` coordinates carries at most its proportional share
of the total squared norm of a finite collection of vectors. -/
lemma exists_coord_subset_average_energy {L d r : ℕ} (hrd : r ≤ d) (hd : 1 ≤ d)
    (z : Fin L → Fin d → ℝ) :
    ∃ S : Finset (Fin d), S.card = r ∧
      ∑ i : Fin L, ∑ c ∈ S, (z i c) ^ 2 ≤ ((∑ i, sqNorm (z i)) * (r : ℝ)) / (d : ℝ) := by
  let subsets := (Finset.univ : Finset (Fin d)).powersetCard r
  have hcard_pos : 0 < subsets.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hrd
  have hdouble : ∑ S ∈ subsets, ∑ i : Fin L, ∑ c ∈ S, (z i c) ^ 2 =
      ((Nat.choose (d - 1) (r - 1) : ℝ) * (if r = 0 then 0 else ∑ i, sqNorm (z i))) := by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [ite_true, mul_zero]
      refine Finset.sum_eq_zero (fun S hS => ?_)
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2
      subst hS0; simp
    · simp only [hr0, ite_false]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin L, ∑ S ∈ subsets, ∑ c ∈ S, (z i c) ^ 2 =
          (Nat.choose (d - 1) (r - 1) : ℝ) * sqNorm (z i) := by
        intro i
        have hswap : ∑ S ∈ subsets, ∑ c ∈ S, (z i c) ^ 2 =
            ∑ c : Fin d, ((subsets.filter (fun S => c ∈ S)).card : ℝ) * (z i c) ^ 2 := by
          calc ∑ S ∈ subsets, ∑ c ∈ S, (z i c) ^ 2
              = ∑ S ∈ subsets, ∑ c : Fin d, if c ∈ S then (z i c) ^ 2 else 0 := by
                refine Finset.sum_congr rfl (fun S _ => ?_)
                rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ = ∑ c : Fin d, ∑ S ∈ subsets, if c ∈ S then (z i c) ^ 2 else 0 := Finset.sum_comm
            _ = ∑ c : Fin d, ((subsets.filter (fun S => c ∈ S)).card : ℝ) * (z i c) ^ 2 := by
                refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [hswap]
        have hcnt : ∀ c : Fin d, (subsets.filter (fun S => c ∈ S)).card =
            Nat.choose (d - 1) (r - 1) := by
          intro c
          have hbij : (subsets.filter (fun S => c ∈ S)).card =
              ((Finset.univ.erase c).powersetCard (r - 1)).card := by
            refine Finset.card_bij (fun S _ => S.erase c) ?_ ?_ ?_
            · intro S hS
              simp only [Finset.mem_filter, subsets, Finset.mem_powersetCard] at hS
              simp only [Finset.mem_powersetCard]
              refine ⟨fun x hx => Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩, ?_⟩
              rw [Finset.card_erase_of_mem hS.2, hS.1.2]
            · intro S₁ hS₁ S₂ hS₂ heq
              have h1 := (Finset.mem_filter.mp hS₁).2
              have h2 := (Finset.mem_filter.mp hS₂).2
              rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
            · intro T hT
              simp only [Finset.mem_powersetCard] at hT
              have hcT : c ∉ T := fun hc => (Finset.mem_erase.mp (hT.1 hc)).1 rfl
              refine ⟨insert c T, ?_, Finset.erase_insert hcT⟩
              simp only [Finset.mem_filter, subsets, Finset.mem_powersetCard, Finset.mem_insert,
                true_or, and_true]
              refine ⟨Finset.subset_univ _, ?_⟩
              rw [Finset.card_insert_of_notMem hcT, hT.2]
              omega
          rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ c),
            Finset.card_univ, Fintype.card_fin]
        simp_rw [hcnt, ← Finset.mul_sum]
        rfl
      simp_rw [hinner, ← Finset.mul_sum]
  have hne : subsets.Nonempty := Finset.card_pos.mp hcard_pos
  by_contra hall
  push Not at hall
  have hgt : ∀ S ∈ subsets, ((∑ i, sqNorm (z i)) * (r : ℝ)) / (d : ℝ) < ∑ i : Fin L, ∑ c ∈ S, (z i c) ^ 2 :=
    fun S hS => hall S (Finset.mem_powersetCard.mp hS).2
  have hsum_gt := Finset.sum_lt_sum_of_nonempty hne hgt
  rw [Finset.sum_const, nsmul_eq_mul, hdouble, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hsum_gt
  by_cases hr0 : r = 0
  · subst hr0; simp at hsum_gt
  · simp only [hr0, ite_false] at hsum_gt
    have hbinomR : (d : ℝ) * (Nat.choose (d - 1) (r - 1) : ℝ) = (r : ℝ) * (Nat.choose d r : ℝ) := by
      exact_mod_cast mul_choose_pred (by omega) hrd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have heq : (Nat.choose d r : ℝ) * (((∑ i, sqNorm (z i)) * (r : ℝ)) / (d : ℝ)) =
        (Nat.choose (d - 1) (r - 1) : ℝ) * ∑ i, sqNorm (z i) := by
      rw [mul_div_assoc', div_eq_iff hdpos.ne']
      calc
        _ = ((r : ℝ) * (Nat.choose d r : ℝ)) * ∑ i, sqNorm (z i) := by ring
        _ = ((d : ℝ) * (Nat.choose (d - 1) (r - 1) : ℝ)) * ∑ i, sqNorm (z i) := by rw [hbinomR]
        _ = _ := by ring
    exact (not_lt_of_ge heq.ge) hsum_gt

/-- Unit-norm specialization used by spherical shortening. -/
lemma exists_coord_subset_small_avg {L d r : ℕ} (_hL : 1 ≤ L) (hrd : r ≤ d) (hd : 1 ≤ d)
    (z : Fin L → Fin d → ℝ) (hz : ∀ i, sqNorm (z i) = 1) :
    ∃ S : Finset (Fin d), S.card = r ∧
      ∑ i : Fin L, ∑ c ∈ S, (z i c) ^ 2 ≤ ((L : ℝ) * (r : ℝ)) / (d : ℝ) := by
  simpa only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
    exists_coord_subset_average_energy hrd hd z

/-- **Lemma 2 (Fixed-Dimensional Spherical Shortening):**
    Fix `R > 0`, `P > 0`, and `k = ⌈(ln 8)/R⌉`. For every `n ≥ 2k + 2` and every indexed
    spherical code `x̃ : Fin L → Fin (n + 1) → ℝ` on `S^n(√(nP))` with `L ≥ ⌈M_n(R)/2⌉`,
    there exists a subset `I ⊆ Fin L` of cardinality `M_{n-k}(R)` (indexed by `f : Fin M_{n-k}(R) ↪ Fin L`)
    and a spherical code `x* : Fin M_{n-k}(R) → Fin (n - k) → ℝ` on `S^{n-k-1}(√((n-k)P))`
    satisfying eqs. `eq:shortening-dist` and `eq:shortening-energy`. -/
theorem lemma2_spherical_shortening {R P : ℝ} (hR : 0 < R) (hP : 0 < P)
    {n L : ℕ} (hn : 2 * Nat.ceil (Real.log 8 / R) + 2 ≤ n)
    (hL : (Mn n R + 1) / 2 ≤ L)
    (xtilde : Fin L → Fin (n + 1) → ℝ)
    (hxtilde : ∀ i : Fin L, sqNorm (xtilde i) = (n : ℝ) * P) :
    let k := Nat.ceil (Real.log 8 / R)
    let α := (2 * ((k : ℝ) + 1)) / ((n : ℝ) + 1)
    0 < α ∧ α < 1 ∧
    ∃ (f : Fin (Mn (n - k) R) ↪ Fin L) (xstar : Fin (Mn (n - k) R) → Fin (n - k) → ℝ),
      IsSphericalCode (n - k) (Mn (n - k) R) P xstar ∧
      (∀ i j : Fin (Mn (n - k) R),
        sqDist (xtilde (f i)) (xtilde (f j)) / ((n : ℝ) * P) ≤
          sqDist (xstar i) (xstar j) / (((n - k : ℕ) : ℝ) * P) + 4 * α + α ^ 2) ∧
      (∀ i j : Fin (Mn (n - k) R),
        sqDist (xtilde (f i)) (xtilde (f j)) - sqDist (xstar i) (xstar j) ≤
          (14 * (k : ℝ) + 10) * P) ∧
      Smin (n - k) (Mn (n - k) R) P ≤ pairEnergy xstar ∧
      pairEnergy xstar ≤
        ((L : ℝ) / (Mn (n - k) R : ℝ)) * Real.exp ((14 * (k : ℝ) + 10) * P / 8) *
          pairEnergy xtilde := by
  intro k α
  have hn_pos : 1 ≤ n := by omega
  have hnk_ge2 : 2 ≤ n - k := by omega
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    rw [show α = (2 * ((k : ℝ) + 1)) / ((n : ℝ) + 1) from rfl, div_lt_one (by positivity)]
    have : (2 * k + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨hα0, hα1, ?_⟩
  have hnP_pos : 0 < (n : ℝ) * P := by positivity
  have hL_pos : 1 ≤ L := by
    have hMn1 : 1 ≤ Mn n R := by
      unfold Mn
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
    omega
  set rad := Real.sqrt ((n : ℝ) * P) with hrad
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr hnP_pos
  let z : Fin L → Fin (n + 1) → ℝ := fun i c => xtilde i c / rad
  have hz : ∀ i : Fin L, sqNorm (z i) = 1 := by
    intro i
    unfold sqNorm z
    simp_rw [div_pow, ← Finset.sum_div]
    rw [hrad, Real.sq_sqrt hnP_pos.le]
    exact (div_eq_one_iff_eq hnP_pos.ne').mpr (hxtilde i)
  obtain ⟨S, hScard, hSavg⟩ := exists_coord_subset_small_avg hL_pos (by omega : k + 1 ≤ n + 1)
    (by omega : 1 ≤ n + 1) z hz
  let I₀ : Finset (Fin L) := Finset.univ.filter (fun i => ∑ c ∈ S, (z i c) ^ 2 ≤ α)
  have hI₀_card : L ≤ 2 * I₀.card := by
    let Ic := Finset.univ.filter (fun i => ¬ ∑ c ∈ S, (z i c) ^ 2 ≤ α)
    have hpart : I₀.card + Ic.card = L := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    rcases Ic.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty] at hpart; omega
    · have hlt : (Ic.card : ℝ) * α < ∑ i ∈ Ic, ∑ c ∈ S, (z i c) ^ 2 := by
        have h := Finset.sum_lt_sum_of_nonempty hne (f := fun _ => α)
          (g := fun i => ∑ c ∈ S, (z i c) ^ 2)
          (fun i hi => by have := (Finset.mem_filter.mp hi).2; push Not at this; exact this)
        rwa [Finset.sum_const, nsmul_eq_mul] at h
      have hle : ∑ i ∈ Ic, ∑ c ∈ S, (z i c) ^ 2 ≤ ∑ i : Fin L, ∑ c ∈ S, (z i c) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hcomb : (Ic.card : ℝ) * α < ((L : ℝ) * ((k : ℝ) + 1)) / ((n : ℝ) + 1) := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast, hcast2] at hSavg
        linarith
      have hα_eq : ((L : ℝ) * ((k : ℝ) + 1)) / ((n : ℝ) + 1) = ((L : ℝ) / 2) * α := by
        simp only [α]; ring
      rw [hα_eq] at hcomb
      have hIc_lt : (Ic.card : ℝ) < (L : ℝ) / 2 := by nlinarith
      have h2Ic : (2 * Ic.card : ℝ) < (L : ℝ) := by linarith
      have h2IcN : 2 * Ic.card < L := by exact_mod_cast h2Ic
      omega
  have hM_le_I₀ : Mn (n - k) R ≤ I₀.card := by
    have hkR : Real.log 8 ≤ (k : ℝ) * R := (div_le_iff₀ hR).mp (Nat.le_ceil (Real.log 8 / R))
    have hexp_kR : 8 ≤ Real.exp ((k : ℝ) * R) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 8)]; exact Real.exp_le_exp.mpr hkR
    have hsplit : Real.exp ((n : ℝ) * R) = Real.exp (((n - k : ℕ) : ℝ) * R) * Real.exp ((k : ℝ) * R) := by
      rw [← Real.exp_add]; congr 1
      have hcast : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by rw [Nat.cast_sub (by omega)]; ring
      rw [← add_mul, hcast]
    have hMn_ge : Real.exp ((n : ℝ) * R) ≤ (Mn n R : ℝ) := Nat.le_ceil _
    have hL_ge : (Mn n R : ℝ) / 2 ≤ (L : ℝ) := by
      have : (Mn n R : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (show Mn n R ≤ 2 * L by omega)
      linarith
    have hI₀_ge : (L : ℝ) / 2 ≤ (I₀.card : ℝ) := by
      have : (L : ℝ) ≤ 2 * (I₀.card : ℝ) := by exact_mod_cast hI₀_card
      linarith
    have hM_lt : (Mn (n - k) R : ℝ) < Real.exp (((n - k : ℕ) : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hexp_ge1 : 1 ≤ Real.exp (((n - k : ℕ) : ℝ) * R) := Real.one_le_exp (by positivity)
    have h1 : 2 * Real.exp (((n - k : ℕ) : ℝ) * R) ≤ Real.exp ((n : ℝ) * R) / 4 := by
      rw [hsplit]; nlinarith [Real.exp_pos (((n - k : ℕ) : ℝ) * R)]
    have hI₀_gt : (Mn (n - k) R : ℝ) < (I₀.card : ℝ) := by linarith
    have : Mn (n - k) R < I₀.card := by exact_mod_cast hI₀_gt
    omega
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hM_le_I₀
  have hM2_pos : 1 ≤ Mn (n - k) R :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  generalize hM2_eq : Mn (n - k) R = M2 at hIcard hM2_pos ⊢
  let eI : Fin M2 ≃ I := (I.equivFin.trans (finCongr hIcard)).symm
  let f : Fin M2 ↪ Fin L :=
    ⟨fun i => (eI i).1, fun i j hij => eI.injective (Subtype.ext hij)⟩
  let Sc : Finset (Fin (n + 1)) := Finset.univ \ S
  have hSc_card : Sc.card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]; omega
  let eSc : Fin (n - k) ≃ Sc := (Sc.equivFin.trans (finCongr hSc_card)).symm
  let z1 : Fin M2 → Fin (n - k) → ℝ := fun i r => z (f i) (eSc r).1
  have hsplit_norm : ∀ i : Fin M2,
      sqNorm (z1 i) + ∑ c ∈ S, (z (f i) c) ^ 2 = 1 := by
    intro i
    have h1 : sqNorm (z1 i) = ∑ c ∈ Sc, (z (f i) c) ^ 2 := by
      unfold sqNorm z1
      rw [← Finset.sum_attach Sc (fun c => (z (f i) c) ^ 2)]
      exact Equiv.sum_comp eSc (fun c : Sc => (z (f i) c.1) ^ 2)
    rw [h1, ← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.subset_univ S)]
    exact hz (f i)
  have hS_le_α : ∀ i : Fin M2, ∑ c ∈ S, (z (f i) c) ^ 2 ≤ α := fun i =>
    (Finset.mem_filter.mp (hIsub (eI i).2)).2
  have hz1_ge : ∀ i, 1 - α ≤ sqNorm (z1 i) := fun i => by linarith [hsplit_norm i, hS_le_α i]
  have hz1_le : ∀ i, sqNorm (z1 i) ≤ 1 := fun i => by
    have hnn : 0 ≤ ∑ c ∈ S, (z (f i) c) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith [hsplit_norm i]
  let a : Fin M2 → ℝ := fun i => Real.sqrt (sqNorm (z1 i))
  have ha_pos : ∀ i, 0 < a i := fun i => Real.sqrt_pos.mpr (by linarith [hz1_ge i])
  have ha_ge : ∀ i, Real.sqrt (1 - α) ≤ a i := fun i => Real.sqrt_le_sqrt (hz1_ge i)
  have ha_le : ∀ i, a i ≤ 1 := fun i => by
    calc a i ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hz1_le i)
      _ = 1 := Real.sqrt_one
  let vstar : Fin M2 → Fin (n - k) → ℝ := fun i r => z1 i r / a i
  have hvstar : ∀ i, OnUnitSphere (vstar i) := by
    intro i
    unfold OnUnitSphere sqNorm vstar
    simp_rw [div_pow, ← Finset.sum_div]
    rw [show a i ^ 2 = sqNorm (z1 i) from Real.sq_sqrt (sqNorm_nonneg _)]
    change sqNorm (z1 i) / sqNorm (z1 i) = 1
    exact div_self (by linarith [hz1_ge i])
  set rad2 := Real.sqrt (((n - k : ℕ) : ℝ) * P) with hrad2
  let xstar : Fin M2 → Fin (n - k) → ℝ := fun i r => rad2 * vstar i r
  have hxstar : IsSphericalCode (n - k) M2 P xstar := by
    intro i
    unfold sqNorm xstar
    simp_rw [mul_pow, ← Finset.mul_sum]
    have h1 : ∑ r : Fin (n - k), vstar i r ^ 2 = 1 := hvstar i
    rw [h1, mul_one, hrad2, Real.sq_sqrt (by positivity)]
  have hnkP_pos : 0 < ((n - k : ℕ) : ℝ) * P := by
    have : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_ge2
    positivity
  have hdist : ∀ i j : Fin M2,
      sqDist (xtilde (f i)) (xtilde (f j)) / ((n : ℝ) * P) ≤
        sqDist (xstar i) (xstar j) / (((n - k : ℕ) : ℝ) * P) + 4 * α + α ^ 2 := by
    intro i j
    have hlhs : sqDist (xtilde (f i)) (xtilde (f j)) / ((n : ℝ) * P) =
        sqDist (z (f i)) (z (f j)) := by
      unfold sqDist z
      simp_rw [← sub_div, div_pow, ← Finset.sum_div, hrad, Real.sq_sqrt hnP_pos.le]
    have hrhs : sqDist (xstar i) (xstar j) / (((n - k : ℕ) : ℝ) * P) =
        sqDist (vstar i) (vstar j) := by
      unfold sqDist xstar
      have h1 : ∀ r : Fin (n - k), (rad2 * vstar i r - rad2 * vstar j r) ^ 2 =
          rad2 ^ 2 * (vstar i r - vstar j r) ^ 2 := fun r => by ring
      simp_rw [h1, ← Finset.mul_sum, hrad2, Real.sq_sqrt hnkP_pos.le]
      exact mul_div_cancel_left₀ _ hnkP_pos.ne'
    rw [hlhs, hrhs]
    have hsplit_d : sqDist (z (f i)) (z (f j)) =
        sqDist (z1 i) (z1 j) + ∑ c ∈ S, (z (f i) c - z (f j) c) ^ 2 := by
      have h1 : sqDist (z1 i) (z1 j) = ∑ c ∈ Sc, (z (f i) c - z (f j) c) ^ 2 := by
        unfold sqDist z1
        rw [← Finset.sum_attach Sc (fun c => (z (f i) c - z (f j) c) ^ 2)]
        exact Equiv.sum_comp eSc (fun c : Sc => (z (f i) c.1 - z (f j) c.1) ^ 2)
      rw [h1, ← Finset.sum_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ S)]; rfl
    have hS_part : ∑ c ∈ S, (z (f i) c - z (f j) c) ^ 2 ≤ 4 * α := by
      have hle : ∑ c ∈ S, (z (f i) c - z (f j) c) ^ 2 ≤
          ∑ c ∈ S, (2 * (z (f i) c) ^ 2 + 2 * (z (f j) c) ^ 2) :=
        Finset.sum_le_sum (fun c _ => by nlinarith [sq_nonneg (z (f i) c + z (f j) c)])
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
      linarith [hS_le_α i, hS_le_α j]
    have hz1_id : sqDist (z1 i) (z1 j) =
        (a i - a j) ^ 2 + a i * a j * sqDist (vstar i) (vstar j) := by
      rw [sqDist_eq_expand, sqDist_eq_expand]
      have hi1 : sqNorm (vstar i) = 1 := hvstar i
      have hj1 : sqNorm (vstar j) = 1 := hvstar j
      have hni : sqNorm (z1 i) = a i ^ 2 := (Real.sq_sqrt (sqNorm_nonneg _)).symm
      have hnj : sqNorm (z1 j) = a j ^ 2 := (Real.sq_sqrt (sqNorm_nonneg _)).symm
      have hip_eq : innerProd (z1 i) (z1 j) = a i * a j * innerProd (vstar i) (vstar j) := by
        unfold innerProd vstar
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hai := (ha_pos i).ne'; have haj := (ha_pos j).ne'
        field_simp
      rw [hni, hnj, hi1, hj1, hip_eq]; ring
    have hdiff_a : (a i - a j) ^ 2 ≤ α ^ 2 := by
      have h1 : 1 - α ≤ Real.sqrt (1 - α) := by
        calc 1 - α = Real.sqrt ((1 - α) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (1 - α) := Real.sqrt_le_sqrt (by nlinarith)
      have hlo_i : 1 - α ≤ a i := h1.trans (ha_ge i)
      have hlo_j : 1 - α ≤ a j := h1.trans (ha_ge j)
      have hhi_i := ha_le i; have hhi_j := ha_le j
      have hsub1 : -α ≤ a i - a j := by linarith
      have hsub2 : a i - a j ≤ α := by linarith
      nlinarith
    have ha_prod : a i * a j ≤ 1 := by
      have h1 := ha_pos i; have h2 := ha_pos j; have h3 := ha_le i; have h4 := ha_le j
      nlinarith
    have hd_nn := sqDist_nonneg (vstar i) (vstar j)
    have hprod_d : a i * a j * sqDist (vstar i) (vstar j) ≤ sqDist (vstar i) (vstar j) :=
      mul_le_of_le_one_left hd_nn ha_prod
    linarith
  have hdist_diff : ∀ i j : Fin M2,
      sqDist (xtilde (f i)) (xtilde (f j)) - sqDist (xstar i) (xstar j) ≤
        (14 * (k : ℝ) + 10) * P := by
    intro i j
    set d1 := sqDist (xtilde (f i)) (xtilde (f j))
    set d2 := sqDist (xstar i) (xstar j)
    have hd1 : d1 / ((n : ℝ) * P) ≤ d2 / (((n - k : ℕ) : ℝ) * P) + 4 * α + α ^ 2 := hdist i j
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by rw [← hnk_cast]; exact_mod_cast hnk_ge2
      linarith
    have hv_le4 : d2 / (((n - k : ℕ) : ℝ) * P) ≤ 4 := by
      rw [div_le_iff₀ hnkP_pos]
      exact InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (xstar i) (xstar j)
        (hxstar i).le (hxstar j).le
    have hmul : d1 ≤ (d2 / (((n - k : ℕ) : ℝ) * P) + 4 * α + α ^ 2) * ((n : ℝ) * P) :=
      (div_le_iff₀ hnP_pos).mp hd1
    have hrew : d2 / (((n - k : ℕ) : ℝ) * P) * ((n : ℝ) * P) - d2 =
        (k : ℝ) * P * (d2 / (((n - k : ℕ) : ℝ) * P)) := by
      rw [hnk_cast]
      field_simp [hnk_ne, hP.ne']
      ring
    have hterm1 : (k : ℝ) * P * (d2 / (((n - k : ℕ) : ℝ) * P)) ≤ 4 * (k : ℝ) * P := by
      have h1 : (k : ℝ) * P * (d2 / (((n - k : ℕ) : ℝ) * P)) ≤ (k : ℝ) * P * 4 :=
        mul_le_mul_of_nonneg_left hv_le4 (by positivity)
      linarith
    have h5α : (n : ℝ) * (4 * α + α ^ 2) ≤ 10 * ((k : ℝ) + 1) := by
      have h41 : 4 * α + α ^ 2 ≤ 5 * α := by nlinarith
      have hnα : (n : ℝ) * α ≤ 2 * ((k : ℝ) + 1) := by
        simp only [α]
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by positivity
        nlinarith
      have h1 : (n : ℝ) * (4 * α + α ^ 2) ≤ (n : ℝ) * (5 * α) :=
        mul_le_mul_of_nonneg_left h41 (Nat.cast_nonneg n)
      linarith
    have hterm2 : (4 * α + α ^ 2) * ((n : ℝ) * P) ≤ (10 * ((k : ℝ) + 1)) * P := by
      have h1 : (4 * α + α ^ 2) * ((n : ℝ) * P) = ((n : ℝ) * (4 * α + α ^ 2)) * P := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right h5α hP.le
    linarith
  have hSmin_le : Smin (n - k) M2 P ≤ pairEnergy xstar := by
    refine csInf_le ⟨0, ?_⟩ ⟨xstar, hxstar, rfl⟩
    rintro s ⟨y, _, rfl⟩
    unfold pairEnergy
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)))
  have hS_ub : pairEnergy xstar ≤
      ((L : ℝ) / (M2 : ℝ)) * Real.exp ((14 * (k : ℝ) + 10) * P / 8) *
        pairEnergy xtilde := by
    unfold pairEnergy
    have hMpos : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast (by omega : 0 < M2)
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hterm : ∀ i : Fin M2, ∀ j ∈ Finset.univ.erase i,
        Real.exp (-sqDist (xstar i) (xstar j) / 8) ≤
        Real.exp ((14 * (k : ℝ) + 10) * P / 8) *
          Real.exp (-sqDist (xtilde (f i)) (xtilde (f j)) / 8) := by
      intro i j _
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hdist_diff i j])
    have hsum1 : ∑ i : Fin M2, ∑ j ∈ Finset.univ.erase i,
        Real.exp (-sqDist (xstar i) (xstar j) / 8) ≤
        Real.exp ((14 * (k : ℝ) + 10) * P / 8) *
          ∑ i : Fin M2, ∑ j ∈ Finset.univ.erase i,
            Real.exp (-sqDist (xtilde (f i)) (xtilde (f j)) / 8) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j hj => hterm i j hj)
    have hsum2 : ∑ i : Fin M2, ∑ j ∈ Finset.univ.erase i,
        Real.exp (-sqDist (xtilde (f i)) (xtilde (f j)) / 8) ≤
        ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
          Real.exp (-sqDist (xtilde i) (xtilde j) / 8) := by
      have hinner : ∀ i : Fin M2,
          ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (xtilde (f i)) (xtilde (f j)) / 8) ≤
          ∑ j ∈ Finset.univ.erase (f i), Real.exp (-sqDist (xtilde (f i)) (xtilde j) / 8) := by
        intro i
        rw [← Finset.sum_map (Finset.univ.erase i) f
          (fun y => Real.exp (-sqDist (xtilde (f i)) (xtilde y) / 8))]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_erase.mpr ⟨fun heq => (Finset.ne_of_mem_erase hj) (f.injective heq), Finset.mem_univ _⟩
      calc ∑ i : Fin M2, ∑ j ∈ Finset.univ.erase i,
            Real.exp (-sqDist (xtilde (f i)) (xtilde (f j)) / 8)
          ≤ ∑ i : Fin M2, ∑ j ∈ Finset.univ.erase (f i),
            Real.exp (-sqDist (xtilde (f i)) (xtilde j) / 8) :=
            Finset.sum_le_sum (fun i _ => hinner i)
        _ = ∑ y ∈ Finset.univ.map f, ∑ j ∈ Finset.univ.erase y,
            Real.exp (-sqDist (xtilde y) (xtilde j) / 8) := by rw [Finset.sum_map]
        _ ≤ ∑ y : Fin L, ∑ j ∈ Finset.univ.erase y,
            Real.exp (-sqDist (xtilde y) (xtilde j) / 8) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
    have hcomb : ∑ i : Fin M2, ∑ j ∈ Finset.univ.erase i,
        Real.exp (-sqDist (xstar i) (xstar j) / 8) ≤
        Real.exp ((14 * (k : ℝ) + 10) * P / 8) *
          ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
            Real.exp (-sqDist (xtilde i) (xtilde j) / 8) :=
      hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (Real.exp_pos _).le)
    have hrew : ((L : ℝ) / (M2 : ℝ)) * Real.exp ((14 * (k : ℝ) + 10) * P / 8) *
        (1 / (L : ℝ) * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
          Real.exp (-sqDist (xtilde i) (xtilde j) / 8)) =
        (1 / (M2 : ℝ)) * (Real.exp ((14 * (k : ℝ) + 10) * P / 8) *
          ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
            Real.exp (-sqDist (xtilde i) (xtilde j) / 8)) := by
      set S_tot := ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (xtilde i) (xtilde j) / 8)
      field_simp [hMpos.ne', hLpos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hcomb (by positivity)
  exact ⟨f, xstar, hxstar, hdist, hdist_diff, hSmin_le, hS_ub⟩

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
