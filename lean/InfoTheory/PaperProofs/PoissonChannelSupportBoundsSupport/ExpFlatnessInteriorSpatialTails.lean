/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineCommutator

/-!
# Gaussian outer tails for weighted Poisson interior flatness

For two finite input measures supported on `[0, B]`, control the Gaussian convolution
square and weighted cross product outside the spatial window used in the energy argument.
-/

open Filter Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private noncomputable def spatialGaussianKernel (x u : ℝ) : ℝ :=
  gaussPdf (x - rootCoord u) + gaussPdf (x + rootCoord u)

private lemma spatialGaussianKernel_nonneg (x u : ℝ) :
    0 ≤ spatialGaussianKernel x u :=
  add_nonneg (gaussPdf_pos _).le (gaussPdf_pos _).le

private lemma weighted_spatialGaussianKernel_near {x u B d K p : ℝ}
    (hdB : 0 ≤ d * B) (hx : |x| < Real.sqrt (d * B))
    (hK : K ≤ d * B / 2) (hpLo : u ≤ d * B → p ≤ 1)
    (hpHi : p ≤ Real.exp K) :
    p * spatialGaussianKernel x u ≤ 2 := by
  have hbound (s : ℝ) (hs : s = x - rootCoord u ∨ s = x + rootCoord u) :
      p * gaussPdf s ≤ 1 := by
    by_cases hu : u ≤ d * B
    · have hg : gaussPdf s ≤ 1 :=
        (gaussPdf_le_exp s).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s]))
      simpa using mul_le_mul (hpLo hu) hg (gaussPdf_pos s).le zero_le_one
    · have hr : 2 * Real.sqrt (d * B) ≤ rootCoord u := by
        unfold rootCoord
        gcongr
        exact (not_le.mp hu).le
      have hr0 : 0 ≤ rootCoord u := by unfold rootCoord; positivity
      have hdist : Real.sqrt (d * B) ≤ |s| := by
        rcases hs with rfl | rfl
        · have h := abs_sub_abs_le_abs_sub (rootCoord u) x
          rw [abs_of_nonneg hr0, abs_sub_comm (rootCoord u) x] at h
          linarith
        · have h := abs_sub_abs_le_abs_sub (rootCoord u) (-x)
          rw [abs_of_nonneg hr0, abs_neg, sub_neg_eq_add, add_comm (rootCoord u) x] at h
          linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (d * B)) hdist 2
      rw [Real.sq_sqrt hdB, sq_abs] at hsq
      calc p * gaussPdf s
          ≤ Real.exp K * Real.exp (-(1 / 2 : ℝ) * s ^ 2) :=
            mul_le_mul hpHi (gaussPdf_le_exp s) (gaussPdf_pos s).le (Real.exp_pos _).le
        _ = Real.exp (K - (1 / 2 : ℝ) * s ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold spatialGaussianKernel
  rw [mul_add]
  linarith [hbound _ (Or.inl rfl), hbound _ (Or.inr rfl)]

private lemma weighted_spatialGaussianKernel_far {x u B K p : ℝ}
    (hB : 0 ≤ B) (hu : u ≤ B) (hx : (12 / 5 : ℝ) * Real.sqrt B < |x|)
    (hK : K ≤ B / 100) (hpHi : p ≤ Real.exp K) :
    p * spatialGaussianKernel x u ≤ 2 * Real.exp (-(1 / 144 : ℝ) * x ^ 2) := by
  have hr : rootCoord u ≤ 2 * Real.sqrt B := by unfold rootCoord; gcongr
  have hr0 : 0 ≤ rootCoord u := by unfold rootCoord; positivity
  have hxB := pow_le_pow_left₀ (by positivity : 0 ≤ (12 / 5 : ℝ) * Real.sqrt B) hx.le 2
  rw [mul_pow, Real.sq_sqrt hB, sq_abs] at hxB
  have hbound (s : ℝ) (hs : s = x - rootCoord u ∨ s = x + rootCoord u) :
      p * gaussPdf s ≤ Real.exp (-(1 / 144 : ℝ) * x ^ 2) := by
    have hdist : (1 / 6 : ℝ) * |x| ≤ |s| := by
      rcases hs with rfl | rfl
      · have h := abs_sub_abs_le_abs_sub x (rootCoord u)
        rw [abs_of_nonneg hr0] at h
        linarith
      · have h := abs_sub_abs_le_abs_sub x (-rootCoord u)
        rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hr0] at h
        linarith
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 6 : ℝ) * |x|) hdist 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    calc p * gaussPdf s
        ≤ Real.exp K * Real.exp (-(1 / 2 : ℝ) * s ^ 2) :=
          mul_le_mul hpHi (gaussPdf_le_exp s) (gaussPdf_pos s).le (Real.exp_pos _).le
      _ = Real.exp (K - (1 / 2 : ℝ) * s ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 144 : ℝ) * x ^ 2) := Real.exp_le_exp.mpr (by linarith)
  unfold spatialGaussianKernel
  rw [mul_add]
  linarith [hbound _ (Or.inl rfl), hbound _ (Or.inr rfl)]

private lemma weighted_evenGaussConvMeasure_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {p : ℝ → ℝ} (hp : Measurable p) {x q : ℝ}
    (hp0 : ∀ᵐ u ∂μ, 0 ≤ p u)
    (hk : ∀ᵐ u ∂μ, p u * spatialGaussianKernel x u ≤ 2 * q) :
    |evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (p u))) x| ≤
      (μ univ).toReal * q := by
  have hmeas : Measurable (spatialGaussianKernel x) := by
    unfold spatialGaussianKernel gaussPdf rootCoord
    fun_prop
  have hnonneg : ∀ᵐ u ∂μ, 0 ≤ p u * spatialGaussianKernel x u :=
    hp0.mono fun u hu => mul_nonneg hu (spatialGaussianKernel_nonneg x u)
  have hbound : ∀ᵐ u ∂μ, ‖p u * spatialGaussianKernel x u‖ ≤ 2 * q := by
    filter_upwards [hnonneg, hk] with u hu hku
    rwa [Real.norm_of_nonneg hu]
  have hint := Integrable.of_bound (hp.mul hmeas).aestronglyMeasurable (2 * q) hbound
  have hm := integral_mono_ae hint.norm (integrable_const (2 * q)) hbound
  unfold evenGaussConvMeasure
  simp only [one_mul]
  change |(1 / 2 : ℝ) * ∫ u, spatialGaussianKernel x u
      ∂(μ.withDensity (fun u => ENNReal.ofReal (p u)))| ≤ _
  rw [integral_withDensity_ofReal_mul hp hp0 hmeas,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ u, p u * spatialGaussianKernel x u ∂μ|
      ≤ (1 / 2 : ℝ) * ∫ u, ‖p u * spatialGaussianKernel x u‖ ∂μ := by
        simpa only [Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_left
            (abs_integral_le_integral_abs (μ := μ) (f := fun u => p u * spatialGaussianKernel x u))
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ ≤ (1 / 2 : ℝ) * ∫ _u, (2 * q) ∂μ := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = (μ univ).toReal * q := by rw [integral_const, Measure.real_def, smul_eq_mul]; ring

private noncomputable def weightedSpatialGaussianDiff (μ ν : Measure ℝ) (p : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (p u))) x -
  evenGaussConvMeasure 1 (ν.withDensity (fun u => ENNReal.ofReal (p u))) x

private lemma weightedSpatialGaussianDiff_bound (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B M : ℝ}
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) B)
    (hν : ∀ᵐ u ∂ν, u ∈ Icc (0 : ℝ) B)
    (hMass : (μ univ).toReal + (ν univ).toReal ≤ M * B)
    {p : ℝ → ℝ} (hp : Measurable p) (hp0 : ∀ u ∈ Icc (0 : ℝ) B, 0 ≤ p u)
    {x q : ℝ} (hq : 0 ≤ q)
    (hk : ∀ u ∈ Icc (0 : ℝ) B, p u * spatialGaussianKernel x u ≤ 2 * q) :
    |weightedSpatialGaussianDiff μ ν p x| ≤ (M * B) * q := by
  unfold weightedSpatialGaussianDiff
  calc |evenGaussConvMeasure 1 _ x - evenGaussConvMeasure 1 _ x|
      ≤ |evenGaussConvMeasure 1 _ x| + |evenGaussConvMeasure 1 _ x| := abs_sub _ _
    _ ≤ (μ univ).toReal * q + (ν univ).toReal * q :=
      add_le_add
        (weighted_evenGaussConvMeasure_bound μ hp (hμ.mono hp0) (hμ.mono hk))
        (weighted_evenGaussConvMeasure_bound ν hp (hν.mono hp0) (hν.mono hk))
    _ ≤ (M * B) * q := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hMass hq

private lemma measure_Iio_zero_of_ae_Icc {μ : Measure ℝ} {B : ℝ}
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) B) : μ (Iio 0) = 0 := by
  have h : ∀ᵐ u ∂μ, 0 ≤ u := hμ.mono fun _ hu => hu.1
  exact measure_mono_null (fun u hu => not_le.mpr hu) (ae_iff.mp h)

private lemma weightedSpatialGaussianDiff_product_tail (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B d K M : ℝ}
    (hB : 1 ≤ B) (hd : 0 ≤ d) (hMass : (μ univ).toReal + (ν univ).toReal ≤ M * B)
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) B) (hν : ∀ᵐ u ∂ν, u ∈ Icc (0 : ℝ) B)
    (hKNear : K ≤ d * B / 2) (hKFar : K ≤ B / 100)
    (p q : ℝ → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hp0 : ∀ u ∈ Icc (0 : ℝ) B, 0 ≤ p u) (hq0 : ∀ u ∈ Icc (0 : ℝ) B, 0 ≤ q u)
    (hpNear : ∀ u ∈ Icc (0 : ℝ) B, u ≤ d * B → p u ≤ 1)
    (hqNear : ∀ u ∈ Icc (0 : ℝ) B, u ≤ d * B → q u ≤ 1)
    (hpBound : ∀ u ∈ Icc (0 : ℝ) B, p u ≤ Real.exp K)
    (hqBound : ∀ u ∈ Icc (0 : ℝ) B, q u ≤ Real.exp K) :
    let I := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    let f := fun x => weightedSpatialGaussianDiff μ ν p x * weightedSpatialGaussianDiff μ ν q x
    IntegrableOn f Iᶜ volume ∧
      |∫ x in Iᶜ, f x| ≤ M ^ 2 * (2 * Real.sqrt d + Real.sqrt (Real.pi / (1 / 72))) * B ^ 3 := by
  intro I f
  let S := Ioo (-Real.sqrt (d * B)) (Real.sqrt (d * B))
  let small : ℝ → ℝ := S.indicator fun _ => (M * B) ^ 2
  let large : ℝ → ℝ := fun x => (M * B) ^ 2 * Real.exp (-(1 / 72 : ℝ) * x ^ 2)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hdB := mul_nonneg hd hB0
  have hI : MeasurableSet I :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hS : MeasurableSet S := measurableSet_Ioo
  have hSFinite : volume S ≠ ⊤ := by dsimp [S]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hSmall : Integrable small volume :=
    (integrableOn_const (hs := hSFinite)).integrable_indicator hS
  have hGaussian := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 72 by norm_num)
  have hLarge : Integrable large volume := hGaussian.const_mul ((M * B) ^ 2)
  have hDominating : Integrable (small + large) volume := hSmall.add hLarge
  have hProduct : Integrable f volume := by
    let μp := μ.withDensity fun u => ENNReal.ofReal (p u)
    let μq := μ.withDensity fun u => ENNReal.ofReal (q u)
    let νp := ν.withDensity fun u => ENNReal.ofReal (p u)
    let νq := ν.withDensity fun u => ENNReal.ofReal (q u)
    let _ : IsFiniteMeasure μp :=
      withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hμ.mono hpBound)
    let _ : IsFiniteMeasure νp :=
      withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hν.mono hpBound)
    let _ : IsFiniteMeasure μq :=
      withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hμ.mono hqBound)
    let _ : IsFiniteMeasure νq :=
      withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le (hν.mono hqBound)
    exact (weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos μp νp μq νq
      (withDensity_Iio_zero (measure_Iio_zero_of_ae_Icc hμ) _)
      (withDensity_Iio_zero (measure_Iio_zero_of_ae_Icc hν) _)
      (withDensity_Iio_zero (measure_Iio_zero_of_ae_Icc hμ) _)
      (withDensity_Iio_zero (measure_Iio_zero_of_ae_Icc hν) _)).2.1
  have hMajorant (x : ℝ) (hx : x ∈ Iᶜ) : |f x| ≤ (small + large) x := by
    simp only [I, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hx
    change |weightedSpatialGaussianDiff μ ν p x * weightedSpatialGaussianDiff μ ν q x| ≤ _
    rw [abs_mul]
    rcases hx with hx | hx
    · have hP : |weightedSpatialGaussianDiff μ ν p x| ≤ M * B := by
        simpa using weightedSpatialGaussianDiff_bound μ ν hμ hν hMass hp hp0 zero_le_one
          (fun u hu => by
            simpa using weighted_spatialGaussianKernel_near hdB hx hKNear
              (hpNear u hu) (hpBound u hu))
      have hQ : |weightedSpatialGaussianDiff μ ν q x| ≤ M * B := by
        simpa using weightedSpatialGaussianDiff_bound μ ν hμ hν hMass hq hq0 zero_le_one
          (fun u hu => by
            simpa using weighted_spatialGaussianKernel_near hdB hx hKNear
              (hqNear u hu) (hqBound u hu))
      have hxS : x ∈ S := abs_lt.mp hx
      have hMB : 0 ≤ M * B := (abs_nonneg _).trans hP
      simp only [Pi.add_apply, small, indicator_of_mem hxS]
      calc |weightedSpatialGaussianDiff μ ν p x| * |weightedSpatialGaussianDiff μ ν q x|
          ≤ (M * B) ^ 2 := by rw [pow_two]; exact mul_le_mul hP hQ (abs_nonneg _) hMB
        _ ≤ (M * B) ^ 2 + large x := le_add_of_nonneg_right (by dsimp [large]; positivity)
    · have hP := weightedSpatialGaussianDiff_bound μ ν hμ hν hMass hp hp0 (Real.exp_pos _).le
        (fun u hu => weighted_spatialGaussianKernel_far hB0 hu.2 hx hKFar (hpBound u hu))
      have hQ := weightedSpatialGaussianDiff_bound μ ν hμ hν hMass hq hq0 (Real.exp_pos _).le
        (fun u hu => weighted_spatialGaussianKernel_far hB0 hu.2 hx hKFar (hqBound u hu))
      have hsmall0 : 0 ≤ small x := by dsimp [small]; exact indicator_nonneg (fun _ _ => sq_nonneg _) _
      calc |weightedSpatialGaussianDiff μ ν p x| * |weightedSpatialGaussianDiff μ ν q x|
          ≤ ((M * B) * Real.exp (-(1 / 144 : ℝ) * x ^ 2)) ^ 2 := by
            rw [pow_two]
            exact mul_le_mul hP hQ (abs_nonneg _) ((abs_nonneg _).trans hP)
        _ = large x := by
          dsimp [large]
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
        _ ≤ (small + large) x := le_add_of_nonneg_left hsmall0
  have hSmallIntegral : ∫ x, small x = 2 * Real.sqrt (d * B) * (M * B) ^ 2 := by
    dsimp [small]
    rw [integral_indicator hS, setIntegral_const, Measure.real_def, smul_eq_mul]
    dsimp [S]
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (d * B)])]
    ring
  have hLargeIntegral : ∫ x, large x = (M * B) ^ 2 * Real.sqrt (Real.pi / (1 / 72)) := by
    dsimp [large]
    rw [integral_const_mul, integral_gaussian]
  have hRoot : Real.sqrt (d * B) ≤ Real.sqrt d * B := by
    rw [Real.sqrt_mul hd]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hB0, by nlinarith⟩) (Real.sqrt_nonneg d)
  have hIntegral : ∫ x, (small + large) x ≤
      M ^ 2 * (2 * Real.sqrt d + Real.sqrt (Real.pi / (1 / 72))) * B ^ 3 := by
    change (∫ x, small x + large x) ≤ _
    rw [integral_add hSmall hLarge, hSmallIntegral, hLargeIntegral]
    calc 2 * Real.sqrt (d * B) * (M * B) ^ 2 + (M * B) ^ 2 * Real.sqrt (Real.pi / (1 / 72))
        ≤ 2 * (Real.sqrt d * B) * (M * B) ^ 2 +
          (M * B) ^ 2 * (Real.sqrt (Real.pi / (1 / 72)) * B) := by
          gcongr
          exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hB
      _ = _ := by ring
  refine ⟨hProduct.integrableOn, ?_⟩
  calc |∫ x in Iᶜ, f x| ≤ ∫ x in Iᶜ, |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Iᶜ, (small + large) x :=
      integral_mono_ae hProduct.integrableOn.abs hDominating.integrableOn
        ((ae_restrict_iff' hI.compl).mpr (Eventually.of_forall hMajorant))
    _ ≤ ∫ x, (small + large) x := setIntegral_le_integral hDominating
      (Eventually.of_forall fun x => add_nonneg
        (indicator_nonneg (fun _ _ => sq_nonneg _) _) (by dsimp [large]; positivity))
    _ ≤ _ := hIntegral

/-- The square of the square-root-weighted convolution and the unweighted/weighted cross
product both have a uniform cubic bound outside the spatial window. -/
theorem weighted_even_gauss_spatial_tails (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B d K M : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ d) (hK0 : 0 ≤ K)
    (hKNear : K ≤ d * B / 2) (hKFar : K ≤ B / 100)
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) B) (hν : ∀ᵐ u ∂ν, u ∈ Icc (0 : ℝ) B)
    (hMass : (μ univ).toReal + (ν univ).toReal ≤ M * B)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχ0 : ∀ u ∈ Icc (0 : ℝ) B, 0 ≤ χ u)
    (hχNear : ∀ u ∈ Icc (0 : ℝ) B, u ≤ d * B → χ u ≤ 1)
    (hχBound : ∀ u ∈ Icc (0 : ℝ) B, χ u ≤ Real.exp K) :
    let I := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    let g := fun x => evenGaussConvMeasure 1 μ x - evenGaussConvMeasure 1 ν x
    let gχ := fun x => evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (χ u))) x -
      evenGaussConvMeasure 1 (ν.withDensity (fun u => ENNReal.ofReal (χ u))) x
    let F := fun x => evenGaussConvMeasure 1 (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))) x -
      evenGaussConvMeasure 1 (ν.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))) x
    let C := M ^ 2 * (2 * Real.sqrt d + Real.sqrt (Real.pi / (1 / 72)))
    IntegrableOn (fun x => F x ^ 2) Iᶜ volume ∧
      IntegrableOn (fun x => g x * gχ x) Iᶜ volume ∧
      (∫ x in Iᶜ, F x ^ 2) ≤ C * B ^ 3 ∧
      |∫ x in Iᶜ, g x * gχ x| ≤ C * B ^ 3 := by
  intro I g gχ F C
  have hs0 : ∀ u ∈ Icc (0 : ℝ) B, 0 ≤ Real.sqrt (χ u) := fun u _ => Real.sqrt_nonneg (χ u)
  have hsNear : ∀ u ∈ Icc (0 : ℝ) B, u ≤ d * B → Real.sqrt (χ u) ≤ 1 :=
    fun u hu h => Real.sqrt_le_one.mpr (hχNear u hu h)
  have hsBound : ∀ u ∈ Icc (0 : ℝ) B, Real.sqrt (χ u) ≤ Real.exp K := by
    intro u hu
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, (hχBound u hu).trans ?_⟩
    calc Real.exp K ≤ Real.exp K * Real.exp K :=
        le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hK0)
      _ = (Real.exp K) ^ 2 := (pow_two _).symm
  have hSquare := weightedSpatialGaussianDiff_product_tail μ ν hB hd hMass hμ hν hKNear hKFar
    (fun u => Real.sqrt (χ u)) (fun u => Real.sqrt (χ u)) hχ.sqrt hχ.sqrt
    hs0 hs0 hsNear hsNear hsBound hsBound
  have hCross := weightedSpatialGaussianDiff_product_tail μ ν hB hd hMass hμ hν hKNear hKFar
    (fun _ => 1) χ measurable_const hχ (fun _ _ => zero_le_one) hχ0
    (fun _ _ _ => le_rfl) hχNear (fun _ _ => Real.one_le_exp hK0) hχBound
  have hOne : (fun _ : ℝ => ENNReal.ofReal (1 : ℝ)) = 1 := by ext; simp
  simp only [weightedSpatialGaussianDiff, hOne, withDensity_one] at hCross
  change IntegrableOn (fun x => F x * F x) Iᶜ volume ∧
    |∫ x in Iᶜ, F x * F x| ≤ C * B ^ 3 at hSquare
  simp only [← pow_two] at hSquare
  exact ⟨hSquare.1, hCross.1, (le_abs_self _).trans hSquare.2, hCross.2⟩

run_cmd do
  let declaration := ``weighted_even_gauss_spatial_tails
  let extra := (← Lean.collectAxioms declaration).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
