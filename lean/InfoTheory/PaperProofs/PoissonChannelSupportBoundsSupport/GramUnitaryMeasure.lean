/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BinetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Lemma 3 (General Signed-Measure Unitary Equivalence & Plancherel Identity)

Completes Lemma 3 (`lem:gram-unitary`) of `paper/poisson-channel-support-bounds/main.tex`
for general finite signed Borel measures `σ₁, σ₂ : SignedMeasure ℝ` supported on `[0, ∞)`:
1. Exact cosine-Gaussian integral:
   `∫ ω : ℝ, cos (d * ω) * exp (-ω^2 / α) = √(π α) * exp (-α d^2 / 4)`.
2. `T_α σ ∈ ℓ²(ℕ)` (`Summable (fun y => (weightedPoissonSignedOp α σ y)^2)`).
3. Exact unitary equivalence (eq. (11)):
   `∑' y, (T_α σ₁)(y) (T_β σ₂)(y) = √(4π) ∫ x, (φ * σ̃_{1,α})(x) (φ * σ̃_{2,β})(x) dx`.
4. Exact Plancherel identity (eq. (12)):
   `∑' y, ((T_α σ)(y))^2 = (√(π α))⁻¹ ∫ ω, (σ̃^(ω))^2 exp (-ω^2 / α) dω`.
-/

open scoped BigOperators Topology
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: Exact cosine-Gaussian Fourier integral -/

/-- Exact cosine-Gaussian integral: for `α > 0` and `d : ℝ`,
    `∫ ω : ℝ, cos (d * ω) * exp (-ω^2 / α) = √(π α) * exp (-α d^2 / 4)`. -/
theorem integral_cos_mul_exp_neg_sq_div {α : ℝ} (hα : 0 < α) (d : ℝ) :
    ∫ ω : ℝ, Real.cos (d * ω) * Real.exp (-(ω ^ 2) / α) =
      Real.sqrt (Real.pi * α) * Real.exp (-α * d ^ 2 / 4) := by
  have hb : 0 < ((α⁻¹ : ℝ) : ℂ).re := by simp [hα]
  have hf := fourierIntegral_gaussian hb (d : ℂ)
  -- Take real parts of both sides
  have hre := congr_arg Complex.re hf
  have hLHS : (∫ x : ℝ, Complex.exp (Complex.I * (d : ℂ) * (x : ℂ)) *
      Complex.exp (-((α⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ x : ℝ, Real.cos (d * x) * Real.exp (-(x ^ 2) / α) := by
    have hint : Integrable (fun x : ℝ => Complex.exp (Complex.I * (d : ℂ) * (x : ℂ)) *
        Complex.exp (-((α⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
      have h1 := integrable_cexp_quadratic hb (Complex.I * (d : ℂ)) 0
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [add_zero, Complex.exp_add, mul_comm]
    have hre_int := integral_re hint
    simp only [RCLike.re_eq_complex_re] at hre_int
    rw [← hre_int]
    congr 1; ext x
    have h1 : Complex.exp (Complex.I * (d : ℂ) * (x : ℂ)) =
        Complex.exp (((d * x : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-((α⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ 2) =
        ((Real.exp (-(x ^ 2) / α) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hRHS : (((Real.pi : ℂ) / ((α⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(d : ℂ) ^ 2 / (4 * ((α⁻¹ : ℝ) : ℂ)))).re =
      Real.sqrt (Real.pi * α) * Real.exp (-α * d ^ 2 / 4) := by
    have hpi : (Real.pi : ℂ) / ((α⁻¹ : ℝ) : ℂ) = ((Real.pi * α : ℝ) : ℂ) := by
      push_cast; rw [div_inv_eq_mul]
    have hsqrt : (((Real.pi * α : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi * α) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    have hexp : Complex.exp (-(d : ℂ) ^ 2 / (4 * ((α⁻¹ : ℝ) : ℂ))) =
        ((Real.exp (-α * d ^ 2 / 4) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hαne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      push_cast
      field_simp
    rw [hpi, hsqrt, hexp]
    norm_cast
  linarith

/-! ### Part 2: Positive finite Borel measures on `[0, ∞)` -/

/-- Weighted Poisson operator `(T_α μ)(y) = √w_y ∫ p_{α u}(y) dμ(u)` for a positive measure `μ`. -/
noncomputable def weightedPoissonMeasureOp (α : ℝ) (μ : Measure ℝ) (y : ℕ) : ℝ :=
  Real.sqrt (centralBinomWeight y) * ∫ u : ℝ, poissonPmf (α * u) y ∂μ

/-- Even root-coordinate Gaussian convolution
    `(φ * μ̃_α)(x) = (1/2) ∫ (φ(x - 2√(α u)) + φ(x + 2√(α u))) dμ(u)`. -/
noncomputable def evenGaussConvMeasure (α : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u : ℝ, (gaussPdf (x - rootCoord (α * u)) + gaussPdf (x + rootCoord (α * u))) ∂μ

/-- Even root-coordinate Fourier transform `μ̃^(ω) = ∫ cos(ω * 2√u) dμ(u)`. -/
noncomputable def evenFourierMeasure (μ : Measure ℝ) (ω : ℝ) : ℝ :=
  ∫ u : ℝ, Real.cos (ω * rootCoord u) ∂μ

lemma poissonPmf_le_one {u : ℝ} (hu : 0 ≤ u) (y : ℕ) : poissonPmf u y ≤ 1 := by
  have hs := poissonPmf_hasSum_one hu
  exact (le_hasSum hs y (fun k _ => poissonPmf_nonneg hu k))

lemma integrable_poissonPmf_measure {α : ℝ} (hα : 0 < α) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : μ (Iio 0) = 0) (y : ℕ) :
    Integrable (fun u : ℝ => poissonPmf (α * u) y) μ := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => poissonPmf (α * u) y) μ := by
    unfold poissonPmf
    exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-(α * u)) * (α * u) ^ y / (y.factorial : ℝ))).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hmeas ?_
  have hae : ∀ᵐ u ∂μ, 0 ≤ u := by
    rw [ae_iff]
    exact measure_mono_null (fun u hu => by simp only [Set.mem_setOf_eq, not_le] at hu; exact hu) hsupp
  filter_upwards [hae] with u hu
  rw [Real.norm_of_nonneg (poissonPmf_nonneg (mul_nonneg hα.le hu) y)]
  exact poissonPmf_le_one (mul_nonneg hα.le hu) y

lemma integrable_gaussPdf_even_measure (α : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun u : ℝ => gaussPdf (x - rootCoord (α * u)) + gaussPdf (x + rootCoord (α * u))) μ := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => gaussPdf (x - rootCoord (α * u)) + gaussPdf (x + rootCoord (α * u))) μ := by
    unfold gaussPdf rootCoord
    exact (by fun_prop : Continuous (fun u : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - 2 * Real.sqrt (α * u)) ^ 2) / 2) +
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x + 2 * Real.sqrt (α * u)) ^ 2) / 2))).aestronglyMeasurable
  refine (integrable_const (2 * (Real.sqrt (2 * Real.pi))⁻¹)).mono' hmeas ?_
  filter_upwards with u
  have hpos : ∀ t : ℝ, 0 ≤ gaussPdf t := fun t => by unfold gaussPdf; positivity
  have hle : ∀ t : ℝ, gaussPdf t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun t => by
    unfold gaussPdf
    have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hinv : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith
  rw [Real.norm_of_nonneg (add_nonneg (hpos _) (hpos _))]
  linarith [hle (x - rootCoord (α * u)), hle (x + rootCoord (α * u))]

lemma integrable_cos_rootCoord_measure (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : ℝ) :
    Integrable (fun u : ℝ => Real.cos (ω * rootCoord u)) μ := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.cos (ω * rootCoord u)) μ := by
    unfold rootCoord
    exact (by fun_prop : Continuous (fun u : ℝ => Real.cos (ω * (2 * Real.sqrt u)))).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hmeas ?_
  filter_upwards with u
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Exact inner product for two positive finite Borel measures on `[0, ∞)` (first half of eq. (11)):
    `∑' y, (T_α μ₁)(y) (T_β μ₂)(y) = ∫∫ (exp(-(√(αu)-√(βv))^2) + exp(-(√(αu)+√(βv))^2)) / 2 dμ₁ dμ₂`. -/
theorem weightedPoissonMeasureOp_inner_eq_kernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hsupp₁ : μ₁ (Iio 0) = 0) (hsupp₂ : μ₂ (Iio 0) = 0) :
    Summable (fun y : ℕ => weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp β μ₂ y) ∧
    (∑' y : ℕ, weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp β μ₂ y) =
      ∫ p : ℝ × ℝ, ((Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) +
        Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2))) / 2) ∂(μ₁.prod μ₂) := by
  -- Use `lintegral_tsum` (Tonelli) on `μ₁.prod μ₂`!
  have hae₁ : ∀ᵐ u ∂μ₁, 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simp only [Set.mem_setOf_eq, not_le] at hu; exact hu) hsupp₁
  have hae₂ : ∀ᵐ v ∂μ₂, 0 ≤ v := by
    rw [ae_iff]; exact measure_mono_null (fun v hv => by simp only [Set.mem_setOf_eq, not_le] at hv; exact hv) hsupp₂
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hae₁).and (Measure.quasiMeasurePreserving_snd.ae hae₂)
  -- Define nonnegative kernel `K y p = w_y p_{α p.1}(y) p_{β p.2}(y)`
  let K : ℕ → ℝ × ℝ → ℝ := fun y p =>
    centralBinomWeight y * poissonPmf (α * p.1) y * poissonPmf (β * p.2) y
  have hK_int : ∀ y : ℕ, Integrable (K y) (μ₁.prod μ₂) := by
    intro y
    have h1 := integrable_poissonPmf_measure hα μ₁ hsupp₁ y
    have h2 := integrable_poissonPmf_measure hβ μ₂ hsupp₂ y
    have hprod := h1.mul_prod h2
    have hcm := hprod.const_mul (centralBinomWeight y)
    refine hcm.congr (Eventually.of_forall fun p => ?_)
    dsimp [K]; ring
  have hK_val : ∀ y : ℕ, ∫ p : ℝ × ℝ, K y p ∂(μ₁.prod μ₂) =
      weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp β μ₂ y := by
    intro y
    have h1 : ∀ p : ℝ × ℝ, K y p = centralBinomWeight y * (poissonPmf (α * p.1) y * poissonPmf (β * p.2) y) :=
      fun p => by dsimp [K]; ring
    simp_rw [h1, integral_const_mul]
    rw [integral_prod_mul (f := fun u : ℝ => poissonPmf (α * u) y)
      (g := fun v : ℝ => poissonPmf (β * v) y)]
    unfold weightedPoissonMeasureOp
    have hsq : Real.sqrt (centralBinomWeight y) * Real.sqrt (centralBinomWeight y) = centralBinomWeight y :=
      Real.mul_self_sqrt (centralBinomWeight_pos y).le
    calc centralBinomWeight y * ((∫ u, poissonPmf (α * u) y ∂μ₁) * (∫ v, poissonPmf (β * v) y ∂μ₂))
        = (Real.sqrt (centralBinomWeight y) * Real.sqrt (centralBinomWeight y)) *
          ((∫ u, poissonPmf (α * u) y ∂μ₁) * (∫ v, poissonPmf (β * v) y ∂μ₂)) := by rw [hsq]
      _ = _ := by ring
  -- Apply `integral_tsum` / `hasSum_integral_of_dominated_convergence` via partial sums + MCT (or `lintegral_tsum`)!
  let G : ℝ × ℝ → ℝ := fun p =>
    (Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) +
      Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2))) / 2
  have hG_int : Integrable G (μ₁.prod μ₂) := by
    have hmeas : AEStronglyMeasurable G (μ₁.prod μ₂) := by
      dsimp [G]
      exact (by fun_prop : Continuous (fun p : ℝ × ℝ =>
        (Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) +
          Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2))) / 2)).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hmeas ?_
    filter_upwards with p
    dsimp [G]
    rw [abs_of_nonneg (by positivity)]
    have h1 : Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sqrt (α * p.1) - Real.sqrt (β * p.2))])
    have h2 : Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sqrt (α * p.1) + Real.sqrt (β * p.2))])
    linarith
  have hint_sum_aux : ∀ (s : Finset ℕ),
      Integrable (fun p : ℝ × ℝ => ∑ y ∈ s, K y p) (μ₁.prod μ₂) ∧
      ∫ p : ℝ × ℝ, (∑ y ∈ s, K y p) ∂(μ₁.prod μ₂) = ∑ y ∈ s, ∫ p : ℝ × ℝ, K y p ∂(μ₁.prod μ₂) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [integrable_zero]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hK_int a).add ih.1, by rw [integral_add (hK_int a) ih.1, ih.2]⟩
  -- Partial sums `S N p = ∑ y < N, K y p` converge a.e. to `G p` and are dominated by `1`!
  have hdom : Tendsto (fun N : ℕ => ∫ p : ℝ × ℝ, (∑ y ∈ Finset.range N, K y p) ∂(μ₁.prod μ₂))
      atTop (nhds (∫ p : ℝ × ℝ, G p ∂(μ₁.prod μ₂))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N
      exact (hint_sum_aux (Finset.range N)).1.aestronglyMeasurable
    · intro N
      filter_upwards [hae_prod] with p hp
      have hnn : ∀ y : ℕ, 0 ≤ K y p := fun y =>
        mul_nonneg (mul_nonneg (centralBinomWeight_pos y).le
          (poissonPmf_nonneg (mul_nonneg hα.le hp.1) y))
          (poissonPmf_nonneg (mul_nonneg hβ.le hp.2) y)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => hnn y)]
      have hs := hasSum_centralBinomWeight_poissonPmf (mul_nonneg hα.le hp.1) (mul_nonneg hβ.le hp.2)
      exact (hs.summable.sum_le_tsum (Finset.range N) (fun y _ => hnn y)).trans
        (tsum_centralBinomWeight_poissonPmf_le_one (mul_nonneg hα.le hp.1) (mul_nonneg hβ.le hp.2))
    · filter_upwards [hae_prod] with p hp
      have hs := hasSum_centralBinomWeight_poissonPmf (mul_nonneg hα.le hp.1) (mul_nonneg hβ.le hp.2)
      exact hs.tendsto_sum_nat
  have hsum_eq : ∀ N : ℕ, ∫ p : ℝ × ℝ, (∑ y ∈ Finset.range N, K y p) ∂(μ₁.prod μ₂) =
      ∑ y ∈ Finset.range N, weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp β μ₂ y := by
    intro N
    rw [(hint_sum_aux (Finset.range N)).2]
    exact Finset.sum_congr rfl fun y _ => hK_val y
  simp_rw [hsum_eq] at hdom
  have hterm_nn : ∀ y : ℕ, 0 ≤ weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp β μ₂ y := by
    intro y
    rw [← hK_val y]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_prod] with p hp
    exact mul_nonneg (mul_nonneg (centralBinomWeight_pos y).le
      (poissonPmf_nonneg (mul_nonneg hα.le hp.1) y))
      (poissonPmf_nonneg (mul_nonneg hβ.le hp.2) y)
  have hhasSum : HasSum (fun y : ℕ => weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp β μ₂ y)
      (∫ p : ℝ × ℝ, G p ∂(μ₁.prod μ₂)) :=
    hasSum_iff_tendsto_nat_of_nonneg hterm_nn _ |>.mpr hdom
  exact ⟨hhasSum.summable, hhasSum.tsum_eq⟩

/-- Exact Gaussian convolution inner product for two positive finite Borel measures on `[0, ∞)`:
    `√(4π) ∫ x, (φ * μ̃_{1,α})(x) (φ * μ̃_{2,β})(x) dx = ∫∫ (exp(-(√(αu)-√(βv))^2) + exp(-(√(αu)+√(βv))^2)) / 2 dμ₁ dμ₂`. -/
theorem evenGaussConvMeasure_inner_eq_kernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hsupp₁ : μ₁ (Iio 0) = 0) (hsupp₂ : μ₂ (Iio 0) = 0) :
    Integrable (fun x : ℝ => evenGaussConvMeasure α μ₁ x * evenGaussConvMeasure β μ₂ x) ∧
    Real.sqrt (4 * Real.pi) * (∫ x : ℝ, evenGaussConvMeasure α μ₁ x * evenGaussConvMeasure β μ₂ x) =
      ∫ p : ℝ × ℝ, ((Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) +
        Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2))) / 2) ∂(μ₁.prod μ₂) := by
  let f : ℝ × ℝ → ℝ → ℝ := fun p x =>
    (1 / 4 : ℝ) *
      ((gaussPdf (x - rootCoord (α * p.1)) + gaussPdf (x + rootCoord (α * p.1))) *
       (gaussPdf (x - rootCoord (β * p.2)) + gaussPdf (x + rootCoord (β * p.2))))
  have hint_gauss : ∀ r s : ℝ, Integrable (fun x : ℝ => gaussPdf (x - r) * gaussPdf (x - s)) := by
    intro r s
    have hbase : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hshift := hbase.comp_sub_right ((r + s) / 2)
    have hscaled := hshift.const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((r - s) ^ 2) / 4))
    refine hscaled.congr (Eventually.of_forall fun x => ?_)
    unfold gaussPdf
    have hexp : Real.exp (-((x - r) ^ 2) / 2) * Real.exp (-((x - s) ^ 2) / 2) =
        Real.exp (-((r - s) ^ 2) / 4) * Real.exp (-(1 : ℝ) * (x - (r + s) / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((r - s) ^ 2) / 4) * Real.exp (-(1 : ℝ) * (x - (r + s) / 2) ^ 2)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((r - s) ^ 2) / 4) * Real.exp (-(1 : ℝ) * (x - (r + s) / 2) ^ 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((x - r) ^ 2) / 2) * Real.exp (-((x - s) ^ 2) / 2)) := by rw [← hexp]
      _ = _ := by ring
  have hf_int_x : ∀ p : ℝ × ℝ, Integrable (f p) volume := by
    intro p
    have h1 := ((hint_gauss (rootCoord (α * p.1)) (rootCoord (β * p.2))).add
      (hint_gauss (rootCoord (α * p.1)) (-rootCoord (β * p.2)))).add
      ((hint_gauss (-rootCoord (α * p.1)) (rootCoord (β * p.2))).add
      (hint_gauss (-rootCoord (α * p.1)) (-rootCoord (β * p.2))))
    refine (h1.const_mul (1 / 4 : ℝ)).congr (Eventually.of_forall fun x => ?_)
    dsimp [f]; simp only [sub_neg_eq_add]; ring
  have hf_eval_x : ∀ p : ℝ × ℝ,
      ∫ x : ℝ, f p x =
        (Real.sqrt (4 * Real.pi))⁻¹ *
          ((Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) +
            Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2))) / 2) := by
    intro p
    have hexpand : ∀ x : ℝ, f p x = (1 / 4 : ℝ) *
        ((gaussPdf (x - rootCoord (α * p.1)) * gaussPdf (x - rootCoord (β * p.2)) +
          gaussPdf (x - rootCoord (α * p.1)) * gaussPdf (x - (-rootCoord (β * p.2)))) +
         (gaussPdf (x - (-rootCoord (α * p.1))) * gaussPdf (x - rootCoord (β * p.2)) +
          gaussPdf (x - (-rootCoord (α * p.1))) * gaussPdf (x - (-rootCoord (β * p.2))))) := by
      intro x; dsimp [f]; simp only [sub_neg_eq_add]; ring
    simp_rw [hexpand, integral_const_mul]
    have h1a : Integrable (fun a : ℝ =>
        gaussPdf (a - rootCoord (α * p.1)) * gaussPdf (a - rootCoord (β * p.2)) +
        gaussPdf (a - rootCoord (α * p.1)) * gaussPdf (a - -rootCoord (β * p.2))) :=
      (hint_gauss _ _).add (hint_gauss _ _)
    have h1b : Integrable (fun a : ℝ =>
        gaussPdf (a - -rootCoord (α * p.1)) * gaussPdf (a - rootCoord (β * p.2)) +
        gaussPdf (a - -rootCoord (α * p.1)) * gaussPdf (a - -rootCoord (β * p.2))) :=
      (hint_gauss _ _).add (hint_gauss _ _)
    rw [integral_add h1a h1b, integral_add (hint_gauss _ _) (hint_gauss _ _),
      integral_add (hint_gauss _ _) (hint_gauss _ _),
      integral_gaussPdf_mul_gaussPdf, integral_gaussPdf_mul_gaussPdf,
      integral_gaussPdf_mul_gaussPdf, integral_gaussPdf_mul_gaussPdf]
    have h1 : (rootCoord (α * p.1) - rootCoord (β * p.2)) ^ 2 / 4 =
        (Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2 := by unfold rootCoord; ring
    have h2 : (rootCoord (α * p.1) - -rootCoord (β * p.2)) ^ 2 / 4 =
        (Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2 := by unfold rootCoord; ring
    have h3 : (-rootCoord (α * p.1) - rootCoord (β * p.2)) ^ 2 / 4 =
        (Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2 := by unfold rootCoord; ring
    have h4 : (-rootCoord (α * p.1) - -rootCoord (β * p.2)) ^ 2 / 4 =
        (Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2 := by unfold rootCoord; ring
    rw [neg_div, neg_div, neg_div, neg_div, h1, h2, h3, h4]
    ring
  -- Check joint integrability of `f` on `(μ₁.prod μ₂).prod volume`
  have hf_prod_int : Integrable (Function.uncurry f) ((μ₁.prod μ₂).prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry f) ((μ₁.prod μ₂).prod volume) := by
      unfold Function.uncurry f gaussPdf rootCoord
      exact (by fun_prop : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        (1 / 4 : ℝ) *
          (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((q.2 - 2 * Real.sqrt (α * q.1.1)) ^ 2) / 2) +
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((q.2 + 2 * Real.sqrt (α * q.1.1)) ^ 2) / 2)) *
           ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((q.2 - 2 * Real.sqrt (β * q.1.2)) ^ 2) / 2) +
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((q.2 + 2 * Real.sqrt (β * q.1.2)) ^ 2) / 2))))).aestronglyMeasurable
    refine (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall hf_int_x, ?_⟩
    have hnorm : ∀ p : ℝ × ℝ, ∫ x : ℝ, ‖f p x‖ =
        (Real.sqrt (4 * Real.pi))⁻¹ *
          ((Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) +
            Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2))) / 2) := fun p => by
      rw [← hf_eval_x p]
      congr 1; ext x; apply Real.norm_of_nonneg
      dsimp [f]; unfold gaussPdf; positivity
    change Integrable (fun p : ℝ × ℝ => ∫ x : ℝ, ‖f p x‖) (μ₁.prod μ₂)
    simp_rw [hnorm]
    refine (integrable_const ((Real.sqrt (4 * Real.pi))⁻¹)).mono' ?_ ?_
    · exact (by fun_prop : Continuous (fun p : ℝ × ℝ =>
        (Real.sqrt (4 * Real.pi))⁻¹ *
          ((Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) +
            Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2))) / 2))).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (β * p.2)) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sqrt (α * p.1) - Real.sqrt (β * p.2))])
      have h2 : Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (β * p.2)) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sqrt (α * p.1) + Real.sqrt (β * p.2))])
      have hinv : 0 ≤ (Real.sqrt (4 * Real.pi))⁻¹ := by positivity
      nlinarith
  have hf_eval_p : ∀ x : ℝ, ∫ p : ℝ × ℝ, f p x ∂(μ₁.prod μ₂) =
      evenGaussConvMeasure α μ₁ x * evenGaussConvMeasure β μ₂ x := by
    intro x
    have h1 : ∀ p : ℝ × ℝ, f p x = (1 / 4 : ℝ) *
        ((gaussPdf (x - rootCoord (α * p.1)) + gaussPdf (x + rootCoord (α * p.1))) *
         (gaussPdf (x - rootCoord (β * p.2)) + gaussPdf (x + rootCoord (β * p.2)))) := fun _ => rfl
    simp_rw [h1, integral_const_mul]
    rw [integral_prod_mul
      (f := fun u : ℝ => gaussPdf (x - rootCoord (α * u)) + gaussPdf (x + rootCoord (α * u)))
      (g := fun v : ℝ => gaussPdf (x - rootCoord (β * v)) + gaussPdf (x + rootCoord (β * v)))]
    unfold evenGaussConvMeasure; ring
  have hint_x : Integrable (fun x : ℝ => evenGaussConvMeasure α μ₁ x * evenGaussConvMeasure β μ₂ x) := by
    have h := hf_prod_int.swap.integral_prod_left
    exact h.congr (Eventually.of_forall hf_eval_p)
  have hswap := integral_integral_swap hf_prod_int
  simp_rw [hf_eval_p, hf_eval_x] at hswap
  rw [integral_const_mul] at hswap
  refine ⟨hint_x, ?_⟩
  rw [← hswap, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-- Exact Plancherel identity for a positive finite Borel measure `μ` on `[0, ∞)` (eq. (12)):
    `(√(π α))⁻¹ ∫ ω, (μ̃^(ω))^2 exp(-ω^2 / α) dω = ∑' y, ((T_α μ)(y))^2`. -/
theorem evenFourierMeasure_plancherel_eq_kernel {α : ℝ} (hα : 0 < α)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hsupp₁ : μ₁ (Iio 0) = 0) (hsupp₂ : μ₂ (Iio 0) = 0) :
    Integrable (fun ω : ℝ => evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω *
        Real.exp (-(ω ^ 2) / α)) ∧
    (Real.sqrt (Real.pi * α))⁻¹ *
        (∫ ω : ℝ, evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω * Real.exp (-(ω ^ 2) / α)) =
      ∫ p : ℝ × ℝ, ((Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (α * p.2)) ^ 2)) +
        Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (α * p.2)) ^ 2))) / 2) ∂(μ₁.prod μ₂) := by
  let g : ℝ × ℝ → ℝ → ℝ := fun p ω =>
    Real.cos (ω * rootCoord p.1) * Real.cos (ω * rootCoord p.2) * Real.exp (-(ω ^ 2) / α)
  have hgauss_int : Integrable (fun ω : ℝ => Real.exp (-(ω ^ 2) / α)) volume := by
    have h := integrable_exp_neg_mul_sq (inv_pos.mpr hα)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    dsimp only
    congr 1; ring
  have hg_prod_int : Integrable (Function.uncurry g) ((μ₁.prod μ₂).prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry g) ((μ₁.prod μ₂).prod volume) := by
      unfold Function.uncurry g rootCoord
      exact (by fun_prop : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        Real.cos (q.2 * (2 * Real.sqrt q.1.1)) * Real.cos (q.2 * (2 * Real.sqrt q.1.2)) *
          Real.exp (-(q.2 ^ 2) / α))).aestronglyMeasurable
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ => (1 : ℝ) * Real.exp (-(q.2 ^ 2) / α))
        ((μ₁.prod μ₂).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hgauss_int
    refine hdom.mono' hmeas (Eventually.of_forall fun q => ?_)
    dsimp [Function.uncurry, g]
    rw [one_mul, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have h1 : |Real.cos (q.2 * rootCoord q.1.1)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : |Real.cos (q.2 * rootCoord q.1.2)| ≤ 1 := Real.abs_cos_le_one _
    have hprod : |Real.cos (q.2 * rootCoord q.1.1)| * |Real.cos (q.2 * rootCoord q.1.2)| ≤ 1 :=
      mul_le_one₀ h1 (abs_nonneg _) h2
    nlinarith [Real.exp_pos (-(q.2 ^ 2) / α)]
  have hg_eval_p : ∀ ω : ℝ, ∫ p : ℝ × ℝ, g p ω ∂(μ₁.prod μ₂) =
      evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω * Real.exp (-(ω ^ 2) / α) := by
    intro ω
    have h1 : ∀ p : ℝ × ℝ, g p ω =
        (Real.cos (ω * rootCoord p.1) * Real.cos (ω * rootCoord p.2)) * Real.exp (-(ω ^ 2) / α) :=
      fun _ => rfl
    simp_rw [h1, integral_mul_const]
    rw [integral_prod_mul (f := fun u : ℝ => Real.cos (ω * rootCoord u))
      (g := fun v : ℝ => Real.cos (ω * rootCoord v))]
    rfl
  have hg_eval_ω : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 →
      ∫ ω : ℝ, g p ω =
        Real.sqrt (Real.pi * α) *
          ((Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (α * p.2)) ^ 2)) +
            Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (α * p.2)) ^ 2))) / 2) := by
    intro p hp1 hp2
    have htrig : ∀ ω : ℝ, g p ω =
        (1 / 2 : ℝ) * (Real.cos ((rootCoord p.1 - rootCoord p.2) * ω) * Real.exp (-(ω ^ 2) / α) +
          Real.cos ((rootCoord p.1 + rootCoord p.2) * ω) * Real.exp (-(ω ^ 2) / α)) := by
      intro ω
      dsimp [g]
      have hc := Real.cos_sub (ω * rootCoord p.1) (ω * rootCoord p.2)
      have ha := Real.cos_add (ω * rootCoord p.1) (ω * rootCoord p.2)
      have hsub : ω * rootCoord p.1 - ω * rootCoord p.2 = (rootCoord p.1 - rootCoord p.2) * ω := by ring
      have hadd : ω * rootCoord p.1 + ω * rootCoord p.2 = (rootCoord p.1 + rootCoord p.2) * ω := by ring
      rw [hsub] at hc; rw [hadd] at ha
      rw [hc, ha]; ring
    have hint_cos : ∀ d : ℝ, Integrable (fun ω : ℝ => Real.cos (d * ω) * Real.exp (-(ω ^ 2) / α)) := by
      intro d
      refine hgauss_int.mono' (by fun_prop : Continuous (fun ω : ℝ => Real.cos (d * ω) * Real.exp (-(ω ^ 2) / α))).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.abs_cos_le_one (d * ω), Real.exp_pos (-(ω ^ 2) / α)]
    simp_rw [htrig]
    rw [integral_const_mul, integral_add (hint_cos _) (hint_cos _),
      integral_cos_mul_exp_neg_sq_div hα, integral_cos_mul_exp_neg_sq_div hα]
    have h1 : -α * (rootCoord p.1 - rootCoord p.2) ^ 2 / 4 =
        -((Real.sqrt (α * p.1) - Real.sqrt (α * p.2)) ^ 2) := by
      unfold rootCoord
      rw [Real.sqrt_mul hα.le, Real.sqrt_mul hα.le]
      have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      nlinarith
    have h2 : -α * (rootCoord p.1 + rootCoord p.2) ^ 2 / 4 =
        -((Real.sqrt (α * p.1) + Real.sqrt (α * p.2)) ^ 2) := by
      unfold rootCoord
      rw [Real.sqrt_mul hα.le, Real.sqrt_mul hα.le]
      have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      nlinarith
    rw [h1, h2]; ring
  have hint_ω : Integrable (fun ω : ℝ => evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω *
      Real.exp (-(ω ^ 2) / α)) := by
    have h := hg_prod_int.swap.integral_prod_left
    exact h.congr (Eventually.of_forall hg_eval_p)
  have hswap := integral_integral_swap hg_prod_int
  simp_rw [hg_eval_p] at hswap
  have hae₁ : ∀ᵐ u ∂μ₁, 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simp only [Set.mem_setOf_eq, not_le] at hu; exact hu) hsupp₁
  have hae₂ : ∀ᵐ v ∂μ₂, 0 ≤ v := by
    rw [ae_iff]; exact measure_mono_null (fun v hv => by simp only [Set.mem_setOf_eq, not_le] at hv; exact hv) hsupp₂
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hae₁).and (Measure.quasiMeasurePreserving_snd.ae hae₂)
  have hcongr : ∫ p : ℝ × ℝ, (∫ ω : ℝ, g p ω) ∂(μ₁.prod μ₂) =
      Real.sqrt (Real.pi * α) *
        ∫ p : ℝ × ℝ, ((Real.exp (-((Real.sqrt (α * p.1) - Real.sqrt (α * p.2)) ^ 2)) +
          Real.exp (-((Real.sqrt (α * p.1) + Real.sqrt (α * p.2)) ^ 2))) / 2) ∂(μ₁.prod μ₂) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_prod] with p hp
    exact hg_eval_ω p hp.1 hp.2
  rw [hcongr] at hswap
  refine ⟨hint_ω, ?_⟩
  rw [← hswap, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-! ### Part 3: General Finite Signed Borel Measures (`SignedMeasure ℝ`) -/

/-- Weighted Poisson operator `(T_α σ)(y)` for a finite signed Borel measure `σ` via Jordan decomposition. -/
noncomputable def weightedPoissonSignedOp (α : ℝ) (σ : SignedMeasure ℝ) (y : ℕ) : ℝ :=
  weightedPoissonMeasureOp α σ.toJordanDecomposition.posPart y -
    weightedPoissonMeasureOp α σ.toJordanDecomposition.negPart y

/-- Even root-coordinate Gaussian convolution `(φ * σ̃_α)(x)` for a finite signed Borel measure `σ`. -/
noncomputable def evenGaussConvSigned (α : ℝ) (σ : SignedMeasure ℝ) (x : ℝ) : ℝ :=
  evenGaussConvMeasure α σ.toJordanDecomposition.posPart x -
    evenGaussConvMeasure α σ.toJordanDecomposition.negPart x

/-- Even root-coordinate Fourier transform `σ̃^(ω)` for a finite signed Borel measure `σ`. -/
noncomputable def evenFourierSigned (σ : SignedMeasure ℝ) (ω : ℝ) : ℝ :=
  evenFourierMeasure σ.toJordanDecomposition.posPart ω -
    evenFourierMeasure σ.toJordanDecomposition.negPart ω

/-- **Lemma 3 (General Signed-Measure Unitary Equivalence, eq. (11)):**
    For all finite signed Borel measures `σ₁, σ₂` on `[0, ∞)` and all `α, β > 0`:
    1. `T_α σ₁ ∈ ℓ²(ℕ)` (and `T_β σ₂ ∈ ℓ²(ℕ)`),
    2. `∑' y, (T_α σ₁)(y) (T_β σ₂)(y) = √(4π) ∫ x, (φ * σ̃_{1,α})(x) (φ * σ̃_{2,β})(x) dx`. -/
theorem weightedPoissonSignedOp_inner_eq_evenGaussConvSigned {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (σ₁ σ₂ : SignedMeasure ℝ)
    (h1p : σ₁.toJordanDecomposition.posPart (Iio 0) = 0)
    (h1n : σ₁.toJordanDecomposition.negPart (Iio 0) = 0)
    (h2p : σ₂.toJordanDecomposition.posPart (Iio 0) = 0)
    (h2n : σ₂.toJordanDecomposition.negPart (Iio 0) = 0) :
    Summable (fun y : ℕ => weightedPoissonSignedOp α σ₁ y * weightedPoissonSignedOp β σ₂ y) ∧
    (∑' y : ℕ, weightedPoissonSignedOp α σ₁ y * weightedPoissonSignedOp β σ₂ y) =
      Real.sqrt (4 * Real.pi) *
        ∫ x : ℝ, evenGaussConvSigned α σ₁ x * evenGaussConvSigned β σ₂ x := by
  set μ₁p := σ₁.toJordanDecomposition.posPart
  set μ₁n := σ₁.toJordanDecomposition.negPart
  set μ₂p := σ₂.toJordanDecomposition.posPart
  set μ₂n := σ₂.toJordanDecomposition.negPart
  have hpp := weightedPoissonMeasureOp_inner_eq_kernel hα hβ μ₁p μ₂p h1p h2p
  have hpn := weightedPoissonMeasureOp_inner_eq_kernel hα hβ μ₁p μ₂n h1p h2n
  have hnp := weightedPoissonMeasureOp_inner_eq_kernel hα hβ μ₁n μ₂p h1n h2p
  have hnn := weightedPoissonMeasureOp_inner_eq_kernel hα hβ μ₁n μ₂n h1n h2n
  have gpp := evenGaussConvMeasure_inner_eq_kernel hα hβ μ₁p μ₂p h1p h2p
  have gpn := evenGaussConvMeasure_inner_eq_kernel hα hβ μ₁p μ₂n h1p h2n
  have gnp := evenGaussConvMeasure_inner_eq_kernel hα hβ μ₁n μ₂p h1n h2p
  have gnn := evenGaussConvMeasure_inner_eq_kernel hα hβ μ₁n μ₂n h1n h2n
  have hterm : ∀ y : ℕ, weightedPoissonSignedOp α σ₁ y * weightedPoissonSignedOp β σ₂ y =
      (weightedPoissonMeasureOp α μ₁p y * weightedPoissonMeasureOp β μ₂p y -
       weightedPoissonMeasureOp α μ₁p y * weightedPoissonMeasureOp β μ₂n y) -
      (weightedPoissonMeasureOp α μ₁n y * weightedPoissonMeasureOp β μ₂p y -
       weightedPoissonMeasureOp α μ₁n y * weightedPoissonMeasureOp β μ₂n y) := fun y => by
    unfold weightedPoissonSignedOp; ring
  have hsum : Summable (fun y : ℕ => weightedPoissonSignedOp α σ₁ y * weightedPoissonSignedOp β σ₂ y) := by
    simp_rw [hterm]
    exact (hpp.1.sub hpn.1).sub (hnp.1.sub hnn.1)
  refine ⟨hsum, ?_⟩
  simp_rw [hterm]
  rw [(hpp.1.sub hpn.1).tsum_sub (hnp.1.sub hnn.1), hpp.1.tsum_sub hpn.1, hnp.1.tsum_sub hnn.1,
    hpp.2, hpn.2, hnp.2, hnn.2, ← gpp.2, ← gpn.2, ← gnp.2, ← gnn.2]
  have hgx : ∀ x : ℝ, evenGaussConvSigned α σ₁ x * evenGaussConvSigned β σ₂ x =
      (evenGaussConvMeasure α μ₁p x * evenGaussConvMeasure β μ₂p x -
       evenGaussConvMeasure α μ₁p x * evenGaussConvMeasure β μ₂n x) -
      (evenGaussConvMeasure α μ₁n x * evenGaussConvMeasure β μ₂p x -
       evenGaussConvMeasure α μ₁n x * evenGaussConvMeasure β μ₂n x) := fun x => by
    unfold evenGaussConvSigned; ring
  simp_rw [hgx]
  have hi1 := integral_sub (gpp.1.sub gpn.1) (gnp.1.sub gnn.1)
  have hi2 := integral_sub gpp.1 gpn.1
  have hi3 := integral_sub gnp.1 gnn.1
  dsimp only [Pi.sub_apply] at hi1 hi2 hi3
  rw [hi1, hi2, hi3]
  ring

/-- **Lemma 3 (General Signed-Measure Plancherel Identity, eq. (12)):**
    For any finite signed Borel measure `σ` on `[0, ∞)` and any `α > 0`:
    `∑' y, ((T_α σ)(y))^2 = (√(π α))⁻¹ ∫ ω, (σ̃^(ω))^2 exp(-ω^2 / α) dω`. -/
theorem weightedPoissonSignedOp_l2_eq_plancherel {α : ℝ} (hα : 0 < α)
    (σ : SignedMeasure ℝ)
    (hp : σ.toJordanDecomposition.posPart (Iio 0) = 0)
    (hn : σ.toJordanDecomposition.negPart (Iio 0) = 0) :
    Summable (fun y : ℕ => (weightedPoissonSignedOp α σ y) ^ 2) ∧
    (∑' y : ℕ, (weightedPoissonSignedOp α σ y) ^ 2) =
      (Real.sqrt (Real.pi * α))⁻¹ *
        ∫ ω : ℝ, (evenFourierSigned σ ω) ^ 2 * Real.exp (-(ω ^ 2) / α) := by
  set μp := σ.toJordanDecomposition.posPart
  set μn := σ.toJordanDecomposition.negPart
  have hpp := weightedPoissonMeasureOp_inner_eq_kernel hα hα μp μp hp hp
  have hpn := weightedPoissonMeasureOp_inner_eq_kernel hα hα μp μn hp hn
  have hnp := weightedPoissonMeasureOp_inner_eq_kernel hα hα μn μp hn hp
  have hnn := weightedPoissonMeasureOp_inner_eq_kernel hα hα μn μn hn hn
  have fpp := evenFourierMeasure_plancherel_eq_kernel hα μp μp hp hp
  have fpn := evenFourierMeasure_plancherel_eq_kernel hα μp μn hp hn
  have fnp := evenFourierMeasure_plancherel_eq_kernel hα μn μp hn hp
  have fnn := evenFourierMeasure_plancherel_eq_kernel hα μn μn hn hn
  have hterm : ∀ y : ℕ, (weightedPoissonSignedOp α σ y) ^ 2 =
      (weightedPoissonMeasureOp α μp y * weightedPoissonMeasureOp α μp y -
       weightedPoissonMeasureOp α μp y * weightedPoissonMeasureOp α μn y) -
      (weightedPoissonMeasureOp α μn y * weightedPoissonMeasureOp α μp y -
       weightedPoissonMeasureOp α μn y * weightedPoissonMeasureOp α μn y) := fun y => by
    unfold weightedPoissonSignedOp; ring
  have hsum : Summable (fun y : ℕ => (weightedPoissonSignedOp α σ y) ^ 2) := by
    simp_rw [hterm]
    exact (hpp.1.sub hpn.1).sub (hnp.1.sub hnn.1)
  refine ⟨hsum, ?_⟩
  simp_rw [hterm]
  rw [(hpp.1.sub hpn.1).tsum_sub (hnp.1.sub hnn.1), hpp.1.tsum_sub hpn.1, hnp.1.tsum_sub hnn.1,
    hpp.2, hpn.2, hnp.2, hnn.2, ← fpp.2, ← fpn.2, ← fnp.2, ← fnn.2]
  have hfw : ∀ ω : ℝ, (evenFourierSigned σ ω) ^ 2 * Real.exp (-(ω ^ 2) / α) =
      (evenFourierMeasure μp ω * evenFourierMeasure μp ω * Real.exp (-(ω ^ 2) / α) -
       evenFourierMeasure μp ω * evenFourierMeasure μn ω * Real.exp (-(ω ^ 2) / α)) -
      (evenFourierMeasure μn ω * evenFourierMeasure μp ω * Real.exp (-(ω ^ 2) / α) -
       evenFourierMeasure μn ω * evenFourierMeasure μn ω * Real.exp (-(ω ^ 2) / α)) := fun ω => by
    unfold evenFourierSigned; ring
  simp_rw [hfw]
  have hi1 := integral_sub (fpp.1.sub fpn.1) (fnp.1.sub fnn.1)
  have hi2 := integral_sub fpp.1 fpn.1
  have hi3 := integral_sub fnp.1 fnn.1
  dsimp only [Pi.sub_apply] at hi1 hi2 hi3
  rw [hi1, hi2, hi3]
  ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
