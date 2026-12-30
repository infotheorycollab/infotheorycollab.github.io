/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessRatios

/-!
# Theorem 2 (Part 2): Positive-Measure-Difference Unitary/Plancherel & Conjugated Sequences `W_±`

Constructs the bulk-restricted reference measure `ρ_B`, Gamma-weighted measures `ν_θ = χ_θ^{1/2} σ`
and `χ_θ σ` as pairs of finite positive Borel measures on `[λ₀, B]`, and the conjugated sequences
`W_-(y), W_+(y)` of eq. (13) of `paper/poisson-channel-support-bounds/main.tex`:
1. Direct positive-measure-difference unitary equivalence and Plancherel identity
   (avoiding `SignedMeasure` / Jordan decomposition boilerplate).
2. Exact pointwise conjugation `W_-(y) = A(y) (T_{α_-} ν_θ)(y - k)` and
   `W_+(y) = A(y) (T_{α_+} ν_θ)(y + k)` on `0.01 B ≤ y ≤ 4 B` (eq. (14)).
3. Exact cancellation inner product `∑' y, W_-(y) W_+(y) = √(4π) ∫ (φ * σ̃)(φ * (ψ_θ σ̃)) dx` (eq. (20)).
4. Plancherel norm comparison `‖W_±‖² ≤ (5/4) √(4π) ‖F_0‖² + C` (eq. (19)).
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Positive-Measure-Difference Unitary Equivalence and Plancherel -/

/-- Unitary equivalence for differences of finite positive Borel measures on `[0, ∞)`. -/
theorem weightedPoissonMeasureDiff_inner_eq_gauss {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hμ₁ : μ₁ (Iio 0) = 0) (hμ₂ : μ₂ (Iio 0) = 0)
    (hν₁ : ν₁ (Iio 0) = 0) (hν₂ : ν₂ (Iio 0) = 0) :
    Summable (fun y : ℕ =>
      (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) *
      (weightedPoissonMeasureOp β ν₁ y - weightedPoissonMeasureOp β ν₂ y)) ∧
    Integrable (fun x : ℝ =>
      (evenGaussConvMeasure α μ₁ x - evenGaussConvMeasure α μ₂ x) *
      (evenGaussConvMeasure β ν₁ x - evenGaussConvMeasure β ν₂ x)) ∧
    (∑' y : ℕ,
      (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) *
      (weightedPoissonMeasureOp β ν₁ y - weightedPoissonMeasureOp β ν₂ y)) =
      Real.sqrt (4 * Real.pi) *
        ∫ x : ℝ,
          (evenGaussConvMeasure α μ₁ x - evenGaussConvMeasure α μ₂ x) *
          (evenGaussConvMeasure β ν₁ x - evenGaussConvMeasure β ν₂ x) := by
  have h11 := weightedPoissonMeasureOp_inner_eq_kernel hα hβ μ₁ ν₁ hμ₁ hν₁
  have h12 := weightedPoissonMeasureOp_inner_eq_kernel hα hβ μ₁ ν₂ hμ₁ hν₂
  have h21 := weightedPoissonMeasureOp_inner_eq_kernel hα hβ μ₂ ν₁ hμ₂ hν₁
  have h22 := weightedPoissonMeasureOp_inner_eq_kernel hα hβ μ₂ ν₂ hμ₂ hν₂
  have g11 := evenGaussConvMeasure_inner_eq_kernel hα hβ μ₁ ν₁ hμ₁ hν₁
  have g12 := evenGaussConvMeasure_inner_eq_kernel hα hβ μ₁ ν₂ hμ₁ hν₂
  have g21 := evenGaussConvMeasure_inner_eq_kernel hα hβ μ₂ ν₁ hμ₂ hν₁
  have g22 := evenGaussConvMeasure_inner_eq_kernel hα hβ μ₂ ν₂ hμ₂ hν₂
  have hterm : ∀ y : ℕ,
      (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) *
      (weightedPoissonMeasureOp β ν₁ y - weightedPoissonMeasureOp β ν₂ y) =
      (weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp β ν₁ y -
       weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp β ν₂ y) -
      (weightedPoissonMeasureOp α μ₂ y * weightedPoissonMeasureOp β ν₁ y -
       weightedPoissonMeasureOp α μ₂ y * weightedPoissonMeasureOp β ν₂ y) := fun y => by ring
  have hgx : ∀ x : ℝ,
      (evenGaussConvMeasure α μ₁ x - evenGaussConvMeasure α μ₂ x) *
      (evenGaussConvMeasure β ν₁ x - evenGaussConvMeasure β ν₂ x) =
      (evenGaussConvMeasure α μ₁ x * evenGaussConvMeasure β ν₁ x -
       evenGaussConvMeasure α μ₁ x * evenGaussConvMeasure β ν₂ x) -
      (evenGaussConvMeasure α μ₂ x * evenGaussConvMeasure β ν₁ x -
       evenGaussConvMeasure α μ₂ x * evenGaussConvMeasure β ν₂ x) := fun x => by ring
  have hsum : Summable (fun y : ℕ =>
      (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) *
      (weightedPoissonMeasureOp β ν₁ y - weightedPoissonMeasureOp β ν₂ y)) := by
    simp_rw [hterm]; exact (h11.1.sub h12.1).sub (h21.1.sub h22.1)
  have hint : Integrable (fun x : ℝ =>
      (evenGaussConvMeasure α μ₁ x - evenGaussConvMeasure α μ₂ x) *
      (evenGaussConvMeasure β ν₁ x - evenGaussConvMeasure β ν₂ x)) := by
    simp_rw [hgx]; exact (g11.1.sub g12.1).sub (g21.1.sub g22.1)
  refine ⟨hsum, hint, ?_⟩
  simp_rw [hterm, hgx]
  rw [(h11.1.sub h12.1).tsum_sub (h21.1.sub h22.1), h11.1.tsum_sub h12.1, h21.1.tsum_sub h22.1,
    h11.2, h12.2, h21.2, h22.2, ← g11.2, ← g12.2, ← g21.2, ← g22.2]
  have hi1 := integral_sub (g11.1.sub g12.1) (g21.1.sub g22.1)
  have hi2 := integral_sub g11.1 g12.1
  have hi3 := integral_sub g21.1 g22.1
  dsimp only [Pi.sub_apply] at hi1 hi2 hi3
  rw [hi1, hi2, hi3]; ring

/-- Plancherel identity for differences of finite positive Borel measures on `[0, ∞)`. -/
theorem weightedPoissonMeasureDiff_l2_eq_plancherel {α : ℝ} (hα : 0 < α)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ (Iio 0) = 0) (hμ₂ : μ₂ (Iio 0) = 0) :
    Summable (fun y : ℕ => (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) ^ 2) ∧
    Integrable (fun ω : ℝ => (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 * Real.exp (-(ω ^ 2) / α)) ∧
    (∑' y : ℕ, (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) ^ 2) =
      (Real.sqrt (Real.pi * α))⁻¹ *
        ∫ ω : ℝ, (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 * Real.exp (-(ω ^ 2) / α) := by
  have h11 := weightedPoissonMeasureOp_inner_eq_kernel hα hα μ₁ μ₁ hμ₁ hμ₁
  have h12 := weightedPoissonMeasureOp_inner_eq_kernel hα hα μ₁ μ₂ hμ₁ hμ₂
  have h21 := weightedPoissonMeasureOp_inner_eq_kernel hα hα μ₂ μ₁ hμ₂ hμ₁
  have h22 := weightedPoissonMeasureOp_inner_eq_kernel hα hα μ₂ μ₂ hμ₂ hμ₂
  have f11 := evenFourierMeasure_plancherel_eq_kernel hα μ₁ μ₁ hμ₁ hμ₁
  have f12 := evenFourierMeasure_plancherel_eq_kernel hα μ₁ μ₂ hμ₁ hμ₂
  have f21 := evenFourierMeasure_plancherel_eq_kernel hα μ₂ μ₁ hμ₂ hμ₁
  have f22 := evenFourierMeasure_plancherel_eq_kernel hα μ₂ μ₂ hμ₂ hμ₂
  have hterm : ∀ y : ℕ,
      (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) ^ 2 =
      (weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp α μ₁ y -
       weightedPoissonMeasureOp α μ₁ y * weightedPoissonMeasureOp α μ₂ y) -
      (weightedPoissonMeasureOp α μ₂ y * weightedPoissonMeasureOp α μ₁ y -
       weightedPoissonMeasureOp α μ₂ y * weightedPoissonMeasureOp α μ₂ y) := fun y => by ring
  have hfw : ∀ ω : ℝ,
      (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 * Real.exp (-(ω ^ 2) / α) =
      (evenFourierMeasure μ₁ ω * evenFourierMeasure μ₁ ω * Real.exp (-(ω ^ 2) / α) -
       evenFourierMeasure μ₁ ω * evenFourierMeasure μ₂ ω * Real.exp (-(ω ^ 2) / α)) -
      (evenFourierMeasure μ₂ ω * evenFourierMeasure μ₁ ω * Real.exp (-(ω ^ 2) / α) -
       evenFourierMeasure μ₂ ω * evenFourierMeasure μ₂ ω * Real.exp (-(ω ^ 2) / α)) := fun ω => by ring
  have hsum : Summable (fun y : ℕ =>
      (weightedPoissonMeasureOp α μ₁ y - weightedPoissonMeasureOp α μ₂ y) ^ 2) := by
    simp_rw [hterm]; exact (h11.1.sub h12.1).sub (h21.1.sub h22.1)
  have hint : Integrable (fun ω : ℝ =>
      (evenFourierMeasure μ₁ ω - evenFourierMeasure μ₂ ω) ^ 2 * Real.exp (-(ω ^ 2) / α)) := by
    simp_rw [hfw]; exact (f11.1.sub f12.1).sub (f21.1.sub f22.1)
  refine ⟨hsum, hint, ?_⟩
  simp_rw [hterm, hfw]
  rw [(h11.1.sub h12.1).tsum_sub (h21.1.sub h22.1), h11.1.tsum_sub h12.1, h21.1.tsum_sub h22.1,
    h11.2, h12.2, h21.2, h22.2, ← f11.2, ← f12.2, ← f21.2, ← f22.2]
  have hi1 := integral_sub (f11.1.sub f12.1) (f21.1.sub f22.1)
  have hi2 := integral_sub f11.1 f12.1
  have hi3 := integral_sub f21.1 f22.1
  dsimp only [Pi.sub_apply] at hi1 hi2 hi3
  rw [hi1, hi2, hi3]; ring

/-! ## 2. Bulk Reference Measure, Gamma-Weighted Measures, and `W_±` -/

/-- Bulk-restricted digamma mixing measure `ρ_B = 1_{[λ₀, B]} ρ`. -/
noncomputable def rhoBulk (hρ : DigammaInfDivInput) (lam₀ B : ℝ) : Measure ℝ :=
  (digammaMeasure hρ).restrict (Icc lam₀ B)

/-- Half-weighted reference measure `χ_θ^{1/2} ρ_B`. -/
noncomputable def rhoBulkHalf (hρ : DigammaInfDivInput) (lam₀ B θ : ℝ) : Measure ℝ :=
  (rhoBulk hρ lam₀ B).withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)))

/-- Full-weighted reference measure `χ_θ ρ_B`. -/
noncomputable def rhoBulkFull (hρ : DigammaInfDivInput) (lam₀ B θ : ℝ) : Measure ℝ :=
  (rhoBulk hρ lam₀ B).withDensity (fun u => ENNReal.ofReal (canonGammaInput θ B u))

/-- Half-weighted optimal input measure `χ_θ^{1/2} v_A`. -/
noncomputable def rescaledInputHalf {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) (θ : ℝ) : Measure ℝ :=
  opt.rescaledInput.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ (A + lam₀) u)))

/-- Full-weighted optimal input measure `χ_θ v_A`. -/
noncomputable def rescaledInputFull {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) (θ : ℝ) : Measure ℝ :=
  opt.rescaledInput.withDensity (fun u => ENNReal.ofReal (canonGammaInput θ (A + lam₀) u))

lemma rhoBulk_isFiniteMeasure (hρ : DigammaInfDivInput) {lam₀ B : ℝ} (hlam : 0 ≤ lam₀) (_hB : lam₀ ≤ B) :
    IsFiniteMeasure (rhoBulk hρ lam₀ B) := by
  constructor
  rw [rhoBulk, Measure.restrict_apply_univ]
  exact (measure_mono (Set.Icc_subset_Icc hlam le_rfl)).trans_lt (digammaMeasure_Icc_lt_top hρ B)

lemma rhoBulk_Iio_zero (hρ : DigammaInfDivInput) {lam₀ B : ℝ} (hlam : 0 ≤ lam₀) :
    rhoBulk hρ lam₀ B (Iio 0) = 0 := by
  rw [rhoBulk, Measure.restrict_apply measurableSet_Iio]
  have hdisj : Iio (0 : ℝ) ∩ Icc lam₀ B = ∅ := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  rw [hdisj, measure_empty]

lemma rescaledInput_isFiniteMeasure {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) :
    IsFiniteMeasure opt.rescaledInput := by
  constructor
  unfold ShamaiOptimizer.rescaledInput
  have haux : ∀ s : Finset (Fin opt.k),
      (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀)) univ < ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨by simp, ih⟩
  exact haux Finset.univ

lemma rescaledInput_Iio_zero {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (opt : ShamaiOptimizer lam₀ A) :
    opt.rescaledInput (Iio 0) = 0 := by
  unfold ShamaiOptimizer.rescaledInput
  have haux : ∀ s : Finset (Fin opt.k),
      (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀)) (Iio 0) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hu : 0 ≤ opt.pts a + lam₀ := add_nonneg (opt.pts_mem a).1 hlam
      simp [Measure.dirac_apply' _ measurableSet_Iio, hu]
  exact haux Finset.univ

lemma measurable_canonGammaInput (θ B : ℝ) : Measurable (canonGammaInput θ B) := by
  unfold canonGammaInput gammaInputWeight; fun_prop

lemma canonGammaInput_le_exp_diag {θ B u : ℝ} (hθ : 0 < θ) (hB : 0 < B) (hu : 0 ≤ u) :
    canonGammaInput θ B u ≤ Real.exp (2 * (gammaWeightK B : ℝ) * gammaWeightH θ θ) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · unfold canonGammaInput gammaInputWeight
    rcases Nat.eq_zero_or_pos (gammaWeightK B) with hk0 | hk_pos
    · rw [hk0]; simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, pow_zero, mul_one]
      unfold gammaNormC gammaParam; rw [hk0]; simp
    · rw [zero_pow (by omega), mul_zero]; exact (Real.exp_pos _).le
  · rw [canonGammaInput_eq_exp_H hθ hB hu_pos]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (gammaWeightH_le_diag hθ (div_pos hu_pos hB)) (by positivity))

lemma withDensity_isFiniteMeasure_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ᵐ u ∂μ, f u ≤ M) :
    IsFiniteMeasure (μ.withDensity (fun u => ENNReal.ofReal (f u))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ u, ENNReal.ofReal (f u) ∂μ ≤ ∫⁻ _u, ENNReal.ofReal M ∂μ :=
    lintegral_mono_ae (hf_le.mono fun u hu => ENNReal.ofReal_le_ofReal hu)
  rw [lintegral_const] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))

lemma withDensity_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) (f : ℝ → ENNReal) :
    μ.withDensity f (Iio 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iio]
  have : μ.restrict (Iio 0) = 0 := Measure.restrict_eq_zero.mpr hμ
  rw [this, lintegral_zero_measure]

/-- Conjugated sequence `W_-(y)` (eq. (13) of `main.tex`). -/
noncomputable def WMinus (hρ : DigammaInfDivInput) {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A)
    (θ : ℝ) (y : ℕ) : ℝ :=
  Real.sqrt (matchedOutputWeight θ (A + lam₀) y * centralBinomWeight y) *
    (∫ u : ℝ, poissonPmf u y ∂(rhoBulk hρ lam₀ (A + lam₀)) -
     ∫ u : ℝ, poissonPmf u y ∂opt.rescaledInput)

/-- Conjugated sequence `W_+(y)` (eq. (13) of `main.tex`). -/
noncomputable def WPlus (hρ : DigammaInfDivInput) {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A)
    (θ : ℝ) (y : ℕ) : ℝ :=
  Real.sqrt (centralBinomWeight y / matchedOutputWeight θ (A + lam₀) y) *
    (∫ u : ℝ, poissonPmf u y ∂(rhoBulkFull hρ lam₀ (A + lam₀) θ) -
     ∫ u : ℝ, poissonPmf u y ∂(rescaledInputFull opt θ))

lemma matchedOutputWeight_pos {θ B : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 9 ≤ B) (y : ℕ) : 0 < matchedOutputWeight θ B y := by
  have hB_pos : 0 < B := by positivity
  unfold matchedOutputWeight
  split_ifs with h1 h2
  · exact zero_lt_one
  · have hnot1 : (1 / 100 : ℝ) * B ≤ (y : ℝ) := not_lt.mp h1
    have hb := (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB hnot1 h2).1
    exact gammaOutputWeight_pos (gammaNormC_pos hB_pos) hb.2.2.1 (by linarith [hb.2.2.2]) _ y
  · exact Real.exp_pos _

/-- Exact cancellation inner product `⟨W_-, W_+⟩ = √(4π) ∫ (φ * σ̃)(φ * (ψ_θ σ̃)) dx` (eq. (20)). -/
theorem WMinus_WPlus_inner_eq_gauss (hρ : DigammaInfDivInput) {lam₀ A θ : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 9 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) :
    let B := A + lam₀
    Summable (fun y : ℕ => WMinus hρ opt θ y * WPlus hρ opt θ y) ∧
    (∑' y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y) =
      Real.sqrt (4 * Real.pi) *
        ∫ x : ℝ,
          (evenGaussConvMeasure 1 (rhoBulk hρ lam₀ B) x - evenGaussConvMeasure 1 opt.rescaledInput x) *
          (evenGaussConvMeasure 1 (rhoBulkFull hρ lam₀ B θ) x - evenGaussConvMeasure 1 (rescaledInputFull opt θ) x) := by
  intro B
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hθ_pos : 0 < θ := by linarith
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : rhoBulk hρ lam₀ B (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ2 : opt.rescaledInput (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hae1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), canonGammaInput θ B u ≤ Real.exp (2 * (gammaWeightK B : ℝ) * gammaWeightH θ θ) := by
    have hnn : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u := by
      rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ1
    exact hnn.mono fun u hu => canonGammaInput_le_exp_diag hθ_pos hB_pos hu
  have hae2 : ∀ᵐ u ∂opt.rescaledInput, canonGammaInput θ B u ≤ Real.exp (2 * (gammaWeightK B : ℝ) * gammaWeightH θ θ) := by
    have hnn : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u := by
      rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ2
    exact hnn.mono fun u hu => canonGammaInput_le_exp_diag hθ_pos hB_pos hu
  haveI : IsFiniteMeasure (rhoBulkFull hρ lam₀ B θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le hae1
  haveI : IsFiniteMeasure (rescaledInputFull opt θ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_pos _).le hae2
  have hν1 : rhoBulkFull hρ lam₀ B θ (Iio 0) = 0 := withDensity_Iio_zero hμ1 _
  have hν2 : rescaledInputFull opt θ (Iio 0) = 0 := withDensity_Iio_zero hμ2 _
  have hmain := weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos
    (rhoBulk hρ lam₀ B) opt.rescaledInput (rhoBulkFull hρ lam₀ B θ) (rescaledInputFull opt θ)
    hμ1 hμ2 hν1 hν2
  have hpt : ∀ y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y =
      (weightedPoissonMeasureOp 1 (rhoBulk hρ lam₀ B) y - weightedPoissonMeasureOp 1 opt.rescaledInput y) *
      (weightedPoissonMeasureOp 1 (rhoBulkFull hρ lam₀ B θ) y - weightedPoissonMeasureOp 1 (rescaledInputFull opt θ) y) := by
    intro y
    unfold WMinus WPlus weightedPoissonMeasureOp
    simp only [one_mul]
    have hchi_pos : 0 < matchedOutputWeight θ B y := matchedOutputWeight_pos hθ1 hθ2 hB y
    have hw_pos : 0 < centralBinomWeight y := centralBinomWeight_pos y
    have hsqrt_cancel :
        Real.sqrt (matchedOutputWeight θ B y * centralBinomWeight y) *
          Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) =
        Real.sqrt (centralBinomWeight y) * Real.sqrt (centralBinomWeight y) := by
      rw [Real.sqrt_mul hchi_pos.le, Real.sqrt_div hw_pos.le]
      have hne : Real.sqrt (matchedOutputWeight θ B y) ≠ 0 := (Real.sqrt_pos.mpr hchi_pos).ne'
      field_simp
    calc Real.sqrt (matchedOutputWeight θ B y * centralBinomWeight y) *
            (∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B - ∫ u, poissonPmf u y ∂opt.rescaledInput) *
            (Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) *
              (∫ u, poissonPmf u y ∂rhoBulkFull hρ lam₀ B θ - ∫ u, poissonPmf u y ∂rescaledInputFull opt θ))
        = (Real.sqrt (matchedOutputWeight θ B y * centralBinomWeight y) *
            Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y)) *
            ((∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B - ∫ u, poissonPmf u y ∂opt.rescaledInput) *
              (∫ u, poissonPmf u y ∂rhoBulkFull hρ lam₀ B θ - ∫ u, poissonPmf u y ∂rescaledInputFull opt θ)) := by ring
      _ = (Real.sqrt (centralBinomWeight y) * Real.sqrt (centralBinomWeight y)) *
            ((∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B - ∫ u, poissonPmf u y ∂opt.rescaledInput) *
              (∫ u, poissonPmf u y ∂rhoBulkFull hρ lam₀ B θ - ∫ u, poissonPmf u y ∂rescaledInputFull opt θ)) := by
            rw [hsqrt_cancel]
      _ = _ := by ring
  simp_rw [hpt]
  exact ⟨hmain.1, hmain.2.2⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
