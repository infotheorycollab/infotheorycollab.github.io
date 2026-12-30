import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialAssembly

/-! The local square-integral estimate for the two actual spatial factors. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem evenGaussConvMeasure_abs_eq (μ : Measure ℝ) (x : ℝ) :
    evenGaussConvMeasure 1 μ |x| = evenGaussConvMeasure 1 μ x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos (le_of_not_ge hx), ← evenHermiteConvMeasure_zero μ (-x),
      ← evenHermiteConvMeasure_zero μ x, evenHermiteConvMeasure_reflect, pow_zero, one_mul]

set_option maxHeartbeats 600000 in
theorem fractional_spatial_factor_l2
    (pos : Bool) {p θ B d δ K Ω q E : ℝ} {k N : ℕ}
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hB : 0 < B) (hθ : 0 < θ) (hθp : θ ≤ p) (hd : 0 < d) (hK : 0 ≤ K)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 4) (hδ₂ : 2 * δ ≤ Real.exp (-(1 + 2 * K)))
    (hΩ₀ : 0 < Ω) (hΩ : 400 ≤ Ω ^ 2) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hqsmall : Real.exp 1 * (q / (1 - q) ^ 2) ≤ 1 / 100)
    (hsupp₁ : ∀ᵐ u ∂μ₁, u ∈ Icc 0 B) (hsupp₂ : ∀ᵐ u ∂μ₂, u ∈ Icc 0 B)
    (hE : μ₁.real univ + μ₂.real univ ≤ E) :
    let S := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    let χ := gammaInputWeight (fractionalGammaNorm p θ B k) (fractionalGammaScale θ B k) k
    let D := (12 / 5 : ℝ) ^ 2
    let L := (4 + 5 * D / (8 * θ)) * (k : ℝ)
    let R := 1 + 2 / Real.sqrt d
    let W := (k : ℝ) * (p / θ)
    let U := 2 * W + (k : ℝ) * (|Real.log ((d / 4) / p)| + (D / 4) / θ)
    let ν (μ : Measure ℝ) := μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (χ u)))
    let F (x : ℝ) := evenGaussConvMeasure 1 (ν μ₁) x - evenGaussConvMeasure 1 (ν μ₂) x
    let Df (x : ℝ) := fractionalSpatialFactor pos χ μ₁ μ₂ x - F x
    (2 : ℝ) * N ≤ L → L ≤ 2 * ((N + 1 : ℕ) : ℝ) →
    2 * Real.exp (W - K * L) ≤ 1 →
    U + 2 ≤ δ ^ 2 * (d * B) / 2 →
    W + ((3 / 2 : ℝ) + Real.log (max 1 (2 * R))) * L + 2 ≤ δ ^ 2 * (d * B) / 2 →
    L * Ω / Real.sqrt (d * B) ≤ q →
    (((ν μ₁) univ).toReal + ((ν μ₂) univ).toReal) ^ 2 *
      Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) ≤ 1 / 10 →
    AEStronglyMeasurable Df (volume.restrict S) ∧ IntegrableOn (fun x => Df x ^ 2) S ∧
      Real.sqrt (∫ x in S, Df x ^ 2) ≤ (1 / 20 : ℝ) * Real.sqrt (∫ x, F x ^ 2) +
        ((1 / 100 : ℝ) + E * Real.sqrt (volume.real S)) := by
  intro S χ D L R W U ν F Df hN₁ hN₂ hnear hfar₁ hfar₂ hcoeff hmass
  have hsupp : ∀ᵐ u ∂(μ₁ + μ₂), u ∈ Icc 0 B := ae_add_measure_iff.mpr ⟨hsupp₁, hsupp₂⟩
  have hS : MeasurableSet S := (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hvol : volume S < ∞ := by
    let H := (12 / 5 : ℝ) * Real.sqrt B
    have hsub : S ⊆ Icc (-H) H := fun x hx => abs_le.mp hx.2
    exact (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hL : 0 ≤ L := by unfold L D; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hν {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ u ∂μ, u ∈ Icc 0 B) :
      IsFiniteMeasure (ν μ) :=
    withDensity_isFiniteMeasure_of_le (Real.exp_nonneg W)
      (h.mono fun u hu => fractionalGammaInput_sqrt_le_exp_scale hθ hθp hB hu.1 k)
  have : IsFiniteMeasure (ν μ₁) := hν hsupp₁
  have : IsFiniteMeasure (ν μ₂) := hν hsupp₂
  have hχ : Measurable χ := by
    change Measurable (fun u : ℝ => fractionalGammaNorm p θ B k *
      Real.exp (-(fractionalGammaScale θ B k) * u) * u ^ (2 * k))
    fun_prop
  have hDf : Measurable Df := by
    have hweight : Measurable (fun x : ℝ => Real.sqrt (χ (x ^ 2 / 4))) :=
      Real.continuous_sqrt.measurable.comp (hχ.comp (by fun_prop))
    have hg (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] : Measurable
        (fun x => evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x) :=
      ((continuous_evenGaussConvMeasure_one μ₁).sub (continuous_evenGaussConvMeasure_one μ₂)).measurable
    have hf {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ u ∂μ, u ∈ Icc 0 B) :
        IsFiniteMeasure (μ.withDensity (fun u => ENNReal.ofReal (χ u))) :=
      withDensity_isFiniteMeasure_of_le (μ := μ) (f := χ)
        (Real.exp_nonneg (2 * (k : ℝ) * (p / θ)))
        (h.mono fun _ hu => fractionalGammaInput_le_exp_scale hθ hθp hB hu.1 k)
    letI : IsFiniteMeasure (μ₁.withDensity (fun u => ENNReal.ofReal (χ u))) := hf hsupp₁
    letI : IsFiniteMeasure (μ₂.withDensity (fun u => ENNReal.ofReal (χ u))) := hf hsupp₂
    cases pos <;> simp only [Df, F, fractionalSpatialFactor, Bool.false_eq_true, ↓reduceIte]
    · exact (hweight.mul (hg _ _)).sub (hg _ _)
    · exact (hweight.inv.mul (hg _ _)).sub (hg _ _)
  let γ := fractionalGammaScale θ B k
  let c (m : ℕ) (x : ℝ) := fractionalSpatialCoeff pos γ k m (abs x) *
    (if 0 ≤ x then 1 else (-1 : ℝ) ^ m)
  have hc_meas (m : ℕ) (_ : m ∈ Finset.Icc 1 N) : Measurable (c m) :=
    ((fractionalSpatialCoeff_measurable pos γ k m).comp continuous_abs.measurable).mul
      (measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const)
  have hxS (x : ℝ) (hx : x ∈ S) :
      0 < |x| ∧ d * B ≤ |x| ^ 2 ∧ |x| ^ 2 ≤ D * B := by
    have hx₀ := (Real.sqrt_pos.mpr (mul_pos hd hB)).trans_le hx.1
    have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.1 2
    rw [Real.sq_sqrt (mul_nonneg hd.le hB.le)] at h₁
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx.2 2
    rw [mul_pow, Real.sq_sqrt hB.le] at h₂
    exact ⟨hx₀, h₁, h₂⟩
  have hc (m : ℕ) (hm : m ∈ Finset.Icc 1 N) (x : ℝ) (hx : x ∈ S) :
      |c m x| * ((m.factorial : ℝ) * Ω ^ m) ≤ Real.exp 1 * (m : ℝ) * q ^ m := by
    have heq : |c m x| = |fractionalSpatialCoeff pos γ k m (abs x)| := by
      unfold c
      rw [abs_mul]
      split_ifs <;> simp [abs_pow]
    rw [heq]
    have hmx : (m : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
    have hratio := (div_le_div_of_nonneg_left (mul_nonneg hL hΩ₀.le)
      (Real.sqrt_pos.mpr (mul_pos hd hB)) hx.1).trans hcoeff
    exact fractionalSpatialCoeff_factorial_le pos (hxS x hx).1 hΩ₀.le hL hratio
      (Finset.mem_Icc.mp hm).1 (by linarith only [hmx, hN₁])
      (fractional_gamma_coefficient_majorant pos hθ hB (hxS x hx).2.2 k)
  have herr (x : ℝ) (hx : x ∈ S) :
      |Df x - ∑ m ∈ Finset.Icc 1 N, c m x *
        (evenHermiteConvMeasure m (ν μ₁) x - evenHermiteConvMeasure m (ν μ₂) x)| ≤ E := by
    have hN : (N : ℝ) ≤ L := by linarith only [hN₁, Nat.cast_nonneg (α := ℝ) N]
    have hb := fractional_spatial_factor_approx pos μ₁ μ₂ hB hθ hθp hd hD (hxS x hx).1
      (hxS x hx).2.1 (hxS x hx).2.2 hK hδ₀ hδ₁ hδ₂ hsupp hN hN₂ hnear hfar₁ hfar₂
    have hG (m : ℕ) (μ : Measure ℝ) : evenHermiteConvMeasure m μ |x| =
        (if 0 ≤ x then 1 else (-1 : ℝ) ^ m) * evenHermiteConvMeasure m μ x := by
      by_cases hx₀ : 0 ≤ x
      · simp [hx₀, abs_of_nonneg hx₀]
      · rw [abs_of_nonpos (le_of_not_ge hx₀), if_neg hx₀, evenHermiteConvMeasure_reflect]
    have hfac : fractionalSpatialFactor pos χ μ₁ μ₂ (abs x) = fractionalSpatialFactor pos χ μ₁ μ₂ x := by
      simp only [fractionalSpatialFactor, sq_abs, evenGaussConvMeasure_abs_eq]
    change |fractionalSpatialFactor pos χ μ₁ μ₂ (abs x) -
      (evenHermiteConvMeasure 0 (ν μ₁) (abs x) - evenHermiteConvMeasure 0 (ν μ₂) (abs x)) -
      (∑ m ∈ Finset.Icc 1 N, fractionalSpatialCoeff pos γ k m (abs x) *
        (evenHermiteConvMeasure m (ν μ₁) (abs x) - evenHermiteConvMeasure m (ν μ₂) (abs x)))| ≤ _ at hb
    simp only [hfac, evenHermiteConvMeasure_zero, evenGaussConvMeasure_abs_eq] at hb
    have hpoly : (∑ m ∈ Finset.Icc 1 N, fractionalSpatialCoeff pos γ k m (abs x) *
        (evenHermiteConvMeasure m (ν μ₁) (abs x) - evenHermiteConvMeasure m (ν μ₂) (abs x))) =
        ∑ m ∈ Finset.Icc 1 N, c m x *
        (evenHermiteConvMeasure m (ν μ₁) x - evenHermiteConvMeasure m (ν μ₂) x) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hG, hG]
      dsimp only [c]
      ring
    rw [hpoly] at hb
    exact hb.trans hE
  have hE₀ : 0 ≤ E := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hE
  obtain ⟨hint, hnorm⟩ := spatial_l2_polynomial_error hS hvol hΩ₀ hΩ hq hq₁ hqsmall
    (ν μ₁) (ν μ₂) hmass N hE₀ hDf.aestronglyMeasurable hc_meas hc herr
  exact ⟨hDf.aestronglyMeasurable, hint, hnorm.trans_eq (add_assoc _ _ _)⟩

run_cmd do
  let result := ``fractional_spatial_factor_l2
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
