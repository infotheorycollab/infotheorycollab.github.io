import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorRemainderPointwise
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorRemainderNorm
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorTails

/-!
# Weighted KKT remainder on a fixed fractional count window

The window enters through a small uniform relative output error and the
exponential estimate for the omitted digamma reference measure.
-/

open scoped Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem poisson_convolution_abs_le_mass {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, 0 ≤ u) (y : ℕ) :
    |∫ u, poissonPmf u y ∂μ| ≤ (μ univ).toReal := by
  have hbound : ∀ᵐ u ∂μ, |poissonPmf u y| ≤ (1 : ℝ) := hμ.mono fun u hu => by
    rw [abs_of_nonneg (poissonPmf_nonneg hu y)]
    exact poissonPmf_le_one hu y
  have hmeas : AEStronglyMeasurable (fun u => |poissonPmf u y|) μ := by
    simpa only [Real.norm_eq_abs] using (measurable_poissonPmf y).norm.aestronglyMeasurable
  have hint : Integrable (fun u => |poissonPmf u y|) μ :=
    Integrable.of_bound hmeas 1
      (hbound.mono fun u hu => by simpa only [Real.norm_eq_abs, abs_abs] using hu)
  calc |∫ u, poissonPmf u y ∂μ| ≤ ∫ u, |poissonPmf u y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _u, (1 : ℝ) ∂μ := integral_mono_ae hint (integrable_const _) hbound
    _ = _ := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]

private theorem poisson_signed_convolution_abs_le {hρ : DigammaInfDivInput} {lam₀ A : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB : 1 ≤ A + lam₀)
    (opt : ShamaiOptimizer lam₀ A) (y : ℕ) :
    |(∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ (A + lam₀)) -
      (∫ u, poissonPmf u y ∂opt.rescaledInput)| ≤ 260 * (A + lam₀) := by
  have : IsFiniteMeasure (rhoBulk hρ lam₀ (A + lam₀)) := rhoBulk_isFiniteMeasure hρ hlam (by linarith)
  have : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : ∀ᵐ u ∂rhoBulk hρ lam₀ (A + lam₀), 0 ≤ u := by
    rw [ae_iff]
    exact measure_mono_null (fun u hu => by simpa using hu) (rhoBulk_Iio_zero hρ hlam)
  have hμ2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u := by
    rw [ae_iff]
    exact measure_mono_null (fun u hu => by simpa using hu) (rescaledInput_Iio_zero hlam opt)
  have hroot : Real.sqrt (A + lam₀) ≤ A + lam₀ :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact (abs_sub _ _).trans <| (add_le_add (poisson_convolution_abs_le_mass hμ1 y)
    (poisson_convolution_abs_le_mass hμ2 y)).trans (by
      linarith only [rhoBulk_univ_le hρ hlam hB, rescaledInput_univ_le hlam hA hB opt, hroot, hB])

/-- The true omitted reference term agrees with the complementary restricted
integral, so the arbitrary fractional tail estimate applies to `qOut`. -/
theorem qOut_fractional_bulk_le_exp (hρ : DigammaInfDivInput) {lam₀ a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hb₁ : b < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {B : ℝ}, 0 < B → lam₀ ≤ B → 4 * lam₀ ≤ a * B →
        ∀ {y : ℕ}, a * B ≤ (y : ℝ) → (y : ℝ) ≤ b * B →
          qOut hρ lam₀ B y ≤ C * Real.exp (-c * B) := by
  obtain ⟨C, c, hC, hc, htail⟩ := digammaMeasure_outside_bulk_le_exp (lam₀ := lam₀) hρ ha hb hb₁
  refine ⟨C, c, hC, hc, fun {B} hB hlamB hdark {y} hy₁ hy₂ => ?_⟩
  have heq := integral_add_compl (s := Icc lam₀ B) measurableSet_Icc (digammaMeasure_poisson_integrable hρ y)
  rw [digammaMeasure_poisson_integral_univ] at heq
  have hq : qOut hρ lam₀ B y = ∫ u in (Icc lam₀ B)ᶜ, poissonPmf u y ∂digammaMeasure hρ := by
    unfold qOut rhoBulk
    linarith only [heq]
  rw [hq]
  exact htail hB hlamB hdark hy₁ hy₂

/-- The generalized KKT remainder bound for the actual Poisson optimizer.
A fixed fractional bulk ratio bound is the only channel approximation input.
The arbitrary positive weight may grow subexponentially in the bulk, is
bounded by two on the finite boundary, and decays exponentially beyond `4B`. -/
theorem weighted_poisson_kkt_remainder_norm_of_bulk_close (hρ : DigammaInfDivInput)
    {lam₀ a b : ℝ} (hlam : 0 ≤ lam₀) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ B₀ M κ : ℝ, 1 ≤ B₀ ∧ 0 < M ∧ 0 < κ ∧
      ∀ {A : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A)
        (η : ℕ → ℝ),
        let B := A + lam₀
        (∀ y, 0 < η y) →
        (∀ y : ℕ, a * B ≤ (y : ℝ) → (y : ℝ) ≤ b * B → η y ≤ Real.exp (κ * B)) →
        (∀ y : ℕ, (y : ℝ) ≤ 4 * B → ¬ (a * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ b * B) → η y ≤ 2) →
        (∀ y : ℕ, 4 * B < (y : ℝ) → η y ≤ Real.exp (-(y : ℝ) / 4)) →
        (∀ y : ℕ, a * B ≤ (y : ℝ) → (y : ℝ) ≤ b * B →
          |opt.rescaledQ y / digammaWeight y - 1| ≤ 1 / 200) →
        let W := fun y => Real.sqrt (η y * centralBinomWeight y) *
          ((∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput)
        let R := fun y => Real.sqrt (η y / centralBinomWeight y) * opt.logRatio y + c₀⁻¹ * W y
        Summable (fun y => W y ^ 2) ∧ Summable (fun y => R y ^ 2) ∧
        Real.sqrt (∑' y, R y ^ 2) ≤ (1 / (20 * c₀)) * Real.sqrt (∑' y, W y ^ 2) +
          M * B ^ (5 / 2 : ℝ) := by
  classical
  obtain ⟨K_g, hK_g, hg⟩ := rescaledLogRatio_quad_bound hlam
  obtain ⟨C, κ, hC, hκ, hqOut⟩ := qOut_fractional_bulk_le_exp (lam₀ := lam₀) hρ ha (ha.le.trans hab) hb
  obtain ⟨cq, hcq, hq⟩ := digammaWeight_ge_inv_one_add_sqrt
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  let K := max 260 K_g
  have hK : 0 ≤ K := le_trans (by norm_num) (le_max_left _ _)
  obtain ⟨M, hM, hnorm⟩ := weighted_kkt_remainder_norm_of_pointwise hK hc₀
    (show 0 ≤ 1 / (20 * c₀) by positivity)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (κ / 2) (by positivity)).const_mul (2 * C / cq)
  have hev : ∀ᶠ t : ℝ in atTop, (2 * C / cq) * (t * Real.exp (-(κ / 2) * t)) ≤ 1 / 2 := by
    have h := hlim.eventually (Iic_mem_nhds (show (2 * C / cq) * 0 < 1 / 2 by norm_num))
    simpa only [Real.rpow_one, mem_Iic] using h
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  let B₀ := max (max 1 T) (max (4 * lam₀ / a) (1000 / a))
  refine ⟨B₀, M, κ, (le_max_left _ _).trans (le_max_left _ _), hM, hκ, ?_⟩
  intro A hA hB opt η B hη hηbulk hηbdy hηhigh hclose W R
  have hB₁ : 1 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hBpos := zero_lt_one.trans_le hB₁
  have hApos := zero_lt_one.trans_le hA
  have hdark : 4 * lam₀ ≤ a * B := by
    rw [mul_comm a B, ← div_le_iff₀ ha]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hsmall : 1000 ≤ a * B := by
    rw [mul_comm a B, ← div_le_iff₀ ha]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  let s := fun y : ℕ => a * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ b * B
  let d := fun y : ℕ => (∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput
  refine hnorm hB₁ s η opt.logRatio d (fun y => (hη y).le) ?_ ?_ hηbdy hηhigh ?_
  · intro y
    exact (hg hA opt y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · intro y
    exact (poisson_signed_convolution_abs_le hlam hApos hB₁ opt y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hBpos.le)
  · intro y _ hy
    obtain ⟨hya, hyb⟩ := hy
    have hwq := (centralBinomWeight_mul_digammaWeight_asymptotic y).trans (show 1 / ((y : ℝ) + 1) ≤ 1 / 1000 by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hya, hsmall])
    have hout := hqOut hBpos (by dsimp [B]; linarith) hdark hya hyb
    have hq₀ := digammaWeight_pos y
    have hqin : (digammaWeight y)⁻¹ ≤ 2 * B / cq := by
      have hroot : Real.sqrt (y : ℝ) ≤ B := by
        have hyB : (y : ℝ) ≤ B := hyb.trans (mul_le_of_le_one_left hBpos.le hb.le)
        exact Real.sqrt_le_iff.mpr ⟨hBpos.le, by nlinarith only [hB₁, hyB]⟩
      rw [inv_le_comm₀ hq₀ (by positivity), inv_div]
      exact (div_le_div_of_nonneg_left hcq.le (by positivity) (by linarith only [hroot, hB₁])).trans (hq y)
    have hηsqrt : Real.sqrt (η y / centralBinomWeight y) ≤ Real.exp (κ * B / 2) := by
      rw [Real.exp_half]
      exact Real.sqrt_le_sqrt ((div_le_self (hη y).le (centralBinomWeight_ge_one y)).trans (hηbulk y hya hyb))
    have htail : Real.sqrt (η y / centralBinomWeight y) * (qOut hρ lam₀ B y / digammaWeight y) ≤ 1 / 2 := by
      calc
        _ ≤ Real.exp (κ * B / 2) * (C * Real.exp (-κ * B) * (2 * B / cq)) := by
          rw [div_eq_mul_inv (qOut hρ lam₀ B y) (digammaWeight y)]
          exact mul_le_mul hηsqrt (mul_le_mul hout hqin (inv_nonneg.mpr hq₀.le) (by positivity))
            (mul_nonneg (qOut_nonneg hρ y) (inv_nonneg.mpr hq₀.le)) (Real.exp_pos _).le
        _ = (2 * C / cq) * (B * Real.exp (-(κ / 2) * B)) := by
          rw [show Real.exp (κ * B / 2) * (C * Real.exp (-κ * B) * (2 * B / cq)) =
            (2 * C / cq) * (B * (Real.exp (κ * B / 2) * Real.exp (-κ * B))) by ring, ← Real.exp_add]
          congr 3
          ring
        _ ≤ _ := hT B (((le_max_right _ _).trans (le_max_left _ _)).trans hB)
    have hpos := qOut_nonneg hρ (lam₀ := lam₀) (B := B) y
    have hqB : (∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B) ≤ digammaWeight y := sub_nonneg.mp hpos
    have hpoint := weighted_kkt_remainder_pointwise (hη y).le (centralBinomWeight_pos y)
      hq₀ (opt.rescaledQ_pos hlam hApos y) hc₀ (hclose y hya hyb) hwq hqB htail
    dsimp only [R, W, d]
    rwa [← rescaledQ_eq_integral hlam opt y]

run_cmd do
  for declaration in #[``qOut_fractional_bulk_le_exp, ``weighted_poisson_kkt_remainder_norm_of_bulk_close] do
    let extra := (← Lean.collectAxioms declaration).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
