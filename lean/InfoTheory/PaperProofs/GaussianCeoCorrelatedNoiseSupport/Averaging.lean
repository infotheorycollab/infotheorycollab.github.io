import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Quantizer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Offset averaging of the two dither errors

With offsets `θᵢ = δ φᵢ`, `φ = (φ₁, φ₂)` uniform on `(0, 1]²`, the two centred quantization errors
`e₁ = qerr δ (a + δ φ₁)` and `e₂ = qerr δ (b + δ φ₂)` satisfy `E_φ[(e₁ - e₂)²] = δ²/6` for every
fixed `(a, b)`.
-/

open MeasureTheory Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- Uniform distribution on `(0, 1]`. -/
def unif01 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif01 := ⟨by simp [unif01]⟩

/-- The product offset distribution on `(0, 1]²`. -/
def unif01sq : Measure (ℝ × ℝ) := unif01.prod unif01

instance : IsProbabilityMeasure unif01sq := by unfold unif01sq; infer_instance

lemma integral_unif01 (f : ℝ → ℝ) : ∫ φ, f φ ∂unif01 = ∫ φ in (0 : ℝ)..1, f φ :=
  (intervalIntegral.integral_of_le zero_le_one).symm

lemma qerr_eq_fract {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : qerr δ z = δ * (Int.fract (z / δ) - 1 / 2) := by
  unfold qerr Int.fract; field_simp; try ring

/-- `∫₀¹ (fract(x + φ) - ½)^k dφ = ∫₀¹ (y - ½)^k dy`. -/
lemma fract_moment (x : ℝ) (k : ℕ) :
    ∫ φ in (0 : ℝ)..1, (Int.fract (x + φ) - 1 / 2) ^ k = ∫ y in (0 : ℝ)..1, (y - 1 / 2) ^ k := by
  have hper : Function.Periodic (fun y : ℝ => (Int.fract y - 1 / 2) ^ k) 1 := by
    intro y; simp [Int.fract_add_one]
  rw [intervalIntegral.integral_comp_add_left (fun y => (Int.fract y - 1 / 2) ^ k) x]
  rw [add_zero, hper.intervalIntegral_add_eq x 0, zero_add]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have : Int.fract y = y := by
    rw [Int.fract_eq_self]; exact ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hy⟩
  simp only [this]

lemma moment1 : ∫ y in (0 : ℝ)..1, (y - 1 / 2) ^ 1 = 0 := by
  rw [intervalIntegral.integral_comp_sub_right (fun y => y ^ 1), integral_pow]; norm_num

lemma moment2 : ∫ y in (0 : ℝ)..1, (y - 1 / 2) ^ 2 = 1 / 12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun y => y ^ 2), integral_pow]; norm_num

lemma measurable_qerr (δ : ℝ) : Measurable (qerr δ) := by
  unfold qerr
  have : Measurable fun z : ℝ => ((⌊z / δ⌋ : ℤ) : ℝ) :=
    measurable_from_top.comp (Measurable.floor (measurable_id.div_const δ))
  exact ((measurable_id.sub (this.const_mul δ)).sub_const _)

lemma integral_qerr_pow {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (k : ℕ) :
    ∫ φ, qerr δ (a + δ * φ) ^ k ∂unif01 = δ ^ k * ∫ y in (0 : ℝ)..1, (y - 1 / 2) ^ k := by
  rw [integral_unif01, ← fract_moment (a / δ) k, ← intervalIntegral.integral_const_mul]
  congr 1; funext φ
  rw [qerr_eq_fract hδ, mul_pow]
  congr 2; congr 1; field_simp

lemma qerr_bounded {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : |qerr δ z| ≤ δ / 2 := by
  obtain ⟨h1, h2⟩ := qerr_bounds hδ z
  rw [abs_le]; constructor <;> linarith

lemma integrable_qerr_pow {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (k : ℕ) {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun φ => qerr δ (a + δ * φ) ^ k) μ := by
  refine Integrable.of_bound (C := (δ / 2) ^ k) ?_ ?_
  · exact ((measurable_qerr δ).comp (measurable_const.add (measurable_const.mul measurable_id))
      ).pow_const k |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun φ => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (qerr_bounded hδ _) k

/-- **Offset averaging.** `E_φ[(e₁ - e₂)²] = δ²/6`. -/
theorem integral_err_sq {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∫ φ, (qerr δ (a + δ * φ.1) - qerr δ (b + δ * φ.2)) ^ 2 ∂unif01sq = δ ^ 2 / 6 := by
  set u := fun φ : ℝ => qerr δ (a + δ * φ)
  set w := fun φ : ℝ => qerr δ (b + δ * φ)
  have e : (fun φ : ℝ × ℝ => (qerr δ (a + δ * φ.1) - qerr δ (b + δ * φ.2)) ^ 2) =
      fun φ => (u φ.1 ^ 2 * 1 + 1 * w φ.2 ^ 2) - 2 * (u φ.1 * w φ.2) := by
    funext φ; simp only [u, w]; ring
  have i1 : Integrable (fun φ : ℝ × ℝ => u φ.1 ^ 2 * (1 : ℝ)) unif01sq := by
    refine ((integrable_qerr_pow hδ a 2 (μ := unif01)).comp_fst unif01).congr ?_
    exact Filter.Eventually.of_forall fun φ => by simp [u]
  have i2 : Integrable (fun φ : ℝ × ℝ => (1 : ℝ) * w φ.2 ^ 2) unif01sq := by
    refine ((integrable_qerr_pow hδ b 2 (μ := unif01)).comp_snd unif01).congr ?_
    exact Filter.Eventually.of_forall fun φ => by simp [w]
  have i3 : Integrable (fun φ : ℝ × ℝ => 2 * (u φ.1 * w φ.2)) unif01sq := by
    refine Integrable.const_mul ?_ 2
    exact Integrable.mul_prod (integrable_qerr_pow hδ a 1 (μ := unif01) |>.congr
      (Filter.Eventually.of_forall fun _ => by simp [u]))
      (integrable_qerr_pow hδ b 1 (μ := unif01) |>.congr
      (Filter.Eventually.of_forall fun _ => by simp [w]))
  rw [e, integral_sub (by exact i1.add i2 :
      Integrable (fun φ : ℝ × ℝ => u φ.1 ^ 2 * 1 + 1 * w φ.2 ^ 2) unif01sq) i3,
    integral_add i1 i2]
  unfold unif01sq
  rw [integral_prod_mul (fun φ => u φ ^ 2) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun φ => w φ ^ 2), integral_const_mul,
    integral_prod_mul u w]
  have hu1 : ∫ φ, u φ ∂unif01 = 0 := by
    have := integral_qerr_pow hδ a 1; simp only [pow_one] at this
    simp only [u]; rw [this]; have h1 := moment1; simp only [pow_one] at h1; rw [h1]; ring
  have hw1 : ∫ φ, w φ ∂unif01 = 0 := by
    have := integral_qerr_pow hδ b 1; simp only [pow_one] at this
    simp only [w]; rw [this]; have h1 := moment1; simp only [pow_one] at h1; rw [h1]; ring
  have hu2 : ∫ φ, u φ ^ 2 ∂unif01 = δ ^ 2 / 12 := by
    simp only [u]; rw [integral_qerr_pow hδ a 2, moment2]; ring
  have hw2 : ∫ φ, w φ ^ 2 ∂unif01 = δ ^ 2 / 12 := by
    simp only [w]; rw [integral_qerr_pow hδ b 2, moment2]; ring
  rw [hu1, hw1, hu2, hw2]
  simp; ring

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
