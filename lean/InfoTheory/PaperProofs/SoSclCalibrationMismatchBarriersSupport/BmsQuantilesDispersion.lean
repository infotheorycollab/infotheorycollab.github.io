module
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! The BSC dispersion floor in natural units. The central estimate is a
completed square, avoiding any approximation by a truncated series. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Dispersion
open Real MeasureTheory

def odds (p : ℝ) := log ((1-p)/p)
def H (p : ℝ) := binEntropy p / log 2
def v (p : ℝ) := p*(1-p)*(odds p/log 2)^2

theorem identity {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    binEntropy p = p*odds p - log (1-p) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,odds,log_div (sub_pos.mpr hu).ne' hp.ne']
  ring

theorem quadratic {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    log 2 - binEntropy p ≤ odds p ^ 2 / 8 := by
  have h1 : 0 < 1-p := sub_pos.mpr hu
  have h := log_le_sub_one_of_pos (show 0 < 2*2*p*(1-p) by positivity)
  rw [log_mul (by positivity) h1.ne',log_mul (by positivity) hp.ne',
    log_mul (by norm_num) (by norm_num)] at h
  rw [identity hp hu,odds,log_div h1.ne' hp.ne']
  nlinarith only [h,sq_nonneg (log (1-p) - log p - 2*(1-2*p))]

theorem rare {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/10) :
    binEntropy p ≤ p*(odds p + 10/9) := by
  have h1 : 0 < 1-p := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [log_inv] at h
  have h' : (1-p)⁻¹ ≤ 1 + p*(10/9) := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith
  rw [identity hp (by linarith)]
  linarith

theorem dispersion {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2) : H p*(1-H p) ≤ v p := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hh := binEntropy_nonneg hp.le (by linarith)
  have hsq : binEntropy p * (log 2-binEntropy p) ≤ p*(1-p)*odds p^2 := by
    by_cases h : p ≤ 1/10
    · have hr : 2 ≤ odds p := by
        have h1 : (2:ℝ)^3 ≤ (1-p)/p := by rw [le_div_iff₀ hp]; linarith
        have h2 := log_le_log (by norm_num) h1
        rw [log_pow] at h2
        norm_num at h2
        unfold odds
        linarith [log_two_gt_d9]
      have h3 : (odds p + 10/9) * (7/10) ≤ (1-p)*odds p^2 := by
        nlinarith only [hr,sq_nonneg (odds p-2),
          mul_le_mul_of_nonneg_right h (sq_nonneg (odds p))]
      linarith only [mul_le_mul_of_nonneg_left h3 hp.le,
        mul_le_mul_of_nonneg_right (rare hp h) (by norm_num : (0:ℝ) ≤ 7/10),
        mul_le_mul_of_nonneg_left (show log 2 ≤ 7/10 by linarith [log_two_lt_d9]) hh,
        sq_nonneg (binEntropy p)]
    have h1 : binEntropy p / 8 ≤ p*(1-p) := by
      nlinarith [show binEntropy p ≤ log 2 from binEntropy_le_log_two, log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_left (quadratic hp (by linarith)) hh,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (odds p))]
  unfold H v
  field_simp
  linarith

/-- The mixture decomposition writes the information dispersion as the
within-component variance plus the variance of component entropies. -/
theorem mixture {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (q : Ω → ℝ) (hq : ∀ y, q y ∈ Set.Icc (0:ℝ) (1/2))
    (ih : Integrable (fun y => H (q y)) μ)
    (iv : Integrable (fun y => v (q y) + H (q y)^2) μ) :
    let h := ∫ y, H (q y) ∂μ
    h*(1-h) ≤ (∫ y, v (q y) + H (q y)^2 ∂μ) - h^2 := by
  have h := integral_mono ih iv (fun y => by
    change H (q y) ≤ v (q y) + H (q y)^2
    rcases (hq y).1.eq_or_lt with e|e
    · simp [← e,H,v]
    linarith only [dispersion e (hq y).2])
  dsimp only
  linarith


def second (p : ℝ) := p*(log p / log 2)^2 + (1-p)*(log (1-p) / log 2)^2

theorem within {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    second p = v p + H p ^ 2 := by
  rcases hp.eq_or_lt with h|h
  · simp [← h,second,v,H]
  have h1 : 0 < 1-p := by linarith
  rw [second,v,H,identity h (by linarith),odds,log_div h1.ne' h.ne']
  ring

theorem floor_bms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (q : Ω → ℝ) (hq : ∀ y, q y ∈ Set.Icc (0:ℝ) (1/2))
    (ih : Integrable (fun y => H (q y)) μ)
    (iv : Integrable (fun y => second (q y)) μ) :
    let h := ∫ y, H (q y) ∂μ
    h*(1-h) ≤ (∫ y, second (q y) ∂μ) - h^2 := by
  simp_rw [fun y => within (hq y).1 (hq y).2] at iv ⊢
  exact mixture q hq ih iv

theorem erasure (ε : ℝ) :
    let h := (1-ε)*H 0 + ε*H (1/2)
    (1-ε)*second 0 + ε*second (1/2) - h^2 = h*(1-h) := by
  have hn : log 2 ≠ 0 := (log_pos (show (1:ℝ) < 2 by norm_num)).ne'
  have h1 : H (1/2) = 1 := by simp [H,hn]
  have hs : second (1/2) = 1 := by
    rw [within (by norm_num) le_rfl,h1,v,odds,show (1:ℝ)-1/2=1/2 by norm_num]
    norm_num
  dsimp only
  rw [h1,hs]
  simp [second,H]
  ring

theorem moment_bound {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    p*(log p / log 2)^2 ≤ 4/(log 2)^2 := by
  rcases hp.eq_or_lt with h|h
  · simp [← h]; positivity
  have hx := sqrt_pos.mpr h
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv,log_sqrt h.le] at ht
  have hb := mul_le_mul_of_nonneg_left ht hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne'] at hb
  have h1 : -(√p * log p) ≤ 2 := by linarith
  have h2 := pow_le_pow_left₀ (neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos hx.le (log_nonpos h.le hu))) h1 2
  rw [neg_sq,mul_pow,sq_sqrt h.le] at h2
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h2]) (sq_nonneg _)

theorem floor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (q : Ω → ℝ) (mq : Measurable q) (hq : ∀ y, q y ∈ Set.Icc (0:ℝ) (1/2)) :
    let h := ∫ y, H (q y) ∂μ
    h*(1-h) ≤ (∫ y, second (q y) ∂μ) - h^2 := by
  have h1 (y : Ω) : q y ≤ 1 := (hq y).2.trans (by norm_num)
  apply floor_bms q hq
  · apply (integrable_const (1:ℝ)).mono'
    · exact (((binEntropy_continuous.measurable.comp mq).div_const (log 2))).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [H, norm_eq_abs, abs_of_nonneg (div_nonneg (binEntropy_nonneg (hq y).1 (h1 y)) hl.le)]
    exact (div_le_one hl).mpr binEntropy_le_log_two
  apply (integrable_const (4/(log 2)^2+4/(log 2)^2)).mono'
  · have mt : Measurable (fun y => 1-q y) := measurable_const.sub mq
    exact ((mq.mul ((mq.log.div_const _).pow_const (2:ℕ))).add
      (mt.mul ((mt.log.div_const _).pow_const (2:ℕ)))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  have hl := (hq y).1
  have ht := sub_nonneg.mpr (h1 y)
  rw [second, norm_eq_abs, abs_of_nonneg (by positivity)]
  exact add_le_add (moment_bound hl (h1 y)) (moment_bound ht (by linarith))

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Dispersion
