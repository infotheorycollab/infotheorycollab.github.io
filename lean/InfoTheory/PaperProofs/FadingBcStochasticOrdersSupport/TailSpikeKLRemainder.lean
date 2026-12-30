import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The two small likelihood terms in the Gaussian tail-spike expansion. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem neg_log_one_sub_le_twice {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1/2) :
    -Real.log (1-p) ≤ 2*p := by
  have hpos : 0 < 1-p := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have h' : (1-p)⁻¹-1 ≤ 2*p := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith only [mul_nonneg h₀ (show 0 ≤ 1/2-p by linarith)]
  exact h.trans h'

/-- The contribution averaged under the unconditioned output law in
the positive-label mixture is between −2α and zero. -/
theorem tail_spike_background_log_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ℝ) (hr : Measurable r) (hrange : ∀ w, 0 ≤ r w ∧ r w ≤ 1)
    {α c p : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1/2) (hc : 0 ≤ c)
    (hp : (∫ w, r w ∂μ) = p) (hα : α = c*p) :
    let L := fun w => Real.log (1-α+c*r w)
    Integrable L μ ∧ -2*α ≤ (∫ w, L w ∂μ) ∧ (∫ w, L w ∂μ) ≤ 0 := by
  let L := fun w => Real.log (1-α+c*r w)
  have hi : Integrable r μ := by
    refine (integrable_const (1:ℝ)).mono' hr.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (hrange w).1]
    exact (hrange w).2
  have hpos : 0 < 1-α := by linarith
  have hl (w : Ω) : -2*α ≤ L w := by
    have h := Real.log_le_log hpos (le_add_of_nonneg_right (mul_nonneg hc (hrange w).1))
    unfold L
    linarith only [h,neg_log_one_sub_le_twice hα₀ hα₁]
  have hu (w : Ω) : L w ≤ -α+c*r w := by
    have h := Real.log_le_sub_one_of_pos
      (hpos.trans_le (le_add_of_nonneg_right (mul_nonneg hc (hrange w).1)))
    dsimp [L]
    linarith
  have hL : Integrable L μ := by
    have hmeas : Measurable L :=
      Real.measurable_log.comp (measurable_const.add (measurable_const.mul hr))
    refine (integrable_const (2*α+c)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro w
    rw [Real.norm_eq_abs, abs_le]
    have h := mul_le_mul_of_nonneg_left (hrange w).2 hc
    constructor <;> linarith only [hl w,hu w,h,hα₀,hc]
  refine ⟨hL, ?_, ?_⟩
  · have h := integral_mono (integrable_const (-2*α)) hL hl
    simpa only [integral_const, probReal_univ, one_smul] using h
  · have h := integral_mono hL ((integrable_const (-α)).add (hi.const_mul c)) hu
    change (∫ w, L w ∂μ) ≤ ∫ w, -α+c*r w ∂μ at h
    rw [integral_add (integrable_const (-α)) (hi.const_mul c), integral_const,
      probReal_univ, one_smul, integral_const_mul, hp, ← hα, neg_add_cancel] at h
    exact h

/-- The negative-label contribution before multiplying by (1-ρ),
with the convention (0log 0=0). -/
theorem tail_spike_complement_log_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ℝ) (hr : Measurable r) (hrange : ∀ w, 0 ≤ r w ∧ r w ≤ 1)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/2) (hp : (∫ w, r w ∂μ) = p) :
    let L := fun w => (1-r w)*Real.log ((1-r w)/(1-p))
    Integrable L μ ∧ 0 ≤ (∫ w, L w ∂μ) ∧ (∫ w, L w ∂μ) ≤ 2*p := by
  let L := fun w => (1-r w)*Real.log ((1-r w)/(1-p))
  have hd : 0 < 1-p := by linarith
  have hi : Integrable r μ := by
    refine (integrable_const (1:ℝ)).mono' hr.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (hrange w).1]
    exact (hrange w).2
  have hl (w : Ω) : p-r w ≤ L w := by
    have h := Real.self_sub_one_le_mul_log (div_nonneg (sub_nonneg.mpr (hrange w).2) hd.le)
    have hm := mul_le_mul_of_nonneg_left h hd.le
    have hmul : (1-p)*((1-r w)/(1-p)) = 1-r w := mul_div_cancel₀ _ hd.ne'
    rw [mul_sub, hmul, mul_one, ← mul_assoc, hmul] at hm
    dsimp [L]
    linarith
  have hu (w : Ω) : L w ≤ 2*p := by
    by_cases hz : r w = 1
    · simp only [L,hz,sub_self,zero_mul]
      positivity
    · have h₀ : 0 < 1-r w := sub_pos.mpr ((hrange w).2.lt_of_ne hz)
      have hlog := Real.log_le_log (div_pos h₀ hd)
        (div_le_div_of_nonneg_right (show 1-r w ≤ 1 by linarith [(hrange w).1]) hd.le)
      rw [Real.log_div one_ne_zero hd.ne', Real.log_one, zero_sub] at hlog
      have hdlog : 0 ≤ -Real.log (1-p) :=
        neg_nonneg.mpr (Real.log_nonpos hd.le (by linarith))
      have hm := mul_le_mul_of_nonneg_left hlog h₀.le
      have hcoef := mul_le_mul_of_nonneg_right
        (show 1-r w ≤ 1 by linarith [(hrange w).1]) hdlog
      exact hm.trans (hcoef.trans (by simpa only [one_mul] using neg_log_one_sub_le_twice hp₀ hp₁))
  have hL : Integrable L μ := by
    have hmeas : Measurable L :=
      (measurable_const.sub hr).mul
        (Real.measurable_log.comp ((measurable_const.sub hr).div measurable_const))
    refine (integrable_const (2*p+1)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro w
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hl w,hu w,(hrange w).2,hp₀]
  refine ⟨hL, ?_, ?_⟩
  · have h := integral_mono ((integrable_const p).sub' hi) hL hl
    rw [integral_sub (integrable_const p) hi, integral_const, probReal_univ, one_smul, hp, sub_self] at h
    exact h
  · have h := integral_mono hL (integrable_const (2*p)) hu
    simpa only [integral_const, probReal_univ, one_smul] using h

/-- The binary information integral differs from the rare-event
contribution by at most twice the prior tail mass. -/
theorem tail_spike_binary_information_remainder (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ℝ) (hr : Measurable r) (hrange : ∀ w, 0 ≤ r w ∧ r w ≤ 1)
    {p ρ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/2) (hp : (∫ w, r w ∂μ) = p)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hsmall : ((1-ρ)/(ρ+(1-ρ)*p))*p ≤ 1/2) :
    let q := ρ+(1-ρ)*p
    let c := (1-ρ)/q
    let L := fun w => Real.log (1-c*p+c*r w)
    let I := (∫ w, (ρ+(1-ρ)*r w)*Real.log ((ρ+(1-ρ)*r w)/q) ∂μ) +
      (∫ w, (1-ρ)*((1-r w)*Real.log ((1-r w)/(1-p))) ∂μ)
    |I - (1-ρ)*(∫ w, r w*L w ∂μ)| ≤ 2*p := by
  let q := ρ+(1-ρ)*p
  let c := (1-ρ)/q
  let α := c*p
  let L := fun w => Real.log (1-α+c*r w)
  let F := fun w => (1-r w)*Real.log ((1-r w)/(1-p))
  have hqρ : ρ ≤ q := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hρ₁.le) hp₀)
  have hq : 0 < q := hρ₀.trans_le hqρ
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hρ₁.le) hq.le
  have hα₀ : 0 ≤ α := mul_nonneg hc hp₀
  obtain ⟨hL,hL₀,hL₁⟩ :=
    tail_spike_background_log_bounds μ r hr hrange hα₀ hsmall hc hp rfl
  obtain ⟨hF,hF₀,hF₁⟩ :=
    tail_spike_complement_log_bounds μ r hr hrange hp₀ hp₁ hp
  have hpL : Integrable (fun w => r w*L w) μ := by
    have hm : Measurable L :=
      Real.measurable_log.comp (measurable_const.add (measurable_const.mul hr))
    refine hL.norm.mono' (hr.mul hm).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro w
    change ‖r w*L w‖ ≤ ‖L w‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrange w).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hrange w).2
  have hratio (w : Ω) : (ρ+(1-ρ)*r w)/q = 1-α+c*r w := by
    unfold α c
    field_simp [hq.ne']
    unfold q
    ring
  have hsplit : (∫ w, (ρ+(1-ρ)*r w)*Real.log ((ρ+(1-ρ)*r w)/q) ∂μ) =
      ρ*(∫ w, L w ∂μ) + (1-ρ)*(∫ w, r w*L w ∂μ) := by
    have he : (fun w => (ρ+(1-ρ)*r w)*Real.log ((ρ+(1-ρ)*r w)/q)) =
        fun w => ρ*L w+(1-ρ)*(r w*L w) := by
      funext w
      rw [hratio]
      change (ρ+(1-ρ)*r w)*L w = _
      ring
    rw [he, integral_add (hL.const_mul ρ) (hpL.const_mul (1-ρ)),
      integral_const_mul, integral_const_mul]
  have hρc : ρ*c ≤ 1 := by
    unfold c
    rw [← mul_div_assoc, div_le_one hq]
    exact (mul_le_of_le_one_right hρ₀.le (sub_le_self _ hρ₀.le)).trans hqρ
  have hρα : ρ*α ≤ p := by
    unfold α
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hp₀ hρc
  have hlower := mul_le_mul_of_nonneg_left hL₀ hρ₀.le
  have hupper := mul_nonpos_of_nonneg_of_nonpos hρ₀.le hL₁
  have hf₀ := mul_nonneg (sub_nonneg.mpr hρ₁.le) hF₀
  have hf₁ := (mul_le_mul_of_nonneg_left hF₁ (sub_nonneg.mpr hρ₁.le)).trans
    (mul_le_of_le_one_left (show 0 ≤ 2*p by positivity) (sub_le_self 1 hρ₀.le))
  change |((∫ w, (ρ+(1-ρ)*r w)*Real.log ((ρ+(1-ρ)*r w)/q) ∂μ) +
    (∫ w, (1-ρ)*F w ∂μ)) - (1-ρ)*(∫ w, r w*L w ∂μ)| ≤ 2*p
  rw [hsplit, integral_const_mul, abs_le]
  constructor <;> linarith only [hlower,hupper,hf₀,hf₁,hρα]

open Lean in
run_cmd do
  for result in #[``tail_spike_background_log_bounds, ``tail_spike_complement_log_bounds,
      ``tail_spike_binary_information_remainder] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
