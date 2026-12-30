import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.NormalMoments
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The Gaussian ramp `Ψ(v) = E (v + Z)₊` and its excess over the tangent at zero -/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- `c = 1/√(2π)`, the height of the standard normal density. -/
def peakDensity : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

local notation "c" => peakDensity

lemma peakDensity_pos : 0 < c := by unfold peakDensity; positivity

lemma peakDensity_sq : c ^ 2 = 1 / (2 * Real.pi) := by
  unfold peakDensity
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

lemma peakDensity_gt : 0.3989 < c := by
  have h := peakDensity_sq
  have h1 : (0.3989 : ℝ) ^ 2 < c ^ 2 := by
    rw [h, lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  exact lt_of_pow_lt_pow_left₀ 2 peakDensity_pos.le h1

lemma peakDensity_lt : c < 0.399 := by
  have h := peakDensity_sq
  have h1 : c ^ 2 < (0.399 : ℝ) ^ 2 := by
    rw [h, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d4]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1

lemma normalPdf_zero : normalPdf 0 = c := by simp [normalPdf_formula, peakDensity]

lemma normalPdf_neg (z : ℝ) : normalPdf (-z) = normalPdf z := by
  simp only [normalPdf_formula, neg_sq]

lemma normalPdf_le (z : ℝ) : normalPdf z ≤ c := by
  rw [normalPdf_formula]
  have : Real.exp (-(1 / 2 : ℝ) * z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
  exact mul_le_of_le_one_right (by positivity) this

lemma normalPdf_ge (z : ℝ) : c * (1 - z ^ 2 / 2) ≤ normalPdf z := by
  rw [normalPdf_formula]
  have := Real.add_one_le_exp (-(1 / 2 : ℝ) * z ^ 2)
  exact mul_le_mul_of_nonneg_left (by linarith) (by unfold peakDensity; positivity)

lemma normalCdf_neg (v : ℝ) : normalCdf (-v) = 1 - normalCdf v := by
  have h1 : normalCdf (-v) = ∫ t in Ioi v, normalPdf t := by
    unfold normalCdf
    rw [← integral_comp_neg_Ioi]
    simp_rw [normalPdf_neg]
  have h2 := integral_add_compl (μ := volume) (measurableSet_Iic (a := v)) integrable_normalPdf
  rw [compl_Iic, integral_normalPdf] at h2
  rw [h1]; unfold normalCdf; linarith

lemma normalCdf_zero : normalCdf 0 = 1 / 2 := by
  have := normalCdf_neg 0
  rw [neg_zero] at this; linarith

lemma normalCdf_le_one (v : ℝ) : normalCdf v ≤ 1 := by
  have := normalCdf_neg v
  linarith [normalCdf_pos (-v)]

/-- `Ψ(v) = E (v + Z)₊`, in closed form. -/
def ramp (v : ℝ) : ℝ := v * normalCdf v + normalPdf v

lemma hasDerivAt_ramp (v : ℝ) : HasDerivAt ramp (normalCdf v) v := by
  have h := ((hasDerivAt_id v).mul (hasDerivAt_normalCdf v)).add (hasDerivAt_normalPdf v)
  refine (h.congr_deriv ?_)
  simp only [id]; ring

/-- The closed form is the positive-part expectation. -/
theorem integral_ramp (v : ℝ) : ∫ z, max (v + z) 0 ∂(gaussianReal 0 1) = ramp v := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ z : ℝ, gaussianPDFReal 0 1 z • max (v + z) 0 =
      (Ioi (-v)).indicator (fun z => (v + 1 * z + 0 * z ^ 2) * normalPdf z) z := by
    intro z
    by_cases hz : z ∈ Ioi (-v)
    · have : 0 ≤ v + z := by have : -v < z := hz; linarith
      rw [indicator_of_mem hz, max_eq_left this]
      simp only [normalPdf, smul_eq_mul]; ring
    · have : v + z ≤ 0 := by have : z ≤ -v := not_lt.mp hz; linarith
      rw [indicator_of_notMem hz, max_eq_right this, smul_zero]
  simp_rw [h1]
  rw [integral_indicator measurableSet_Ioi]
  have h2 := integral_add_compl (μ := volume) (measurableSet_Iic (a := -v))
    (integrable_normal_quadratic v 1 0)
  rw [compl_Iic, integral_normal_quadratic, integral_normal_quadratic_Iic] at h2
  rw [normalCdf_neg, normalPdf_neg] at h2
  unfold ramp; linarith

lemma ramp_neg (v : ℝ) : ramp (-v) = ramp v - v := by
  unfold ramp; rw [normalCdf_neg, normalPdf_neg]; ring

/-- Excess of the ramp over its tangent at zero. -/
def rampGap (v : ℝ) : ℝ := ramp v - v / 2 - c

lemma rampGap_neg (v : ℝ) : rampGap (-v) = rampGap v := by
  unfold rampGap; rw [ramp_neg]; ring

lemma hasDerivAt_rampGap (v : ℝ) : HasDerivAt rampGap (normalCdf v - 1 / 2) v := by
  have := ((hasDerivAt_ramp v).sub ((hasDerivAt_id v).div_const 2)).sub_const c
  exact this

lemma rampGap_zero : rampGap 0 = 0 := by
  unfold rampGap ramp; rw [normalPdf_zero]; ring

lemma normalCdf_ge_of_nonneg {v : ℝ} (hv : 0 ≤ v) :
    c * (v - v ^ 3 / 6) ≤ normalCdf v - 1 / 2 := by
  let f := fun v : ℝ => normalCdf v - 1 / 2 - c * (v - v ^ 3 / 6)
  have hd : ∀ x, HasDerivAt f (normalPdf x - c * (1 - x ^ 2 / 2)) x := by
    intro x
    have h := ((hasDerivAt_normalCdf x).sub_const (1 / 2)).sub
      (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).const_mul c)
    refine h.congr_deriv ?_
    simp only [Nat.add_one_sub_one, Nat.reduceSub, pow_one]
    push_cast; ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x _
    rw [(hd x).deriv]; linarith [normalPdf_ge x]
  have := hm self_mem_Ici hv hv
  simp only [f, normalCdf_zero] at this
  norm_num at this
  linarith

lemma rampGap_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : rampGap u ≤ rampGap v := by
  have hm : MonotoneOn rampGap (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hasDerivAt_rampGap x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_rampGap x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_rampGap x).deriv, ← normalCdf_zero]
    have : Monotone normalCdf := monotone_of_deriv_nonneg
      (fun x => (hasDerivAt_normalCdf x).differentiableAt)
      (fun x => by rw [(hasDerivAt_normalCdf x).deriv]; exact (normalPdf_pos x).le)
    exact sub_nonneg.mpr (this (le_of_lt hx))
  exact hm hu (hu.trans huv) huv

lemma rampGap_nonneg (v : ℝ) : 0 ≤ rampGap v := by
  rcases le_total 0 v with h | h
  · simpa [rampGap_zero] using rampGap_mono le_rfl h
  · rw [← rampGap_neg]; simpa [rampGap_zero] using rampGap_mono le_rfl (neg_nonneg.mpr h)

/-- Quartic lower bound near zero. -/
lemma rampGap_ge_quartic {v : ℝ} (hv : 0 ≤ v) : c * (v ^ 2 / 2 - v ^ 4 / 24) ≤ rampGap v := by
  let f := fun v : ℝ => rampGap v - c * (v ^ 2 / 2 - v ^ 4 / 24)
  have hd : ∀ x, HasDerivAt f (normalCdf x - 1 / 2 - c * (x - x ^ 3 / 6)) x := by
    intro x
    have h := (hasDerivAt_rampGap x).sub
      ((((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 24)).const_mul c)
    refine h.congr_deriv ?_
    simp only [Nat.add_one_sub_one, Nat.reduceSub, pow_one]
    push_cast; ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]; linarith [normalCdf_ge_of_nonneg (le_of_lt hx)]
  have := hm self_mem_Ici hv hv
  simp only [f, rampGap_zero] at this
  norm_num at this
  linarith

lemma ramp_nonneg (v : ℝ) : 0 ≤ ramp v := by
  rw [← integral_ramp]; exact integral_nonneg fun _ => le_max_right _ _

/-- Linear lower bound, `Ψ(v) ≥ v`. -/
lemma rampGap_ge_linear (v : ℝ) : v / 2 - c ≤ rampGap v := by
  have h := ramp_nonneg (-v)
  rw [ramp_neg] at h
  unfold rampGap; linarith

/-- Between two distant atoms of the comb. -/
lemma comb_inner {t v : ℝ} (ht : 4.2 ≤ t) (hv : |v| ≤ t / 2) : v ^ 2 / 2 ≤ t * rampGap v := by
  have key : ∀ v, 0 ≤ v → v ≤ t / 2 → v ^ 2 / 2 ≤ t * rampGap v := by
    intro v h0 h1
    rcases le_total v 1.6 with h | h
    · have h2 := rampGap_ge_quartic h0
      have h3 : 0.156 * v ^ 2 ≤ c * (v ^ 2 / 2 - v ^ 4 / 24) := by
        have h4 : v ^ 2 ≤ 2.56 := by nlinarith
        have h5 : 0.3933 * v ^ 2 ≤ v ^ 2 / 2 - v ^ 4 / 24 := by nlinarith [sq_nonneg v]
        have h6 := peakDensity_gt
        have h7 : 0 ≤ v ^ 2 / 2 - v ^ 4 / 24 := le_trans (by positivity) h5
        nlinarith [sq_nonneg v]
      have h8 : 0.156 * v ^ 2 ≤ rampGap v := h3.trans h2
      nlinarith [sq_nonneg v]
    · have h2 := rampGap_ge_linear v
      have h3 := peakDensity_lt
      nlinarith
  rcases le_total 0 v with h | h
  · exact key v h ((le_abs_self v).trans hv)
  · have := key (-v) (by linarith) ((neg_le_abs v).trans hv)
    rwa [rampGap_neg, neg_sq] at this

/-- Between the origin and the first positive atom of the comb. -/
lemma comb_first {a x : ℝ} (ha : 5 ≤ a) (h0 : 0 ≤ x) (h1 : x ≤ a + (a - 2 * c) / 2) :
    x ^ 2 / 2 - a * ramp (x - a + 2 * c ^ 2 / a) ≤ (a - 2 * c) / 2 * x := by
  have hc1 := peakDensity_gt
  have hc2 := peakDensity_lt
  have ha0 : 0 < a := by linarith
  rcases le_total x (a - 2 * c) with h | h
  · have := mul_nonneg ha0.le (ramp_nonneg (x - a + 2 * c ^ 2 / a))
    nlinarith
  · obtain ⟨v, rfl⟩ : ∃ v, x = a + v := ⟨x - a, by ring⟩
    have hs : a + v - a + 2 * c ^ 2 / a = v + 2 * c ^ 2 / a := by ring
    have he : 0 ≤ 2 * c ^ 2 / a := by positivity
    have hr : a * ramp (v + 2 * c ^ 2 / a) =
        a * rampGap (v + 2 * c ^ 2 / a) + a * v / 2 + c ^ 2 + a * c := by
      unfold rampGap; field_simp; ring
    rw [hs, hr]
    suffices hm : v ^ 2 / 2 + c * v - c ^ 2 ≤ a * rampGap (v + 2 * c ^ 2 / a) by nlinarith
    rcases le_total v 0 with hv | hv
    · have := mul_nonneg ha0.le (rampGap_nonneg (v + 2 * c ^ 2 / a))
      have h5 : -(2 * c) ≤ v := by linarith
      nlinarith
    · have hG : a * rampGap v ≤ a * rampGap (v + 2 * c ^ 2 / a) :=
        mul_le_mul_of_nonneg_left (rampGap_mono hv (by linarith)) ha0.le
      refine le_trans ?_ hG
      rcases le_total v 1.6 with h6 | h6
      · have h2 := rampGap_ge_quartic hv
        have h4 : v ^ 2 ≤ 2.56 := by nlinarith
        have h5 : 0.3933 * v ^ 2 ≤ v ^ 2 / 2 - v ^ 4 / 24 := by nlinarith [sq_nonneg v]
        have h7 : c * (0.3933 * v ^ 2) ≤ rampGap v :=
          (mul_le_mul_of_nonneg_left h5 (by linarith)).trans h2
        have h8 : 0.1568 * v ^ 2 ≤ rampGap v := by nlinarith [sq_nonneg v]
        have h9 : 0.784 * v ^ 2 ≤ a * rampGap v := by nlinarith [sq_nonneg v, rampGap_nonneg v]
        have h10 : c * v ≤ 0.399 * v := by nlinarith
        have h11 : 0.159 ≤ c ^ 2 := by nlinarith
        nlinarith [sq_nonneg (v - 0.7)]
      · have h2 := mul_le_mul_of_nonneg_left (rampGap_ge_linear v) ha0.le
        refine le_trans ?_ h2
        have h3 : v ≤ a / 2 - c := by linarith
        have h4 : 0 ≤ (v - 1.6) * (a / 2 - c - v) := mul_nonneg (by linarith) (by linarith)
        have h5 : 0 ≤ (v - 1.6) * (a / 4 - 0.8 - c / 2) := mul_nonneg (by linarith) (by linarith)
        have h6 : 0.401 * a ≤ (0.8 - c) * a := by nlinarith
        nlinarith

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
