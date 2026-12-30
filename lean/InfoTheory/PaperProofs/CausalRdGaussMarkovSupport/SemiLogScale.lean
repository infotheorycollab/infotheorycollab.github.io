import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.SemiLogEntropy
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.GmDensity

/-!
# Theorem 2 at a general scale, and Gaussian convolutions
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace TG

lemma integrable_comp_scale {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun y => σ * f (σ * y)) ∧ ∫ y, σ * f (σ * y) = ∫ x, f x := by
  refine ⟨(hf.comp_mul_left' hσ.ne').const_mul σ, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hσ), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]

/-- **Theorem 2 (extremal entropy).** Let `p` be a probability density that is positive exactly on a
measurable convex set `S ⊆ ℝ`, has a finite second moment and integrable `p log p`, and is such that
`log p + x²/(2σ²)` is convex on `S`. Then its variance `v` is positive and
`h(p) ≤ log σ + H_max(v/σ²)`. -/
theorem semilog_extremal {σ : ℝ} (hσ : 0 < σ) {S : Set ℝ} (hS : Convex ℝ S) (hSm : MeasurableSet S)
    {p : ℝ → ℝ} (hpos : ∀ x ∈ S, 0 < p x) (hzero : ∀ x ∉ S, p x = 0)
    (hconv : ConvexOn ℝ S fun x => log (p x) + x ^ 2 / (2 * σ ^ 2))
    (i0 : Integrable p) (i2 : Integrable fun x => x ^ 2 * p x)
    (ih : Integrable fun x => negMulLog (p x)) (h1 : ∫ x, p x = 1) :
    0 < (∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2 ∧
    ∫ x, negMulLog (p x)
      ≤ log σ + Hmax (((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2) / σ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have i1 : Integrable fun x => x * p x := by
    have hp0 : ∀ x, 0 ≤ p x := fun x => by
      by_cases hx : x ∈ S
      · exact (hpos x hx).le
      · rw [hzero x hx]
    refine (i0.add i2).mono' (aestronglyMeasurable_id.mul i0.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (hp0 x)]
    simp only [Pi.add_apply]
    have h2 : |x| ≤ 1 + x ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
    have := mul_le_mul_of_nonneg_right h2 (hp0 x)
    linarith
  set T : Set ℝ := {y | σ * y ∈ S} with hT
  have hTm : MeasurableSet T := (measurable_const_mul σ) hSm
  have hTc : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    have h := hS hx hy ha hb hab
    simp only [smul_eq_mul] at h
    show σ * (a • x + b • y) ∈ S
    simp only [smul_eq_mul]
    convert h using 1; ring
  set g : ℝ → ℝ := fun y => log (p (σ * y)) + (σ * y) ^ 2 / (2 * σ ^ 2) + log σ with hg
  have hgc : ConvexOn ℝ T g := by
    refine ⟨hTc, fun x hx y hy a b ha hb hab => ?_⟩
    have h := hconv.2 hx hy ha hb hab
    simp only [smul_eq_mul, hg] at h ⊢
    have e : σ * (a * x + b * y) = a * (σ * x) + b * (σ * y) := by ring
    have e2 : a * log σ + b * log σ = log σ := by rw [← add_mul, hab, one_mul]
    rw [e]; nlinarith
  set q : ℝ → ℝ := fun y => σ * p (σ * y) with hq
  have hqe : q = T.indicator fun y => exp (g y - y ^ 2 / 2) := by
    funext y
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy]
      have hp := hpos _ hy
      simp only [hq, hg]
      rw [show log (p (σ * y)) + (σ * y) ^ 2 / (2 * σ ^ 2) + log σ - y ^ 2 / 2
        = log σ + log (p (σ * y)) by field_simp; ring, exp_add, exp_log hσ, exp_log hp]
    · rw [Set.indicator_of_notMem hy]
      simp only [hq]; rw [hzero _ hy, mul_zero]
  obtain ⟨q0, e0⟩ := integrable_comp_scale hσ i0
  obtain ⟨q1, e1⟩ := integrable_comp_scale hσ i1
  obtain ⟨q2, e2⟩ := integrable_comp_scale hσ i2
  obtain ⟨qh, eh⟩ := integrable_comp_scale hσ ih
  have f1 : ∀ y, y * q y = σ⁻¹ * (σ * (σ * y * p (σ * y))) := by
    intro y; simp only [hq]; field_simp
  have f2 : ∀ y, y ^ 2 * q y = (σ ^ 2)⁻¹ * (σ * ((σ * y) ^ 2 * p (σ * y))) := by
    intro y; simp only [hq]; field_simp
  have fh : ∀ y, negMulLog (q y) = 1 * (σ * negMulLog (p (σ * y))) + -log σ * (σ * p (σ * y)) := by
    intro y
    by_cases hy : p (σ * y) = 0
    · simp only [hq, hy]; simp
    · simp only [hq, negMulLog]; rw [log_mul hσ.ne' hy]; ring
  have m1 : ∫ y, y * q y = σ⁻¹ * ∫ x, x * p x := by
    simp_rw [f1]; rw [integral_const_mul, e1]
  have m2 : ∫ y, y ^ 2 * q y = (σ ^ 2)⁻¹ * ∫ x, x ^ 2 * p x := by
    simp_rw [f2]; rw [integral_const_mul, e2]
  obtain ⟨jh, eh'⟩ := lin2 (F := fun y => negMulLog (q y)) qh q0 fh
  have j2 : Integrable fun y => y ^ 2 * q y := by simp_rw [f2]; exact q2.const_mul _
  obtain ⟨k1, k2⟩ := semilog_entropy hTc hTm hgc hqe q0 j2 jh (e0.trans h1)
  have hv : (∫ y, y ^ 2 * q y) - (∫ y, y * q y) ^ 2
      = ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2) / σ ^ 2 := by
    rw [m1, m2]; field_simp
  rw [hv] at k1 k2
  rw [eh', eh, e0, h1] at k2
  refine ⟨(div_pos_iff_of_pos_right hσ2).1 k1, by linarith⟩

attribute [local irreducible] GM.φ GM.next in
/-- Every Gaussian convolution `ν * N(0, σ²)` satisfies the convexity hypothesis of Theorem 2. -/
theorem gaussian_conv_semilog {σ : ℝ} (hσ : 0 < σ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∀ y, 0 < ∫ x, σ⁻¹ * GM.φ ((y - x) / σ) ∂ν) ∧
    ConvexOn ℝ Set.univ fun y => log (∫ x, σ⁻¹ * GM.φ ((y - x) / σ) ∂ν) + y ^ 2 / (2 * σ ^ 2) := by
  obtain ⟨g, hg, hge⟩ := GM.next_slc (μ := ν) (a := σ⁻¹) (X := fun x : ℝ => x) measurable_id
    (A := Set.univ) (by simp)
  have e : ∀ y, ∫ x, σ⁻¹ * GM.φ ((y - x) / σ) ∂ν = σ⁻¹ * exp (g (y / σ) - (y / σ) ^ 2 / 2) := by
    intro y
    rw [integral_const_mul, ← hge]
    unfold GM.next
    rw [Measure.restrict_univ]
    have e0 : (fun x : ℝ => GM.φ ((y - x) / σ)) = fun x => GM.φ (y / σ - σ⁻¹ * x) := by
      funext x; rw [show (y - x) / σ = y / σ - σ⁻¹ * x by ring]
    rw [e0]
  refine ⟨fun y => by rw [e]; positivity, convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have h := hg.2 (Set.mem_univ (x / σ)) (Set.mem_univ (y / σ)) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  have l : ∀ y, log (∫ x, σ⁻¹ * GM.φ ((y - x) / σ) ∂ν) + y ^ 2 / (2 * σ ^ 2)
      = log σ⁻¹ + g (y / σ) := by
    intro y
    rw [e, log_mul (inv_pos.2 hσ).ne' (exp_pos _).ne', log_exp]; field_simp; ring
  rw [l, l, l]
  have e1 : (s * x + t * y) / σ = s * (x / σ) + t * (y / σ) := by ring
  have e2 : s * log σ⁻¹ + t * log σ⁻¹ = log σ⁻¹ := by rw [← add_mul, hst, one_mul]
  rw [e1]; nlinarith

/-- The interval restriction (renormalized) keeps the convexity hypothesis. -/
theorem semilog_restrict {σ c : ℝ} (hc : 0 < c) {S T : Set ℝ} (hT : Convex ℝ T) (hTS : T ⊆ S)
    {p : ℝ → ℝ} (hpos : ∀ x ∈ S, 0 < p x)
    (hconv : ConvexOn ℝ S fun x => log (p x) + x ^ 2 / (2 * σ ^ 2)) :
    ConvexOn ℝ T fun x => log (p x / c) + x ^ 2 / (2 * σ ^ 2) := by
  refine ⟨hT, fun x hx y hy s t hs ht hst => ?_⟩
  have h := hconv.2 (hTS hx) (hTS hy) hs ht hst
  have hz := hT hx hy hs ht hst
  simp only [smul_eq_mul] at h hz ⊢
  rw [log_div (hpos _ (hTS hz)).ne' hc.ne', log_div (hpos _ (hTS hx)).ne' hc.ne',
    log_div (hpos _ (hTS hy)).ne' hc.ne']
  have e2 : s * log c + t * log c = log c := by rw [← add_mul, hst, one_mul]
  nlinarith

end TG
end InfoTheory.PaperProofs.CausalRdGaussMarkov
