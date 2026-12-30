import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorHermite
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorTaylor

/-!
# Pointwise approximation of each reflected Gaussian factor
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem gaussPdf_le_exp_neg_half_sq (z : ℝ) :
    gaussPdf z ≤ Real.exp (-(z ^ 2) / 2) := by
  unfold gaussPdf
  refine mul_le_of_le_one_left (Real.exp_nonneg _) ?_
  rw [inv_le_one_iff₀]
  exact Or.inr (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))

/-- The near region uses the Taylor remainder. The far region uses the finite
polynomial envelope and Gaussian displacement penalty. -/
theorem weighted_gauss_taylor_pointwise (pos : Bool) {C γ x r L K δ R U W E : ℝ}
    {k N : ℕ} (hC : 0 < C) (hx : 0 < x) (hK : 0 ≤ K)
    (hN₁ : (N : ℝ) ≤ L) (hN₂ : L ≤ 2 * ((N + 1 : ℕ) : ℝ))
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 4) (hδ₂ : 2 * δ ≤ Real.exp (-(1 + 2 * K)))
    (hR : |(r - x) / x| ≤ R)
    (hnear : 2 * Real.exp (W - K * L) ≤ E)
    (hfar : Real.exp (U - (δ * x) ^ 2 / 2) +
      Real.exp (W + ((3 / 2 : ℝ) + Real.log (max 1 (2 * R))) * L - (δ * x) ^ 2 / 2) ≤ E) :
    let t := (r - x) / x
    let a := if pos then -(γ * x ^ 2 / 4) else γ * x ^ 2 / 4
    let b := if pos then -(γ * x ^ 2 / 8) else γ * x ^ 2 / 8
    let w (s : ℝ) := Real.sqrt (gammaInputWeight C γ k (s ^ 2 / 4))
    let U₀ := if pos then w r ^ 2 / w x else w x
    let poly := ∑ m ∈ Finset.range (N + 1), phiCoeff pos a b k m * t ^ m
    |a| + |b| / 2 + 4 * (k : ℝ) ≤ L →
    w r ≤ Real.exp W → |U₀| ≤ Real.exp U →
    |U₀ - w r * poly| * gaussPdf (x - r) ≤ E := by
  intro t a b w U₀ poly hab hw hU
  have hw₀ : 0 ≤ w r := Real.sqrt_nonneg _
  have hg₀ : 0 ≤ gaussPdf (x - r) := by unfold gaussPdf; positivity
  by_cases ht : |t| ≤ δ
  · have hr : 0 < r := by
      have htlo : -(1 / 4 : ℝ) ≤ t := (abs_le.mp (ht.trans hδ₁)).1
      have htr : t * x = r - x := by dsimp [t]; field_simp
      nlinarith only [mul_le_mul_of_nonneg_right htlo hx.le, htr, hx]
    have hwr : 0 < w r := by
      apply Real.sqrt_pos.mpr
      unfold gammaInputWeight
      positivity
    let Φ := Real.exp (a * t + b * t ^ 2) *
      if pos then (1 + t) ^ (2 * k) else ((1 + t) ^ (2 * k))⁻¹
    have hratio := sqrt_gammaInputWeight_ratio (γ := γ) (r := r) hC hx k
    have hΦ : U₀ = w r * Φ := by
      cases pos with
      | false =>
        have hΦeq : w x / w r = Φ := hratio.1
        change w x = w r * Φ
        rw [← hΦeq]
        field_simp [hwr.ne']
      | true =>
        have hΦeq : w r / w x = Φ := hratio.2
        change w r ^ 2 / w x = w r * Φ
        rw [← hΦeq, ← mul_div_assoc, ← sq]
    have htail : |Φ - poly| ≤ 2 * Real.exp (-(K * L)) :=
      phi_truncation_remainder_le_exp pos hab hK hN₂ (ht.trans hδ₁)
        ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans hδ₂)
    have hg₁ : gaussPdf (x - r) ≤ 1 :=
      (gaussPdf_le_exp_neg_half_sq _).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - r)]))
    rw [hΦ, ← mul_sub, abs_mul, abs_of_nonneg hw₀]
    calc
      _ ≤ (Real.exp W * (2 * Real.exp (-(K * L)))) * 1 :=
        mul_le_mul (mul_le_mul hw htail (abs_nonneg _) (Real.exp_nonneg _)) hg₁ hg₀ (by positivity)
      _ = 2 * Real.exp (W - K * L) := by
        rw [mul_one, show W - K * L = W + -(K * L) by ring, Real.exp_add]
        ring
      _ ≤ _ := hnear
  · let Z := ((3 / 2 : ℝ) + Real.log (max 1 (2 * R))) * L
    have hp : |poly| ≤ Real.exp Z := phi_truncation_abs_le_exp pos hab hN₁ hR
    have hdist : δ * x ≤ |x - r| := by
      have habs : |t| * x = |x - r| := by
        dsimp [t]
        rw [abs_div, abs_of_pos hx, div_mul_cancel₀ _ hx.ne', abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right (le_of_not_ge ht) hx.le).trans_eq habs
    have hg : gaussPdf (x - r) ≤ Real.exp (-(δ * x) ^ 2 / 2) := by
      refine (gaussPdf_le_exp_neg_half_sq _).trans (Real.exp_le_exp.mpr ?_)
      have hs := pow_le_pow_left₀ (mul_nonneg hδ₀ hx.le) hdist 2
      rw [sq_abs] at hs
      linarith only [hs]
    have hu : |U₀ - w r * poly| ≤ Real.exp U + Real.exp (W + Z) := by
      refine (abs_sub _ _).trans (add_le_add hU ?_)
      rw [abs_mul, abs_of_nonneg hw₀, Real.exp_add]
      exact mul_le_mul hw hp (abs_nonneg _) (Real.exp_nonneg _)
    calc
      _ ≤ (Real.exp U + Real.exp (W + Z)) * Real.exp (-(δ * x) ^ 2 / 2) :=
        mul_le_mul hu hg hg₀ (by positivity)
      _ = Real.exp (U - (δ * x) ^ 2 / 2) + Real.exp (W + Z - (δ * x) ^ 2 / 2) := by
        rw [add_mul, ← Real.exp_add, ← Real.exp_add]
        congr 2 <;> ring
      _ ≤ _ := hfar

run_cmd do
  let result := ``weighted_gauss_taylor_pointwise
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
