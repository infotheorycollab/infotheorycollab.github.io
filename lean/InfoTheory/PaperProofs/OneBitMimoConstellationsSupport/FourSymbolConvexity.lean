import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolHessian
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowMarginalGeometry

/-! Strict convexity in each closed large-margin orthant. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set

noncomputable def fourSymbolEntropyPayoff (β : ℝ) (z : ℝ × ℝ) : ℝ :=
  gaussianConditionalEntropy z.1 + gaussianConditionalEntropy z.2 +
    β * gaussianSignMean z.1 * gaussianSignMean z.2

theorem fourSymbolEntropyPayoff_eq (β : ℝ) (z : ℝ × ℝ) :
    fourSymbolEntropyPayoff β z = 2 * log 2 - marginPayoff 0 0 β 0 z.1 z.2 := by
  simp only [fourSymbolEntropyPayoff, gaussianEntropy_eq_log_sub_divergence, marginPayoff, zero_mul, sub_zero, add_zero]
  ring

/-- Positive curvature along every nonconstant line in the large-margin domain. -/
theorem fourSymbolEntropyPayoff_line_curvature {β u v p q s : ℝ}
    (hβ : |β| ≤ (12/100 : ℝ)) (hu : (3/2 : ℝ) ≤ u + p * s) (hv : (3/2 : ℝ) ≤ v + q * s)
    (hn : p ≠ 0 ∨ q ≠ 0) :
    0 < deriv (deriv (fun t => fourSymbolEntropyPayoff β (u + p * t, v + q * t))) s := by
  let F := fun t => fourSymbolEntropyPayoff β (u + p * t, v + q * t)
  let G := fun t => marginPayoff 0 0 β 0 (u + p * t) (v + q * t)
  have hd : deriv F = fun t => -deriv G t := by
    funext t
    have h : HasDerivAt G (deriv G t) t := by
      have hg := analyticAt_marginPayoff 0 0 β 0 (u + p * t, v + q * t)
      have ha : AnalyticAt ℝ (fun s : ℝ => (u + p * s, v + q * s)) t := by fun_prop
      exact (hg.comp (f := fun s : ℝ => (u + p * s, v + q * s)) (x := t) ha).differentiableAt.hasDerivAt
    have hf : F = fun t => 2 * log 2 - G t := funext fun t => fourSymbolEntropyPayoff_eq β _
    rw [hf]
    have hdiff : HasDerivAt (fun t => 2 * log 2 - G t) (0 - deriv G t) t :=
      (hasDerivAt_const t (2 * log 2)).sub h
    simpa only [zero_sub] using hdiff.deriv
  change 0 < deriv (deriv F) s
  rw [hd]
  change 0 < deriv (-deriv G) s
  rw [(marginPayoff_hasDerivAt_deriv_line 0 0 β 0 u v p q s).neg.deriv]
  simp only [marginCurvatureVV, marginCurvatureUU, marginCurvatureUV, zero_mul, sub_zero, zero_sub]
  have h := fourSymbol_entropy_hessian_pos hu hv hβ hn
  rw [gaussianEntropy_secondDeriv_eq_neg, gaussianEntropy_secondDeriv_eq_neg] at h
  nlinarith only [h]

/-- The entropy and sign interaction are strictly convex throughout the
domain of the two inner minimizations. -/
theorem strictConvexOn_fourSymbolEntropyPayoff {β : ℝ} (hβ : |β| ≤ (12/100 : ℝ)) :
    StrictConvexOn ℝ (Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) (fourSymbolEntropyPayoff β) := by
  refine ⟨(convex_Ici _).prod (convex_Ici _), ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let p := y.1 - x.1
  let q := y.2 - x.2
  let F := fun t => fourSymbolEntropyPayoff β (x.1 + p * t, x.2 + q * t)
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h
    exact hxy (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  have hcont : Continuous F := by
    have hg : Continuous gaussianConditionalEntropy := by
      rw [gaussianEntropy_eq_log_sub_divergence]
      refine continuous_const.sub (continuous_iff_continuousAt.mpr ?_)
      exact fun t => (gaussianDivergence_hasDerivAt_sign t).continuousAt
    have hm : Continuous gaussianSignMean := continuous_gaussianSignMean
    unfold F fourSymbolEntropyPayoff
    fun_prop
  have hF : StrictConvexOn ℝ (Icc (0 : ℝ) 1) F := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hcont.continuousOn
    intro t ht
    have hu : (3/2 : ℝ) ≤ x.1 + p * t := by
      have h₁ := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ht.2)
      have h₂ := mul_nonneg (sub_nonneg.mpr hy.1) ht.1
      dsimp [p]
      nlinarith only [h₁, h₂]
    have hv : (3/2 : ℝ) ≤ x.2 + q * t := by
      have h₁ := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ht.2)
      have h₂ := mul_nonneg (sub_nonneg.mpr hy.2) ht.1
      dsimp [q]
      nlinarith only [h₁, h₂]
    exact fourSymbolEntropyPayoff_line_curvature hβ hu hv hpq
  have h₀ : F 0 = fourSymbolEntropyPayoff β x := by simp [F]
  have h₁ : F 1 = fourSymbolEntropyPayoff β y := by simp [F, p, q]
  have hW : F (a • (0 : ℝ) + b • 1) = fourSymbolEntropyPayoff β (a • x + b • y) := by
    simp only [F, smul_eq_mul, mul_zero, zero_add, mul_one]
    congr 1
    apply Prod.ext
    · change x.1 + (y.1 - x.1) * b = a * x.1 + b * y.1
      linear_combination -x.1 * hab
    · change x.2 + (y.2 - x.2) * b = a * x.2 + b * y.2
      linear_combination -x.2 * hab
  simpa only [hW, h₀, h₁] using hF.2 (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ≠ 1) ha hb hab

/-- The tangent to the entropy interaction along a feasible segment is a global lower bound. -/
theorem fourSymbolEntropyPayoff_tangent {β : ℝ} (hβ : |β| ≤ (12/100 : ℝ))
    {x y : ℝ × ℝ} (hx : x ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ))
    (hy : y ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) :
    deriv (fourSymbolEntropyPayoff β ∘ AffineMap.lineMap (k := ℝ) x y) 0 ≤
      fourSymbolEntropyPayoff β y - fourSymbolEntropyPayoff β x := by
  let L := AffineMap.lineMap (k := ℝ) x y
  let F := fourSymbolEntropyPayoff β ∘ L
  have hC := (strictConvexOn_fourSymbolEntropyPayoff hβ).convexOn.comp_affineMap L
  have h₀ : (0 : ℝ) ∈ L ⁻¹' (Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) := by simpa [L] using hx
  have h₁ : (1 : ℝ) ∈ L ⁻¹' (Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) := by simpa [L] using hy
  have hl (t : ℝ) : L t = (x.1 + (y.1 - x.1) * t, x.2 + (y.2 - x.2) * t) := by
    rw [show L t = _ from AffineMap.lineMap_apply_module' x y t]
    apply Prod.ext <;> simp <;> ring
  have hdiff : DifferentiableAt ℝ F 0 := by
    have ha : AnalyticAt ℝ (fun t : ℝ => (x.1 + (y.1 - x.1) * t, x.2 + (y.2 - x.2) * t)) 0 := by
      fun_prop
    have hG := (analyticAt_marginPayoff 0 0 β 0 _).comp ha
    have he : F = fun t => 2 * log 2 -
        marginPayoff 0 0 β 0 (x.1 + (y.1 - x.1) * t) (x.2 + (y.2 - x.2) * t) := by
      funext t
      simp only [F, Function.comp_apply, hl, fourSymbolEntropyPayoff_eq]
    rw [he]
    exact (hG.differentiableAt.hasDerivAt.const_sub (2 * log 2)).differentiableAt
  have h := hC.deriv_le_slope h₀ h₁ zero_lt_one hdiff
  simpa only [slope_def_field, sub_zero, div_one, L, Function.comp_apply,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using h

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``fourSymbolEntropyPayoff_eq, ``fourSymbolEntropyPayoff_line_curvature, ``strictConvexOn_fourSymbolEntropyPayoff,
      ``fourSymbolEntropyPayoff_tangent] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
