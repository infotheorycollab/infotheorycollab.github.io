import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodRows
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapIdealPacking

/-! Exact first moment of the Gaussian information density under its tilt. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem standard_gaussian_square :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa using h

/-- The two normal scores in the log likelihood each have unit second
moment under the true pair law. The remaining mean is minus the log of
the normalized innovation standard deviation. -/
theorem gaussian_likelihood_mean {a b ρ c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : c^2 = 1-ρ^2) :
    (∫ p, gaussianIota a b ρ c p * exp (gaussianIota a b ρ c p)
      ∂(normalSD b).prod (normalSD a)) = -log c := by
  let μ := (normalSD b).prod (normalSD a)
  let f := gaussianIota a b ρ c
  let L := fun p => ENNReal.ofReal (exp (f p))
  let J := μ.withDensity L
  let Y := fun p : ℝ × ℝ => p.1/b
  let R := fun p : ℝ × ℝ => (p.1/b - ρ*(p.2/a))/c
  have hf : Measurable f := by unfold f gaussianIota; fun_prop
  have hL : Measurable L := hf.exp.ennreal_ofReal
  have hY : Measurable Y := by unfold Y; fun_prop
  have hR : Measurable R := by unfold R; fun_prop
  have hx (y : ℝ) : (∫ x, exp (f (y,x)) ∂normalSD a) = 1 := by
    have h := gaussianPacking_normalized (b := b) ha hc hr (fun _ : Fin 1 => y)
    unfold blockLog books at h
    simp_rw [Real.exp_sum] at h
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin 1 => ℝ)
      (fun _ u => exp (gaussianIota a b ρ c (y,u)))] at h
    simpa [f] using h
  have hfst : J.map Prod.fst = normalSD b := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs, show J = μ.withDensity L from rfl, withDensity_apply _ (measurable_fst hs),
      ← lintegral_indicator (measurable_fst hs), lintegral_prod _
        (hL.indicator (measurable_fst hs)).aemeasurable]
    have hin (y : ℝ) : Integrable (fun x => exp (f (y,x))) (normalSD a) := by
      by_contra h
      simpa [integral_undef h] using hx y
    have step (y : ℝ) : (∫⁻ x, (Prod.fst ⁻¹' s).indicator L (y,x) ∂normalSD a) =
        s.indicator 1 y := by
      by_cases hy : y ∈ s
      · simp only [mem_preimage, hy, indicator_of_mem, L]
        rw [← ofReal_integral_eq_lintegral_ofReal (hin y)
          (ae_of_all _ fun _ => (exp_pos _).le), hx, ENNReal.ofReal_one]
        rfl
      · simp [hy]
    simp_rw [step]
    rw [lintegral_indicator_one hs]
  have hy : J.map Y = gaussianReal 0 1 := by
    change J.map ((fun y : ℝ => y/b) ∘ Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst, hfst, normalSD,
      gaussianReal_map_div_const, zero_div]
    congr 1
    have hnn : (b^2).toNNReal = (⟨b^2, sq_nonneg _⟩ : ℝ≥0) :=
      NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
    rw [hnn]
    exact div_self (show (⟨b^2, sq_nonneg b⟩ : ℝ≥0) ≠ 0 by
      intro h0
      exact pow_ne_zero 2 hb.ne' (congrArg NNReal.toReal h0))
  have hswap : J.map Prod.swap =
      ((normalSD a).prod (normalSD b)).withDensity (L ∘ Prod.swap) := by
    ext s hs
    rw [Measure.map_apply measurable_swap hs, show J = μ.withDensity L from rfl,
      withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs]
    have hm : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        ((normalSD b).prod (normalSD a)) ((normalSD a).prod (normalSD b)) :=
      Measure.measurePreserving_swap
    exact hm.setLIntegral_comp_preimage hs (hL.comp measurable_swap)
  have hrLaw : J.map R = gaussianReal 0 1 := by
    let Q := fun x y : ℝ => (y/b - ρ*(x/a))/c
    have hq : Measurable (Function.uncurry Q) := by unfold Q Function.uncurry; fun_prop
    rw [show R = Function.uncurry Q ∘ Prod.swap from rfl, ← Measure.map_map hq measurable_swap,
      hswap]
    ext s hs
    rw [Measure.map_apply hq hs, withDensity_apply _ (hq hs), ← lintegral_indicator (hq hs),
      lintegral_prod _ (((hL.comp measurable_swap).indicator (hq hs)).aemeasurable)]
    have hrow (x : ℝ) : ((normalSD b).withDensity (fun y => L (y,x))).map (Q x) =
        gaussianReal 0 1 := by
      rw [show (normalSD b).withDensity (fun y => L (y,x)) = _ from
        gaussian_scalar_likelihood (a := a) (ρ := ρ) hb hc x]
      have he : Q x = (fun z : ℝ => z/(b*c)) ∘
          (fun y : ℝ => y - b*(ρ*(x/a))) := by
        funext y
        simp only [Q, Function.comp_apply]
        field_simp
      rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
        gaussianReal_map_sub_const, sub_self, gaussianReal_map_div_const, zero_div]
      congr 1
      rw [show ((b*c)^2).toNNReal = (⟨(b*c)^2, sq_nonneg _⟩ : ℝ≥0) from
        NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))]
      exact div_self (show (⟨(b*c)^2, sq_nonneg (b*c)⟩ : ℝ≥0) ≠ 0 by
        intro h0
        exact pow_ne_zero 2 (mul_ne_zero hb.ne' hc.ne') (congrArg NNReal.toReal h0))
    have step (x : ℝ) :
        (∫⁻ y, (Function.uncurry Q ⁻¹' s).indicator (L ∘ Prod.swap) (x,y) ∂normalSD b) =
          gaussianReal 0 1 s := by
      rw [← hrow x, Measure.map_apply (Measurable.of_uncurry_left hq) hs, withDensity_apply _
        (Measurable.of_uncurry_left hq hs), ← lintegral_indicator (Measurable.of_uncurry_left hq hs)]
      rfl
    simp_rw [step]
    simp
  have : IsProbabilityMeasure J := ⟨by
    have h := congrArg (fun m : Measure ℝ => m univ) hfst
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h⟩
  have aux (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hm : J.map g = gaussianReal 0 1) :
      Integrable (fun p => (g p)^2) J ∧ (∫ p, (g p)^2 ∂J) = 1 := by
    constructor
    · apply (integrable_map_measure (g := fun x : ℝ => x^2) (by fun_prop) hg.aemeasurable).mp
      rw [hm]
      exact (memLp_id_gaussianReal 2).integrable_sq
    · rw [← integral_map hg.aemeasurable (f := fun x : ℝ => x^2) (by fun_prop), hm]
      exact standard_gaussian_square
  obtain ⟨hyi, hyv⟩ := aux Y hY hy
  obtain ⟨hri, hrv⟩ := aux R hR hrLaw
  calc
    _ = ∫ p, f p ∂J := by
      rw [show J = μ.withDensity L from rfl, integral_withDensity_eq_integral_toReal_smul hL
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [L, ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]
      exact integral_congr_ae (ae_of_all _ fun p => mul_comm (f p) (exp (f p)))
    _ = -log c := by
      change (∫ p, -log c + (Y p)^2/2 - (R p)^2/2 ∂J) = _
      have hf₁ : Integrable (fun p => -log c + (Y p)^2/2) J :=
        (integrable_const _).add (hyi.div_const _)
      have hf₂ : Integrable (fun p => (R p)^2/2) J := hri.div_const _
      rw [integral_sub hf₁ hf₂, integral_add (integrable_const (-log c)) (hyi.div_const 2),
        integral_const, probReal_univ, one_smul, integral_div, integral_div, hyv, hrv]
      ring

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``gaussian_likelihood_mean
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "gaussian_likelihood_mean depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
