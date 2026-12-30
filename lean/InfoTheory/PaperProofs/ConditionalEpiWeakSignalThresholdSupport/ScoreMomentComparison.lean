import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeightedProjection
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MomentMatrix
import Mathlib.MeasureTheory.Integral.Prod
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem prod_add_sq_eq {f g : E → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 P)
    (hmean : (∫ x, g x ∂P) = 0) :
    (∫ z : E × E, (f z.1 + g z.2)^2 ∂Q.prod P) =
      (∫ x, (f x)^2 ∂Q) + (∫ x, (g x)^2 ∂P) := by
  have hf₂ := hf.integrable_sq.comp_fst (ν := P)
  have hg₂ := hg.integrable_sq.comp_snd (μ := Q)
  have hfg := ((hf.integrable (by norm_num)).smul_prod
    (hg.integrable (by norm_num))).const_mul (2:ℝ)
  have h₁ : (∫ z : E × E, (f z.1)^2 ∂Q.prod P) = ∫ x, (f x)^2 ∂Q := by
    simpa using (integral_prod_mul (μ := Q) (ν := P) (fun x => (f x)^2) (fun _ => 1))
  have h₂ : (∫ z : E × E, (g z.2)^2 ∂Q.prod P) = ∫ x, (g x)^2 ∂P := by
    simpa using (integral_prod_mul (μ := Q) (ν := P) (fun _ => 1) (fun x => (g x)^2))
  have hfg' : Integrable (fun z : E × E => 2 * (f z.1 * g z.2)) (Q.prod P) := hfg
  have hsum : Integrable (fun z : E × E => f z.1 ^ 2 + 2 * (f z.1 * g z.2)) (Q.prod P) :=
    hf₂.add hfg'
  simp_rw [add_sq, mul_assoc]
  rw [integral_add hsum hg₂, integral_add hf₂ hfg', integral_const_mul,
    integral_prod_mul (μ := Q) (ν := P) f g, hmean, mul_zero, mul_zero, add_zero, h₁, h₂]

open Weak CR ContinuousLinearMap

theorem score_projection_second {b : E → E} (hb : Measurable b)
    {J : E →L[ℝ] E} (hJ : Moments (Q.map b) J) (v : E) :
    (∫ x, ⟪v,b x⟫^2 ∂Q) = ⟪v,J v⟫ := by
  have hmeas : Continuous (fun x : E => ⟪v,x⟫^2) := (innerSL ℝ v).continuous.pow 2
  exact (integral_map hb.aemeasurable hmeas.aestronglyMeasurable).symm.trans (hJ.project v)

/-- The candidate score and the projected score differ by a positive semidefinite
second-moment matrix, witnessed in each direction by the squared residual. -/
theorem score_moment_difference {a b g : E → E}
    (ha : Score Q a) (hb : Score P b) (hg : Score (Q ∗ P) g)
    (A B : E →L[ℝ] E) (hAB : A.adjoint + B.adjoint = ContinuousLinearMap.id ℝ E)
    {J M L : E →L[ℝ] E}
    (hJ : Moments (Q.map a) J) (hM : Moments (P.map b) M) (hL : Moments ((Q ∗ P).map g) L)
    (hmean : ∫ x, b x ∂P = 0) (v : E) :
    ⟪v,(A.comp (J.comp A.adjoint) + B.comp (M.comp B.adjoint) - L) v⟫ =
      ∫ z : E × E, ⟪v,A (a z.1)+B (b z.2)-g (z.1+z.2)⟫^2 ∂Q.prod P := by
  let U (z : E × E) := z.1+z.2
  let F (z : E × E) := A (a z.1)+B (b z.2)
  let D := innerSL ℝ v
  have hU : Measurable U := measurable_fst.add measurable_snd
  haveI : IsProbabilityMeasure ((Q.prod P).map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have ha₂ : MemLp a 2 Q := (memLp_two_iff_integrable_sq_norm
    ha.measurable.aestronglyMeasurable).mpr ha.finite
  have hb₂ : MemLp b 2 P := (memLp_two_iff_integrable_sq_norm
    hb.measurable.aestronglyMeasurable).mpr hb.finite
  have hF : MemLp F 2 (Q.prod P) := ((ha₂.continuousLinearMap_comp A).comp_fst P).add
    ((hb₂.continuousLinearMap_comp B).comp_snd Q)
  have hE := projection_energy hU (show Score ((Q.prod P).map U) g from hg) hF
    (fun _ hf hs => weighted_projection_tests ha hb hg A B hAB hf hs) D
  simp only [D, innerSL_apply_apply, Real.norm_eq_abs, sq_abs] at hE
  let r := innerSL ℝ (A.adjoint v)
  let s := innerSL ℝ (B.adjoint v)
  have he : (∫ x, s (b x) ∂P) = 0 := by
    rw [s.integral_comp_comm (hb₂.integrable (by norm_num)),hmean,map_zero]
  have hprod := prod_add_sq_eq (ha₂.continuousLinearMap_comp r)
    (hb₂.continuousLinearMap_comp s) he
  change (∫ z : E × E, (r (a z.1) + s (b z.2))^2 ∂Q.prod P) =
    (∫ x, (r (a x))^2 ∂Q) + (∫ x, (s (b x))^2 ∂P) at hprod
  simp only [r, s, innerSL_apply_apply] at hprod
  rw [score_projection_second ha.measurable hJ, score_projection_second hb.measurable hM] at hprod
  have hF' : (∫ z, ⟪v,F z⟫^2 ∂Q.prod P) =
      ⟪A.adjoint v,J (A.adjoint v)⟫ + ⟪B.adjoint v,M (B.adjoint v)⟫ := by
    simpa only [F, inner_add_right, adjoint_inner_left] using hprod
  have hg' : (∫ z : E × E, ⟪v,g (U z)⟫^2 ∂Q.prod P) = ⟪v,L v⟫ := by
    have hm : Measurable (fun x => ⟪v,g x⟫^2) :=
      ((innerSL ℝ v).continuous.measurable.comp hg.measurable).pow_const 2
    exact (integral_map hU.aemeasurable hm.aestronglyMeasurable).symm.trans
      (score_projection_second hg.measurable hL v)
  rw [hF',hg'] at hE
  have hl : ⟪v,(A.comp (J.comp A.adjoint) + B.comp (M.comp B.adjoint) - L) v⟫ =
      ⟪A.adjoint v,J (A.adjoint v)⟫ + ⟪B.adjoint v,M (B.adjoint v)⟫ - ⟪v,L v⟫ := by
    simp only [sub_apply, add_apply, comp_apply, inner_sub_right, inner_add_right]
    rw [← adjoint_inner_left A, ← adjoint_inner_left B]
  rw [hl, hE, add_sub_cancel_left]
  try rfl

theorem weighted_score_eq_of_moments {a b g : E → E}
    (ha : Score Q a) (hb : Score P b) (hg : Score (Q ∗ P) g)
    (A B : E →L[ℝ] E) (hAB : A.adjoint + B.adjoint = ContinuousLinearMap.id ℝ E)
    {J M L : E →L[ℝ] E}
    (hJ : Moments (Q.map a) J) (hM : Moments (P.map b) M) (hL : Moments ((Q ∗ P).map g) L)
    (hmean : ∫ x, b x ∂P = 0)
    (hEq : A.comp (J.comp A.adjoint) + B.comp (M.comp B.adjoint) = L) :
    ∀ᵐ z : E × E ∂Q.prod P, A (a z.1)+B (b z.2) = g (z.1+z.2) := by
  let R (z : E × E) := A (a z.1)+B (b z.2)-g (z.1+z.2)
  let U (z : E × E) := z.1+z.2
  have hm : Measurable U := measurable_fst.add measurable_snd
  have ha₂ : MemLp a 2 Q := (memLp_two_iff_integrable_sq_norm
    ha.measurable.aestronglyMeasurable).mpr ha.finite
  have hb₂ : MemLp b 2 P := (memLp_two_iff_integrable_sq_norm
    hb.measurable.aestronglyMeasurable).mpr hb.finite
  have hg₂ : MemLp g 2 (Q ∗ P) := (memLp_two_iff_integrable_sq_norm
    hg.measurable.aestronglyMeasurable).mpr hg.finite
  have hR : MemLp R 2 (Q.prod P) :=
    (((ha₂.continuousLinearMap_comp A).comp_fst P).add
      ((hb₂.continuousLinearMap_comp B).comp_snd Q)).sub
      (MemLp.comp_of_map (show MemLp g 2 ((Q.prod P).map U) from hg₂) hm.aemeasurable)
  let e := stdOrthonormalBasis ℝ E
  have hz (i : Fin (finrank ℝ E)) : ∀ᵐ z ∂Q.prod P, ⟪e i,R z⟫ = 0 := by
    have hd := score_moment_difference ha hb hg A B hAB hJ hM hL hmean (e i)
    rw [hEq, sub_self, zero_apply, inner_zero_right] at hd
    have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hR.const_inner (e i)).integrable_sq).mp hd.symm
    filter_upwards [hzero] with z hz
    change ⟪e i,R z⟫^2 = 0 at hz
    nlinarith
  filter_upwards [ae_all_iff.mpr hz] with z h
  apply sub_eq_zero.mp
  change R z = 0
  apply e.repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply, h i, map_zero]
  rfl

open Lean in
run_cmd do
  for n in #[``prod_add_sq_eq, ``score_projection_second, ``score_moment_difference,
      ``weighted_score_eq_of_moments] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
