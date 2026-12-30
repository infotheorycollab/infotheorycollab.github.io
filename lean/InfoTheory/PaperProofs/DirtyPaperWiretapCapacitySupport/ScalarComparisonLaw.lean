import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.CondVar
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The three independent standard normals of the scalar comparison law.
Linear forms are indexed by their three coefficients. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw

abbrev Space := Fin 3 → ℝ
abbrev law := Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)

theorem coords : iIndepFun (fun i (z : Space) => z i) law :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

theorem coordLaw (i : Fin 3) : HasLaw (fun z : Space => z i) (gaussianReal 0 1) law :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin 3 =>
    gaussianReal 0 1) i).map_eq⟩

theorem joint : HasGaussianLaw (fun z : Space => z) law :=
  coords.hasGaussianLaw (fun i => (coordLaw i).hasGaussianLaw)

def form (a : Space) : Space →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i

theorem form_apply (a z : Space) : form a z = ∑ i, a i * z i := by
  simp [form]

theorem normal (a : Space) : HasGaussianLaw (form a) law := joint.map_fun (form a)

private lemma coordCov (i j : Fin 3) :
    cov[fun z : Space => z i, fun z : Space => z j; law] = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have e := variance_map (X := fun x : ℝ => x) measurable_id.aemeasurable
      (coordLaw i).aemeasurable
    rw [(coordLaw i).map_eq, variance_fun_id_gaussianReal] at e
    rw [ite_eq_left rfl, covariance_self (coordLaw i).aemeasurable]
    exact e.symm.trans (by simp)
  rw [ite_eq_right h]
  exact (coords.indepFun h).covariance_eq_zero (coordLaw i).hasGaussianLaw.memLp_two
    (coordLaw j).hasGaussianLaw.memLp_two

theorem form_cov (a b : Space) :
    cov[form a, form b; law] = ∑ i, a i * b i := by
  have h (c : Space) (i : Fin 3) :
      MemLp (fun z : Space => c i * z i) 2 law :=
    (coordLaw i).hasGaussianLaw.memLp_two.const_mul _
  have e := covariance_fun_sum_fun_sum (h a) (h b)
  simp only [covariance_const_mul_left, covariance_const_mul_right, coordCov] at e
  simpa [show ∀ c, ⇑(form c) = fun z => ∑ i, c i * z i from fun c =>
    funext (form_apply c), mul_ite, mul_comm] using e

theorem form_mean (a : Space) : (∫ z, form a z ∂law) = 0 := by
  have h (i : Fin 3) : (∫ z : Space, z i ∂law) = 0 := by
    have e := integral_map (coordLaw i).aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    rw [(coordLaw i).map_eq, integral_id_gaussianReal] at e
    exact e.symm
  simp_rw [form_apply]
  rw [integral_finsetSum _ (fun i _ => (coordLaw i).hasGaussianLaw.integrable.const_mul (a i))]
  simp [integral_const_mul, h]

theorem form_map {a : Space} {u : ℝ} (e : (∑ i, a i * a i) = u) :
    law.map (form a) = gaussianReal 0 u.toNNReal := by
  rw [(normal a).map_eq_gaussianReal, form_mean, ← covariance_self (normal a).aemeasurable,
    form_cov, e]

theorem orthogonal {a b : Space} (e : (∑ i, a i * b i) = 0) :
    IndepFun (form a) (form b) law :=
  HasGaussianLaw.indepFun_of_covariance_eq_zero
    (joint.map_fun ((form a).prod (form b))) ((form_cov a b).trans e)

theorem orthogonal_pair {a b c : Space} (e : (∑ i, a i * c i) = 0)
    (f : (∑ i, b i * c i) = 0) :
    IndepFun (fun z => (form a z, form b z)) (form c) law := by
  apply HasGaussianLaw.indepFun_of_covariance_strongDual
    (joint.map_fun (((form a).prod (form b)).prod (form c)))
  intro L M
  have hl : L ∘ (fun z => (form a z, form b z)) =
      (fun z => form a z * L (1,0)) + (fun z => form b z * L (0,1)) := by
    funext z
    change L (form a z, form b z) = _
    rw [show (form a z, form b z) = form a z • ((1,0) : ℝ × ℝ) +
      form b z • ((0,1) : ℝ × ℝ) by simp, map_add, map_smul, map_smul]
    rfl
  have hm : M ∘ (form c) = (fun z => form c z * M 1) := by
    funext z
    simpa using M.map_smul (form c z) (1 : ℝ)
  change cov[L ∘ (fun z => (form a z, form b z)), M ∘ (form c); law] = 0
  rw [hl, hm, covariance_add_left ((normal a).memLp_two.mul_const _)
    ((normal b).memLp_two.mul_const _) ((normal c).memLp_two.mul_const _)]
  simp only [covariance_mul_const_left, covariance_mul_const_right, form_cov, e, f,
    zero_mul, zero_add]

/-- Orthogonality to the observed linear forms gives conditional variance
as an almost sure equality of conditional expectations. -/
theorem residual_variance {E : Type*} [MeasurableSpace E] {X : Space → E}
    {m : E → ℝ} {a b : Space} {u : ℝ} (hx : Measurable X) (hm : Measurable m)
    (he : (fun z => form a z - m (X z)) = form b)
    (hi : IndepFun X (form b) law) (hv : (∑ i, b i * b i) = u) :
    condVar (MeasurableSpace.comap X inferInstance) (form a) law =ᵐ[law] fun _ => u := by
  have hble := (form b).measurable.comap_le
  let F := MeasurableSpace.comap X inferInstance
  let R := MeasurableSpace.comap (form b) inferInstance
  have hx' : Measurable[F] X := Measurable.of_comap_le le_rfl
  have hr : Measurable[R] (form b) := Measurable.of_comap_le le_rfl
  have hInd : Indep R F law := hi.symm
  have hc := condExp_indep_eq hble hx.comap_le hr.stronglyMeasurable hInd
  rw [form_mean] at hc
  have hsub := condExp_sub (normal a).integrable (normal b).integrable F
  have hdiff : ⇑(form a) - ⇑(form b) = m ∘ X := by
    funext z
    simp [← he]
  have hInt := (normal a).integrable.sub (normal b).integrable
  rw [hdiff] at hInt hsub
  rw [condExp_of_stronglyMeasurable hx.comap_le (hm.comp hx').stronglyMeasurable hInt] at hsub
  have hr2 := condExp_indep_eq hble hx.comap_le
    (hr.stronglyMeasurable.pow 2) hInd
  have he2 : (∫ z, (⇑(form b) ^ 2) z ∂law) = u := by
    have h := (form_cov b b).trans hv
    rw [covariance_self (normal b).aemeasurable, variance_eq_integral (normal b).aemeasurable,
      form_mean] at h
    simpa using h
  rw [he2] at hr2
  refine (condExp_congr_ae ?_).trans hr2
  filter_upwards [hc, hsub] with z hz hz'
  simp only [F, Pi.sub_apply, Function.comp_apply, hz, sub_zero] at hz'
  simp only [Pi.pow_apply, Pi.sub_apply, ← hz', ← he]

open Lean in
run_cmd do
  for decl in #[``coords, ``coordLaw, ``form_map, ``orthogonal, ``orthogonal_pair, ``residual_variance] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw
