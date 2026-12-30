import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSlotLaw
import Mathlib.Probability.Kernel.Disintegration.Integral
import Lean.Util.CollectAxioms

/-! Centering actual reception counts given an arbitrary pre-reception history. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- A PMF-valued transition on a discrete input space is a Markov kernel. -/
def mprPMFKernel {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] (K : X → PMF Y) : Kernel X Y :=
  ⟨fun x => (K x).toMeasure, Measurable.of_discrete⟩

instance {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] (K : X → PMF Y) : IsMarkovKernel (mprPMFKernel K) :=
  ⟨fun x => (PMF.toMeasure.isProbabilityMeasure (K x))⟩

/-- The joint PMF of a tagged step is the corresponding kernel product. -/
theorem mprTaggedBind_toMeasure_compProd {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (p : PMF X) (K : X → PMF Y) :
    (mprTaggedBind p K).toMeasure = p.toMeasure ⊗ₘ mprPMFKernel K := by
  apply Measure.ext_of_singleton
  rintro ⟨x, y⟩
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mprTaggedBind_apply,
    show ({(x, y)} : Set (X × Y)) = {x} ×ˢ {y} by ext z; simp [Prod.mk.injEq],
    Measure.compProd_apply_prod (MeasurableSet.singleton _) (MeasurableSet.singleton _),
    lintegral_singleton]
  change p x * K x y = (K x).toMeasure {y} * p.toMeasure {x}
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mul_comm]

/-- The receiver's conditional success indicator has mean equal to its marginal. -/
theorem mpr_reception_mass {N : ℕ} (C : MprChannel N) (S : Finset (Fin N)) (i : Fin N) :
    (mprReceptionPMF C S).toMeasure.real {R | i ∈ R} = C.vertex S i := by
  let q := mprReceptionPMF C S
  let F := S.powerset.filter fun R => i ∈ R
  have he : q.toMeasure {R | i ∈ R} = q.toMeasure (F : Set (Finset (Fin N))) := by
    apply q.toMeasure_apply_eq_of_inter_support_eq MeasurableSet.of_discrete MeasurableSet.of_discrete
    ext R
    constructor
    · rintro ⟨hi, hs⟩
      exact ⟨mem_filter.mpr ⟨mem_powerset.mpr (mprReceptionPMF_support C S R hs), hi⟩, hs⟩
    · rintro ⟨hi, hs⟩
      exact ⟨(mem_filter.mp hi).2, hs⟩
  change q.toMeasure.real _ = _
  simp only [measureReal_def, he]
  change q.toMeasure.real (F : Set (Finset (Fin N))) = _
  rw [← sum_measureReal_singleton F, C.vertex_eq_marginal]
  apply Finset.sum_congr rfl
  intro R _
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  exact ENNReal.toReal_ofReal (C.nonneg S R)

/-- The centered reception indicator integrates to zero on every event
decided before reception. The tag may include the entire past history. -/
theorem mpr_reception_centered_on_history {H : Type*} [Countable H]
    [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {N : ℕ} (p : PMF H) (C : MprChannel N) (S : H → Finset (Fin N)) (i : Fin N)
    (E : Set H) :
    let μ := (mprTaggedBind p (fun h => mprReceptionPMF C (S h))).toMeasure
    (∫ z in Prod.fst ⁻¹' E, ({z | i ∈ z.2} : Set (H × Finset (Fin N))).indicator
      (fun _ => (1 : ℝ)) z ∂μ)
      = ∫ z in Prod.fst ⁻¹' E, C.vertex (S z.1) i ∂μ := by
  let K (h : H) := mprReceptionPMF C (S h)
  let μ := (mprTaggedBind p K).toMeasure
  let d : H × Finset (Fin N) → ℝ := ({z | i ∈ z.2} : Set (H × Finset (Fin N))).indicator
    (fun _ => 1)
  let v : H × Finset (Fin N) → ℝ := fun z => C.vertex (S z.1) i
  let U := E ×ˢ (Set.univ : Set (Finset (Fin N)))
  have hd : Integrable d μ :=
    (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  have hv : Integrable v μ := by
    apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (C.vertex_nonneg (S z.1) i)]
      simp only [v, C.vertex_eq_marginal]
      exact C.marginal_le_one _ _
  have hm : IsMarkovKernel (mprPMFKernel K) := inferInstance
  have hμ : μ = p.toMeasure ⊗ₘ mprPMFKernel K := mprTaggedBind_toMeasure_compProd p K
  change (∫ z in Prod.fst ⁻¹' E, d z ∂μ) = ∫ z in Prod.fst ⁻¹' E, v z ∂μ
  rw [show (Prod.fst : H × Finset (Fin N) → H) ⁻¹' E = U by ext z; simp [U]]
  rw [hμ] at hd hv ⊢
  rw [Measure.setIntegral_compProd MeasurableSet.of_discrete MeasurableSet.univ hd.integrableOn,
    Measure.setIntegral_compProd MeasurableSet.of_discrete MeasurableSet.univ hv.integrableOn]
  simp only [Measure.restrict_univ]
  apply setIntegral_congr_fun MeasurableSet.of_discrete
  intro h _
  change (∫ R, d (h, R) ∂(K h).toMeasure) = ∫ R, v (h, R) ∂(K h).toMeasure
  have hEq : (fun R => d (h, R)) =
      ({R | i ∈ R} : Set (Finset (Fin N))).indicator (fun _ => (1 : ℝ)) := by
    funext R
    rfl
  rw [hEq]
  have hIntegral : (∫ R, ({R | i ∈ R} : Set (Finset (Fin N))).indicator
      (fun _ => (1 : ℝ)) R ∂(K h).toMeasure) = (K h).toMeasure.real {R | i ∈ R} :=
    integral_indicator_one MeasurableSet.of_discrete
  rw [hIntegral]
  change (K h).toMeasure.real {R | i ∈ R} = ∫ _R, C.vertex (S h) i ∂(K h).toMeasure
  simp [K, mpr_reception_mass]

/-- A martingale difference formed from one reception indicator contributes at
most one unit of second moment. -/
theorem mpr_centered_reception_second_moment {H : Type*} [Countable H]
    [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {N : ℕ} (p : PMF H) (C : MprChannel N) (S : H → Finset (Fin N)) (i : Fin N) :
    let μ := (mprTaggedBind p (fun h => mprReceptionPMF C (S h))).toMeasure
    (∫ z, ((if i ∈ z.2 then (1 : ℝ) else 0) - C.vertex (S z.1) i) ^ 2 ∂μ) ≤ 1 := by
  let μ := (mprTaggedBind p (fun h => mprReceptionPMF C (S h))).toMeasure
  let v (z : H × Finset (Fin N)) := C.vertex (S z.1) i
  let f (z : H × Finset (Fin N)) := ((if i ∈ z.2 then (1 : ℝ) else 0) - v z) ^ 2
  have hbound (z : H × Finset (Fin N)) : f z ≤ 1 := by
    have h0 : 0 ≤ v z := C.vertex_nonneg _ _
    have h1 : v z ≤ 1 := by
      simp only [v, C.vertex_eq_marginal]
      exact C.marginal_le_one _ _
    have hs (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 2 ≤ 1 := by
      simpa [pow_two] using mul_le_mul hx1 hx1 hx0 (zero_le_one : (0 : ℝ) ≤ 1)
    unfold f
    split_ifs
    · exact hs (1 - v z) (sub_nonneg.mpr h1) (sub_le_self _ h0)
    · simpa using hs (v z) h0 h1
  have hI : Integrable f μ := by
    apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      have hf0 : 0 ≤ f z := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hf0]
      exact hbound z
  change (∫ z, f z ∂μ) ≤ 1
  simpa using integral_mono hI (integrable_const (1 : ℝ)) hbound

open Lean Elab Command in
run_cmd do
  for declaration in #[``mprTaggedBind_toMeasure_compProd, ``mpr_reception_mass,
      ``mpr_reception_centered_on_history, ``mpr_centered_reception_second_moment] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
