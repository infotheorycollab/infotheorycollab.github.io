import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Tactic

/-! # Pushing one coordinate of a joint law through a kernel -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- A kernel applied to the last coordinate. -/
abbrev onLast (K : Kernel X Y) : Kernel (A × X) Y := K.comap Prod.snd measurable_snd

/-- Pass the second coordinate of a joint law through `K`, keeping the first. -/
def pushLast (K : Kernel X Y) (J : Measure (A × X)) : Measure (A × Y) :=
  (Kernel.id ∥ₖ K) ∘ₘ J

instance (K : Kernel X Y) [IsMarkovKernel K] (J : Measure (A × X)) [IsProbabilityMeasure J] :
    IsProbabilityMeasure (pushLast K J) := by unfold pushLast; infer_instance

theorem pushLast_prod_apply (K : Kernel X Y) [IsMarkovKernel K] (J : Measure (A × X))
    {s : Set A} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    pushLast K J (s ×ˢ t) = ∫⁻ p in Prod.fst ⁻¹' s, K p.2 t ∂J := by
  rw [pushLast, Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _),
    ← lintegral_indicator (measurable_fst hs)]
  refine lintegral_congr fun p => ?_
  rw [Kernel.parallelComp_apply, Measure.prod_prod, Kernel.id_apply, Measure.dirac_apply' _ hs]
  by_cases hp : p.1 ∈ s
  · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Prod.fst ⁻¹' s from hp)]; simp
  · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Prod.fst ⁻¹' s from hp), zero_mul]

theorem lintegral_pushLast (K : Kernel X Y) [IsMarkovKernel K] (J : Measure (A × X))
    {f : A × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂pushLast K J = ∫⁻ p, ∫⁻ y, f (p.1, y) ∂K p.2 ∂J := by
  rw [pushLast, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [Kernel.parallelComp_apply, lintegral_prod _ hf.aemeasurable, Kernel.id_apply,
    lintegral_dirac' _ hf.lintegral_prod_right']

theorem fst_pushLast (K : Kernel X Y) [IsMarkovKernel K] (J : Measure (A × X)) :
    (pushLast K J).fst = J.fst := by
  ext s hs
  have h : Prod.fst ⁻¹' s = s ×ˢ (univ : Set Y) := by ext p; simp
  rw [Measure.fst_apply hs, h, pushLast_prod_apply K J hs MeasurableSet.univ, Measure.fst_apply hs]
  simp

theorem snd_pushLast (K : Kernel X Y) [IsMarkovKernel K] (J : Measure (A × X)) :
    (pushLast K J).snd = K ∘ₘ J.snd := by
  ext t ht
  have h : Prod.snd ⁻¹' t = (univ : Set A) ×ˢ t := by ext p; simp
  rw [Measure.snd_apply ht, h, pushLast_prod_apply K J MeasurableSet.univ ht,
    Measure.bind_apply ht K.aemeasurable, Measure.snd,
    lintegral_map (K.measurable_coe ht) measurable_snd]
  simp

theorem pushLast_prod (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure A) (ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    pushLast K (μ.prod ν) = μ.prod (K ∘ₘ ν) := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have h : Prod.fst ⁻¹' s = s ×ˢ (univ : Set X) := by ext p; simp
  rw [pushLast_prod_apply K _ hs ht, h, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (show Measurable fun p : A × X => K p.2 t from
      (K.measurable_coe ht).comp measurable_snd).aemeasurable, Measure.prod_prod,
    Measure.bind_apply ht K.aemeasurable]
  simp [mul_comm]

theorem pushLast_compProd (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure A)
    [IsProbabilityMeasure μ] (κ : Kernel A X) [IsMarkovKernel κ] :
    pushLast K (μ ⊗ₘ κ) = μ ⊗ₘ (K ∘ₖ κ) := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [pushLast_prod_apply K _ hs ht, Measure.compProd_apply_prod hs ht,
    ← lintegral_indicator (measurable_fst hs),
    Measure.lintegral_compProd ((show Measurable fun p : A × X => K p.2 t from
      (K.measurable_coe ht).comp measurable_snd).indicator (measurable_fst hs)),
    ← lintegral_indicator hs]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, Kernel.comp_apply' _ _ _ ht]
    refine lintegral_congr fun x => ?_
    rw [indicator_of_mem (show (a, x) ∈ Prod.fst ⁻¹' s from ha)]
  · rw [indicator_of_notMem ha]
    have : (fun x => (Prod.fst ⁻¹' s).indicator (fun p : A × X => K p.2 t) (a, x)) = 0 := by
      ext x; rw [indicator_of_notMem (show (a, x) ∉ Prod.fst ⁻¹' s from ha)]; rfl
    refine (congrArg (fun f : X → ℝ≥0∞ => ∫⁻ x, f x ∂κ a) this).trans ?_
    simp

theorem pushLast_pushLast (K₂ : Kernel Y Z) (K₁ : Kernel X Y) [IsMarkovKernel K₁]
    [IsMarkovKernel K₂] (J : Measure (A × X)) :
    pushLast K₂ (pushLast K₁ J) = pushLast (K₂ ∘ₖ K₁) J := by
  unfold pushLast
  rw [Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp, Kernel.id_comp]

/-- Data processing in the second coordinate. -/
theorem klDiv_pushLast_le (K : Kernel X Y) [IsMarkovKernel K] (J J' : Measure (A × X))
    [IsFiniteMeasure J] [IsFiniteMeasure J'] :
    klDiv (pushLast K J) (pushLast K J') ≤ klDiv J J' := klDiv_comp_right_le J J' _

instance (K : Kernel X Y) [IsMarkovKernel K] (J : Measure (A × X)) [IsFiniteMeasure J] :
    IsFiniteMeasure (pushLast K J) := by unfold pushLast; infer_instance

/-- `pushLast` as a marginal of the joint law with input and output. -/
theorem pushLast_eq_map (K : Kernel X Y) [IsMarkovKernel K] (J : Measure (A × X))
    [IsFiniteMeasure J] :
    pushLast K J = (J ⊗ₘ K.comap Prod.snd measurable_snd).map fun q => (q.1.1, q.2) := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have hpre : (fun q : (A × X) × Y => (q.1.1, q.2)) ⁻¹' s ×ˢ t = (Prod.fst ⁻¹' s) ×ˢ t := by
    ext q; simp
  rw [pushLast_prod_apply K J hs ht, Measure.map_apply (by fun_prop) (hs.prod ht), hpre,
    Measure.compProd_apply_prod (measurable_fst hs) ht]
  rfl

/-- Chain rule with a common first-stage law. -/
theorem klDiv_compProd_le {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η] {a b : ℝ≥0∞}
    (h1 : klDiv μ ν ≤ a) (h2 : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ b) :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ a + b := by
  rw [klDiv_compProd_eq_add]; exact add_le_add h1 h2

/-- Divergence is invariant under a measurable equivalence. -/
theorem klDiv_map_measurableEquiv (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : X ≃ᵐ Y) : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_id] at h

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
