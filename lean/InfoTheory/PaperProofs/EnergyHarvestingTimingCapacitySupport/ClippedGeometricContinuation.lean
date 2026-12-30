import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedConditionalEntropy
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Prod

/-! An actual clipped experiment which preserves a causal prefix and completes
its terminal output by independent geometric waiting. -/

noncomputable section

open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The mass of a function of a wait time is obtained by summing the original
timing masses over its fiber. -/
theorem causalWaitMass_map {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (wait h : ℕ → ℕ) (t : ℕ) :
    causalWaitMass q (h ∘ wait) t = ∑' j : ℕ, if h j = t then causalWaitMass q wait j else 0 := by
  let f (g j : ℕ) := if wait g = j ∧ h j = t then geomPMF q g else 0
  have hrow (g : ℕ) :
      HasSum (f g) (if h (wait g) = t then geomPMF q g else 0) := by
    convert hasSum_ite_eq (wait g) (if h (wait g) = t then geomPMF q g else 0) using 1
    funext j
    by_cases hj : wait g = j
    · subst j
      simp [f]
    · simp [f, hj, Ne.symm hj]
  have h0 (g j : ℕ) : 0 ≤ f g j := by unfold f; split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl]
  have hle (g : ℕ) : (if h (wait g) = t then geomPMF q g else 0) ≤ geomPMF q g := by
    split_ifs
    · exact le_rfl
    · exact geomPMF_nonneg hq0 hq1 g
  have hSum : Summable (fun g => ∑' j, f g j) := by
    simp_rw [(hrow _).tsum_eq]
    exact (geomPMF_hasSum hq0 hq1).summable.of_nonneg_of_le
      (fun g => by rw [← (hrow g).tsum_eq]; exact tsum_nonneg (h0 g)) hle
  have hprod : Summable (fun p : ℕ × ℕ => f p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => h0 p.1 p.2)).mpr ⟨fun g => (hrow g).summable, hSum⟩
  have hcol (j : ℕ) : (∑' g, f g j) = if h j = t then causalWaitMass q wait j else 0 := by
    by_cases hj : h j = t
    · simp [f, hj, causalWaitMass]
    · simp [f, hj]
  rw [← tsum_congr hcol]
  exact (tsum_congr (fun g => (hrow g).tsum_eq.symm)).trans (hprod.tsum_comm (f := f)).symm

private def continuationParam (x : ℝ) (hx : 0 < x) : unitInterval :=
  ⟨1 - Real.exp (-x), (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))).le,
    sub_le_self _ (Real.exp_pos _).le⟩

private theorem continuationParam_pos (x : ℝ) (hx : 0 < x) : 0 < (continuationParam x hx : ℝ) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))

private theorem continuationParam_lt_one (x : ℝ) (hx : 0 < x) : (continuationParam x hx : ℝ) < 1 := by
  change 1 - Real.exp (-x) < 1
  linarith [Real.exp_pos (-x)]

private theorem integrable_geometric_wait (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (m : ℕ) : Integrable (fun k : ℕ => ((m + k : ℕ) : ℝ)) (geometricMeasure p) := by
  have hp : p ≠ 0 := fun h => hp0.ne' (by simp [h])
  rw [integrable_geometricMeasure_iff hp]
  have hmass := (hasSum_nat_add_iff' 1).mpr (geomPMF_hasSum hp0 hp1)
  have hmoment := (hasSum_nat_add_iff' 1).mpr (geomPMF_mean_hasSum hp0 hp1)
  have hs := (hmass.summable.mul_right (m : ℝ)).add (hmoment.summable.sub hmass.summable)
  apply hs.congr
  intro k
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (m + k))]
  simp only [geomPMF, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

private def prefixContinuationWait {q : ℝ} {α : Type*} [MeasurableSpace α]
    (L : MeasurableCausalLaw q α) (m : ℕ) (a : α × ℕ) (g : ℕ) : ℕ :=
  if L.wait a.1 g < m then L.wait a.1 g else m + a.2

private theorem measurable_prefixContinuationWait {q : ℝ} {α : Type*} [MeasurableSpace α]
    (L : MeasurableCausalLaw q α) (m g : ℕ) :
    Measurable (fun a : α × ℕ => prefixContinuationWait L m a g) := by
  have hw := (L.measurable_wait g).comp (measurable_fst : Measurable (Prod.fst : α × ℕ → α))
  exact Measurable.ite (measurableSet_lt hw measurable_const) hw (measurable_const.add measurable_snd)

private theorem prefixContinuationWait_clip_eq {q : ℝ} {α : Type*} [MeasurableSpace α]
    (L : MeasurableCausalLaw q α) (m : ℕ) (a : α × ℕ) (g : ℕ) (hm : 1 ≤ m) :
    prefixContinuationWait L m a (min g m) =
      (fun t => if t < m then t else m + a.2) (L.wait a.1 g) := by
  by_cases hg : g ≤ m
  · simp [prefixContinuationWait, min_eq_left hg]
  · have hgm : m < g := lt_of_not_ge hg
    have h1 : m ≤ L.wait a.1 m := L.wait_ge a.1 m hm
    have h2 : m ≤ L.wait a.1 g := hgm.le.trans (L.wait_ge a.1 g (hm.trans hgm.le))
    simp [prefixContinuationWait, min_eq_right hgm.le, not_lt.mpr h1, not_lt.mpr h2]

/-- Follow the underlying physical strategy before the cutoff. At the cutoff,
use an independent geometric continuation sampled with the auxiliary. -/
def MeasurableCausalLaw.clippedGeometricContinuation {q : ℝ} {α : Type*} [MeasurableSpace α]
    (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) (x : ℝ) (hx : 0 < x) :
    ClippedCausalLaw q m (α × ℕ) where
  auxiliaryLaw := L.auxiliaryLaw.prod ⟨geometricMeasure (continuationParam x hx), inferInstance⟩
  wait := prefixContinuationWait L m
  measurable_wait := measurable_prefixContinuationWait L m
  wait_ge a g hg hgm := by
    unfold prefixContinuationWait
    split_ifs
    · exact L.wait_ge a.1 g hg
    · omega
  finiteMean := by
    let p := continuationParam x hx
    let μ := L.auxiliaryLaw.prod (⟨geometricMeasure p, inferInstance⟩ : ProbabilityMeasure ℕ)
    let w : α × ℕ → ℕ → ℕ := fun a g => prefixContinuationWait L m a (min g m)
    have hw (g : ℕ) : Measurable (fun a => w a g) := measurable_prefixContinuationWait L m (min g m)
    apply (waitTableMoment_lt_top_iff μ w hw hq0 hq1).mp
    have hg : (∑' g : ℕ, ENNReal.ofReal (geomPMF q g)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (geomPMF_nonneg hq0 hq1) (geomPMF_hasSum hq0 hq1).summable,
        (geomPMF_hasSum hq0 hq1).tsum_eq, ENNReal.ofReal_one]
    have hb (a : α × ℕ) : (∑' g : ℕ, (w a g : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g)) ≤
        ((m + a.2 : ℕ) : ℝ≥0∞) := by
      rw [← mul_one (((m + a.2 : ℕ) : ℝ≥0∞)), ← hg, ← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro g
      have h : w a g ≤ m + a.2 := by
        unfold w prefixContinuationWait
        split_ifs <;> omega
      have hcast : (w a g : ℝ≥0∞) ≤ ((m + a.2 : ℕ) : ℝ≥0∞) := by exact_mod_cast h
      exact mul_le_mul_left hcast _
    have hInt := integrable_geometric_wait p (continuationParam_pos x hx) (continuationParam_lt_one x hx) m
    apply (lintegral_mono hb).trans_lt
    change (∫⁻ a : α × ℕ, ((m + a.2 : ℕ) : ℝ≥0∞)
      ∂(L.auxiliaryLaw : Measure α).prod (geometricMeasure p)) < ∞
    have hmeas : Measurable (fun a : α × ℕ => ((m + a.2 : ℕ) : ℝ≥0∞)) :=
      (measurable_of_countable (fun k : ℕ => ((m + k : ℕ) : ℝ≥0∞))).comp measurable_snd
    rw [lintegral_prod_symm' _ hmeas]
    simp_rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall (fun k => Nat.cast_nonneg (m + k)))]
    exact ENNReal.ofReal_lt_top

namespace MeasurableCausalLaw

variable {q : ℝ} {α : Type*} [MeasurableSpace α]

/-- The conditional probability of reaching the terminal cutoff. -/
def cutoffSurvival (L : MeasurableCausalLaw q α) (m : ℕ) (a : α) : ℝ :=
  ∑' j : ℕ, if m ≤ j then causalWaitMass q (L.wait a) j else 0

theorem cutoffSurvival_eq_sub_sum (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) (a : α) :
    L.cutoffSurvival m a = 1 - ∑ j ∈ Finset.range m, causalWaitMass q (L.wait a) j := by
  let p := causalWaitMass q (L.wait a)
  have h := causalWaitMass_hasSum hq0 hq1 (L.wait a)
  have hpre : HasSum (fun j : ℕ => if j < m then p j else 0) (∑ j ∈ Finset.range m, p j) := by
    have hs : HasSum (fun j : ℕ => if j < m then p j else 0)
        (∑ j ∈ Finset.range m, if j < m then p j else 0) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => ite_eq_right (Finset.mem_range.not.mp hj))
    convert hs using 1
    exact Finset.sum_congr rfl (fun j hj => (ite_eq_left (Finset.mem_range.mp hj)).symm)
  have hval (j : ℕ) : (if m ≤ j then p j else 0) = p j - (if j < m then p j else 0) := by
    by_cases hj : j < m
    · simp [hj, not_le_of_gt hj]
    · simp [hj, le_of_not_gt hj]
  change (∑' j : ℕ, if m ≤ j then p j else 0) = 1 - ∑ j ∈ Finset.range m, p j
  simp_rw [hval]
  exact (h.sub hpre).tsum_eq

theorem cutoffSurvival_integral (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    (∫ a, L.cutoffSurvival m a ∂(L.auxiliaryLaw : Measure α)) =
      1 - ∑ j ∈ Finset.range m, L.output j := by
  simp_rw [L.cutoffSurvival_eq_sub_sum hq0 hq1]
  have hf (j : ℕ) := L.integrable_causalWaitMass hq0 hq1 j
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ (fun j _ => hf j)),
    integral_finsetSum _ (fun j _ => hf j)]
  simp [integral_const, measureReal_def, output]

private theorem geometricContinuation_mass_map (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x)
    (a : α × ℕ) (t : ℕ) :
    causalWaitMass q ((L.clippedGeometricContinuation hq0 hq1 m x hx).decision a) t =
      ∑' j : ℕ, if (if j < m then j else m + a.2) = t then causalWaitMass q (L.wait a.1) j else 0 := by
  have heq : (L.clippedGeometricContinuation hq0 hq1 m x hx).decision a =
      (fun t => if t < m then t else m + a.2) ∘ L.wait a.1 :=
    funext (prefixContinuationWait_clip_eq L m a · hm)
  rw [heq, causalWaitMass_map hq0 hq1]

/-- The geometric continuation does not alter any ordinary conditional output mass. -/
theorem geometricContinuation_mass_prefix (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x)
    (a : α × ℕ) {t : ℕ} (ht : t < m) :
    causalWaitMass q ((L.clippedGeometricContinuation hq0 hq1 m x hx).decision a) t =
      causalWaitMass q (L.wait a.1) t := by
  rw [L.geometricContinuation_mass_map hq0 hq1 hm hx, tsum_eq_single t]
  · simp [ht]
  · intro j hj
    by_cases hjm : j < m
    · simp [hjm, hj]
    · simp [hjm, show m + a.2 ≠ t by omega]

/-- Given the auxiliary, the tail is concentrated at its prescribed
continuation time with all the mass that reached the cutoff. -/
theorem geometricContinuation_mass_tail (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x)
    (a : α × ℕ) {t : ℕ} (ht : m ≤ t) :
    causalWaitMass q ((L.clippedGeometricContinuation hq0 hq1 m x hx).decision a) t =
      if t = m + a.2 then L.cutoffSurvival m a.1 else 0 := by
  rw [L.geometricContinuation_mass_map hq0 hq1 hm hx]
  by_cases ht' : t = m + a.2
  · rw [ite_eq_left ht', cutoffSurvival]
    apply tsum_congr
    intro j
    by_cases hjm : j < m
    · simp [hjm, show j ≠ t by omega, show ¬m ≤ j by omega]
    · simp [hjm, ht', show m ≤ j by omega]
  · rw [ite_eq_right ht']
    have hz (j : ℕ) : (if (if j < m then j else m + a.2) = t then
        causalWaitMass q (L.wait a.1) j else 0) = 0 := by
      by_cases hjm : j < m
      · simp [hjm, show j ≠ t by omega]
      · simp [hjm, Ne.symm ht']
    simp only [hz, tsum_zero]

/-- The geometric continuation preserves the ordinary marginal outputs and
extends the terminal mass by the independent geometric law. -/
theorem geometricContinuation_output (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) (t : ℕ) :
    (L.clippedGeometricContinuation hq0 hq1 m x hx).output t =
      if t < m then L.output t else
        (1 - ∑ j ∈ Finset.range m, L.output j) * (1 - Real.exp (-x)) * Real.exp (-x * ((t - m : ℕ) : ℝ)) := by
  let C := L.clippedGeometricContinuation hq0 hq1 m x hx
  let p := continuationParam x hx
  let f := fun a => causalWaitMass q (C.decision a) t
  have hf := integrable_waitTableMass C.auxiliaryLaw C.decision C.measurable_decision hq0 hq1 t
  change Integrable f ((L.auxiliaryLaw : Measure α).prod (geometricMeasure p)) at hf
  change (∫ a, f a ∂(L.auxiliaryLaw : Measure α).prod (geometricMeasure p)) = _
  rw [integral_prod_symm f hf]
  by_cases ht : t < m
  · rw [ite_eq_left ht]
    have he : f = fun a => causalWaitMass q (L.wait a.1) t :=
      funext (fun a => L.geometricContinuation_mass_prefix hq0 hq1 hm hx a ht)
    rw [he]
    simp only [output, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  · rw [ite_eq_right ht]
    have hInner (k : ℕ) :
        (∫ a, f (a, k) ∂(L.auxiliaryLaw : Measure α)) =
          if k = t - m then (1 - ∑ j ∈ Finset.range m, L.output j) else 0 := by
      have he : (fun a => f (a, k)) = fun a =>
          if t = m + k then L.cutoffSurvival m a else 0 :=
        funext (fun a => L.geometricContinuation_mass_tail hq0 hq1 hm hx (a, k) (Nat.le_of_not_gt ht))
      rw [he]
      by_cases hk : k = t - m
      · have heq : t = m + k := by omega
        simpa only [ite_eq_left heq, ite_eq_left hk] using L.cutoffSurvival_integral hq0 hq1 m
      · have heq : t ≠ m + k := by omega
        simp only [ite_eq_right heq, ite_eq_right hk, integral_zero]
    simp_rw [hInner]
    rw [show (fun k : ℕ => if k = t - m then (1 - ∑ j ∈ Finset.range m, L.output j) else 0) =
        ({t - m} : Set ℕ).indicator (fun _ => (1 - ∑ j ∈ Finset.range m, L.output j)) by
      funext k
      simp [Set.indicator], integral_indicator_const _ (measurableSet_singleton _),
      geometricMeasure_real_singleton (show p ≠ 0 from fun h => (continuationParam_pos x hx).ne' (by simp [p, h]))]
    simp only [smul_eq_mul]
    have hp : (p : ℝ) = 1 - Real.exp (-x) := rfl
    rw [hp, show 1 - (1 - Real.exp (-x)) = Real.exp (-x) by ring, ← Real.exp_nat_mul]
    rw [mul_comm (((t - m : ℕ) : ℝ)) (-x)]
    ring

/-- The conditionally deterministic continuation preserves exactly the entropy
of the ordinary prefix and its one terminal atom. -/
theorem geometricContinuation_condEnt (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (∫ a, (L.clippedGeometricContinuation hq0 hq1 m x hx).rowEntropy a
      ∂((L.clippedGeometricContinuation hq0 hq1 m x hx).auxiliaryLaw : Measure (α × ℕ))) =
      ∫ a, ((∑ j ∈ Finset.range m, negMulLog (causalWaitMass q (L.wait a) j)) +
        negMulLog (L.cutoffSurvival m a)) ∂(L.auxiliaryLaw : Measure α) := by
  let C := L.clippedGeometricContinuation hq0 hq1 m x hx
  let p := continuationParam x hx
  have hRow (a : α × ℕ) : C.rowEntropy a =
      (∑ j ∈ Finset.range m, negMulLog (causalWaitMass q (L.wait a.1) j)) +
        negMulLog (L.cutoffSurvival m a.1) := by
    unfold ClippedCausalLaw.rowEntropy
    rw [tsum_eq_sum (s := insert (m + a.2) (Finset.range m))]
    · rw [Finset.sum_insert (by simp), L.geometricContinuation_mass_tail hq0 hq1 hm hx _
        (Nat.le_add_right m a.2), ite_eq_left rfl, add_comm]
      congr 1
      exact Finset.sum_congr rfl (fun j hj => congrArg negMulLog
        (L.geometricContinuation_mass_prefix hq0 hq1 hm hx _ (Finset.mem_range.mp hj)))
    · intro j hj
      have hjm : m ≤ j := by
        exact Nat.le_of_not_gt (fun h => hj (Finset.mem_insert_of_mem (Finset.mem_range.mpr h)))
      have hne : j ≠ m + a.2 := fun heq => hj (heq ▸ Finset.mem_insert_self _ _)
      rw [L.geometricContinuation_mass_tail hq0 hq1 hm hx _ hjm, ite_eq_right hne, negMulLog_zero]
  have hi := C.integrable_rowEntropy hm hq0 hq1
  change Integrable C.rowEntropy ((L.auxiliaryLaw : Measure α).prod (geometricMeasure p)) at hi
  change (∫ a, C.rowEntropy a ∂(L.auxiliaryLaw : Measure α).prod (geometricMeasure p)) = _
  rw [integral_prod_symm _ hi]
  simp_rw [hRow, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

end MeasurableCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``causalWaitMass_map, ``MeasurableCausalLaw.clippedGeometricContinuation,
      ``MeasurableCausalLaw.geometricContinuation_mass_prefix, ``MeasurableCausalLaw.geometricContinuation_mass_tail,
      ``MeasurableCausalLaw.geometricContinuation_output, ``MeasurableCausalLaw.geometricContinuation_condEnt] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
