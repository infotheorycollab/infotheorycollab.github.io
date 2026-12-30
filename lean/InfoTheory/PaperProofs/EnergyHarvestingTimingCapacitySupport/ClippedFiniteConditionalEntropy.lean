import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedEntropyColumn
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Averaging conditional rows cannot increase the information about one
finite output provided by an auxiliary, once the other output is known. -/

noncomputable section

open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem integrable_timingEntropy_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    Integrable (fun a => negMulLog (f a)) μ := by
  have hc : Continuous (negMulLog : ℝ → ℝ) := by unfold negMulLog; exact Real.continuous_mul_log.neg
  apply (integrable_const (1 : ℝ)).mono' (hc.measurable.comp hf).aestronglyMeasurable
  exact Eventually.of_forall (fun a => by
    change ‖negMulLog (f a)‖ ≤ 1
    rw [Real.norm_of_nonneg (negMulLog_nonneg (h0 a) (h1 a))]
    have h := Real.negMulLog_le_one_sub_self (h0 a)
    rw [Real.negMulLog_eq_neg] at h
    unfold negMulLog
    linarith [h0 a])

/-- Concavity of unnormalized conditional column entropy under averaging over
any measurable auxiliary. The column coordinates are probabilities and the
sum of the column is at most one at each auxiliary value. -/
theorem integral_column_conditionalEntropy_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsFiniteMeasure μ] (p : α → ι → ℝ)
    (hmeas : ∀ i, Measurable (fun a => p a i)) (h0 : ∀ a i, 0 ≤ p a i)
    (h1 : ∀ a, (∑ i, p a i) ≤ 1) :
    (∫ a, ((∑ i, negMulLog (p a i)) - negMulLog (∑ i, p a i)) ∂μ) ≤
      (∑ i, negMulLog (∫ a, p a i ∂μ)) - negMulLog (∑ i, ∫ a, p a i ∂μ) := by
  let q (i : ι) := ∫ a, p a i ∂μ
  let s := ∑ i, q i
  let z (a : α) := ∑ i, p a i
  have hz0 (a : α) : 0 ≤ z a := Finset.sum_nonneg (fun i _ => h0 a i)
  have hp1 (a : α) (i : ι) : p a i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => h0 a j) (Finset.mem_univ i)).trans (h1 a)
  have hpI (i : ι) : Integrable (fun a => p a i) μ :=
    (integrable_const (1 : ℝ)).mono' (hmeas i).aestronglyMeasurable
      (Eventually.of_forall (fun a => by rw [Real.norm_of_nonneg (h0 a i)]; exact hp1 a i))
  have hQ0 (i : ι) : 0 ≤ q i := integral_nonneg (fun a => h0 a i)
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => hQ0 i)
  have hInt : Integrable (fun a => ((∑ i, negMulLog (p a i)) - negMulLog (z a))) μ := by
    exact (integrable_finsetSum _ (fun i _ => integrable_timingEntropy_comp _ (hmeas i)
      (fun a => h0 a i) (fun a => hp1 a i))).sub
      (integrable_timingEntropy_comp z (Finset.measurable_sum _ (fun i _ => hmeas i)) hz0 h1)
  have hSupp : ∀ᵐ a ∂μ, ∀ i, q i = 0 → p a i = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : q i = 0
    · exact ((integral_eq_zero_iff_of_nonneg (fun a => h0 a i) (hpI i)).mp hi).mono (fun a h _ => h)
    · exact Eventually.of_forall (fun _ h => (hi h).elim)
  rcases hs0.eq_or_lt with hs | hs
  · have hq (i : ι) : q i = 0 := by
      have hle : q i ≤ s := Finset.single_le_sum (fun j _ => hQ0 j) (Finset.mem_univ i)
      exact le_antisymm (hle.trans_eq hs.symm) (hQ0 i)
    have hzero : (∫ a, ((∑ i, negMulLog (p a i)) - negMulLog (z a)) ∂μ) = 0 := by
      rw [← integral_zero α ℝ]
      exact integral_congr_ae (hSupp.mono (fun a ha => by simp [z, fun i => ha i (hq i), negMulLog_zero]))
    change (∫ a, ((∑ i, negMulLog (p a i)) - negMulLog (z a)) ∂μ) ≤ _
    rw [hzero]
    change 0 ≤ (∑ i, negMulLog (q i)) - negMulLog s
    simp [hq, ← hs, negMulLog_zero]
  · let r (i : ι) := q i / s
    have hr0 (i : ι) : 0 ≤ r i := div_nonneg (hQ0 i) hs.le
    have hr1 : ∑ i, r i = 1 := by
      simp only [r, ← Finset.sum_div]
      exact div_self hs.ne'
    have hR (a : α) (ha : ∀ i, q i = 0 → p a i = 0) :
        (∑ i, negMulLog (p a i)) - negMulLog (z a) ≤ ∑ i, -p a i * Real.log (r i) :=
      columnEntropy_conditional_le_cross _ (p a) r (fun i _ => h0 a i) (fun i _ => hr0 i) hr1
        (fun i _ hi => ha i ((div_eq_zero_iff.mp hi).resolve_right hs.ne'))
    have hJ := integral_mono_ae hInt
      (integrable_finsetSum _ (fun i _ => (hpI i).neg.mul_const (Real.log (r i))))
      (hSupp.mono hR)
    rw [integral_finsetSum _ (fun i _ => (hpI i).neg.mul_const (Real.log (r i)))] at hJ
    change (∫ a, ((∑ i, negMulLog (p a i)) - negMulLog (z a)) ∂μ) ≤
      ∑ i, ∫ a, -p a i * Real.log (r i) ∂μ at hJ
    have hEntry (i : ι) : (∫ a, -p a i * Real.log (r i) ∂μ) = -q i * Real.log (r i) := by
      simp only [q, integral_mul_const, integral_neg]
    simp_rw [hEntry] at hJ
    have hcell (i : ι) : -q i * Real.log (r i) = negMulLog (q i) + q i * Real.log s := by
      by_cases hi : q i = 0
      · simp [hi, negMulLog_zero]
      · unfold r negMulLog
        rw [Real.log_div hi hs.ne']
        ring
    change (∫ a, ((∑ i, negMulLog (p a i)) - negMulLog (z a)) ∂μ) ≤ ∑ i, -q i * Real.log (r i) at hJ
    simp_rw [hcell] at hJ
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hJ
    change _ ≤ (∑ i, negMulLog (q i)) - negMulLog s
    simpa only [negMulLog, sub_neg_eq_add] using hJ

/-- The difference between the auxiliary's information about two finite
outputs is bounded by the first output's entropy given the second. The same
measurable auxiliary is used by both outputs. -/
theorem finite_output_information_difference_le {α β γ : Type*} [MeasurableSpace α]
    [Fintype β] [Fintype γ] {μ : Measure α} [IsFiniteMeasure μ] (p : α → β → γ → ℝ)
    (hmeas : ∀ i j, Measurable (fun a => p a i j))
    (h0 : ∀ a i j, 0 ≤ p a i j) (h1 : ∀ a, (∑ i, ∑ j, p a i j) ≤ 1) :
    let row (a : α) (i : β) := ∑ j, p a i j
    let col (a : α) (j : γ) := ∑ i, p a i j
    let marginal (i : β) (j : γ) := ∫ a, p a i j ∂μ
    ((∑ i, negMulLog (∫ a, row a i ∂μ)) - (∫ a, ∑ i, negMulLog (row a i) ∂μ)) -
      ((∑ j, negMulLog (∫ a, col a j ∂μ)) - (∫ a, ∑ j, negMulLog (col a j) ∂μ)) ≤
        (∑ i, ∑ j, negMulLog (marginal i j)) - ∑ j, negMulLog (∫ a, col a j ∂μ) := by
  intro row col marginal
  have hr0 (a : α) (i : β) : 0 ≤ row a i := Finset.sum_nonneg (fun j _ => h0 a i j)
  have hc0 (a : α) (j : γ) : 0 ≤ col a j := Finset.sum_nonneg (fun i _ => h0 a i j)
  have hr1 (a : α) (i : β) : row a i ≤ 1 :=
    (Finset.single_le_sum (fun k _ => hr0 a k) (Finset.mem_univ i)).trans (h1 a)
  have hc1 (a : α) (j : γ) : col a j ≤ 1 := by
    have h := Finset.single_le_sum (fun k _ => hc0 a k) (Finset.mem_univ j)
    change _ ≤ ∑ j, ∑ i, p a i j at h
    rw [Finset.sum_comm] at h
    exact h.trans (h1 a)
  have hp1 (a : α) (i : β) (j : γ) : p a i j ≤ 1 :=
    (Finset.single_le_sum (fun k _ => h0 a i k) (Finset.mem_univ j)).trans (hr1 a i)
  have hp (i : β) (j : γ) : Integrable (fun a => p a i j) μ :=
    (integrable_const (1 : ℝ)).mono' (hmeas i j).aestronglyMeasurable
      (Eventually.of_forall (fun a => by rw [Real.norm_of_nonneg (h0 a i j)]; exact hp1 a i j))
  have hr (i : β) : Integrable (fun a => negMulLog (row a i)) μ :=
    integrable_timingEntropy_comp _ (Finset.measurable_sum _ (fun j _ => hmeas i j))
      (fun a => hr0 a i) (fun a => hr1 a i)
  have hc (j : γ) : Integrable (fun a => negMulLog (col a j)) μ :=
    integrable_timingEntropy_comp _ (Finset.measurable_sum _ (fun i _ => hmeas i j))
      (fun a => hc0 a j) (fun a => hc1 a j)
  have hJ (i : β) (j : γ) : Integrable (fun a => negMulLog (p a i j)) μ :=
    integrable_timingEntropy_comp _ (hmeas i j) (fun a => h0 a i j) (fun a => hp1 a i j)
  have hJsum (i : β) : Integrable (fun a => ∑ j, negMulLog (p a i j)) μ :=
    integrable_finsetSum _ (fun j _ => hJ i j)
  have hrow (i : β) : (∫ a, row a i ∂μ) = ∑ j, marginal i j := by
    unfold row marginal
    exact integral_finsetSum _ (fun j _ => hp i j)
  have hj (i : β) : (∫ a, ∑ j, negMulLog (p a i j) ∂μ) - (∫ a, negMulLog (row a i) ∂μ) ≤
      (∑ j, negMulLog (marginal i j)) - negMulLog (∫ a, row a i ∂μ) := by
    rw [← integral_sub (hJsum i) (hr i), hrow i]
    exact integral_column_conditionalEntropy_le (μ := μ) (fun a j => p a i j)
      (hmeas i) (fun a j => h0 a i j) (fun a => hr1 a i)
  have hJensen := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i)
  simp only [Finset.sum_sub_distrib] at hJensen
  rw [← integral_finsetSum _ (fun i _ => hJsum i), ← integral_finsetSum _ (fun i _ => hr i)] at hJensen
  have hMerge : (∫ a, ∑ j, negMulLog (col a j) ∂μ) ≤ ∫ a, ∑ i, ∑ j, negMulLog (p a i j) ∂μ := by
    apply integral_mono (integrable_finsetSum _ (fun j _ => hc j)) (integrable_finsetSum _ (fun i _ => hJsum i))
    intro a
    change (∑ j, negMulLog (col a j)) ≤ ∑ i, ∑ j, negMulLog (p a i j)
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun j _ => merge_columnEntropy_le Finset.univ (fun i => p a i j) (fun i _ => h0 a i j))
  linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``integral_column_conditionalEntropy_le, ``finite_output_information_difference_le] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
