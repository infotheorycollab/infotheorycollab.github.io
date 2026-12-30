import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCausalLaw

/-! Probability and weighted conditional support size in the max-coupling. -/

noncomputable section

open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The logarithm of the geometric residual, integrated over the tail, is at most
its tail probability times the logarithm of its conditional mean. -/
theorem geomPMF_tail_log_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    Summable (fun g : ℕ => geomPMF q g * Real.log ((g - m : ℕ) : ℝ)) ∧
      (∑' g : ℕ, geomPMF q g * Real.log ((g - m : ℕ) : ℝ)) ≤ xGrid q m * Real.log (1 / q) := by
  let w (g : ℕ) := if m < g then geomPMF q g else 0
  let f (g : ℕ) := geomPMF q g * Real.log ((g - m : ℕ) : ℝ)
  have hTail := geomPMF_tail_hasSum hq0 hq1 m
  have hEx := geomPMF_excess_hasSum hq0 hq1 m
  have hlog0 (g : ℕ) : 0 ≤ Real.log ((g - m : ℕ) : ℝ) := by
    by_cases hg : m < g
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ g - m by omega))
    · simp [Nat.sub_eq_zero_of_le (by omega : g ≤ m)]
  have hs : Summable f := by
    apply hEx.summable.of_nonneg_of_le (fun g => mul_nonneg (geomPMF_nonneg hq0 hq1 g) (hlog0 g))
    intro g
    rw [mul_comm ((g - m : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (geomPMF_nonneg hq0 hq1 g)
  have hbound (g : ℕ) : f g ≤
      w g * (Real.log (1 / q) - 1) + q * (((g - m : ℕ) : ℝ) * geomPMF q g) := by
    by_cases hg : m < g
    · have hpos : 0 < ((g - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < g - m by omega)
      have h := Real.log_le_sub_one_of_pos (mul_pos hpos hq0)
      rw [Real.log_mul hpos.ne' hq0.ne'] at h
      have hlog : Real.log (1 / q) = -Real.log q := by rw [one_div, Real.log_inv]
      have h' : Real.log ((g - m : ℕ) : ℝ) ≤
          Real.log (1 / q) - 1 + q * ((g - m : ℕ) : ℝ) := by rw [hlog]; linarith
      unfold f w
      rw [ite_eq_left hg]
      have hm := mul_le_mul_of_nonneg_left h' (geomPMF_nonneg hq0 hq1 g)
      linarith only [hm, show geomPMF q g * (Real.log (1 / q) - 1 + q * ((g - m : ℕ) : ℝ)) =
        geomPMF q g * (Real.log (1 / q) - 1) + q * (((g - m : ℕ) : ℝ) * geomPMF q g) by ring]
    · simp [f, w, hg, Nat.sub_eq_zero_of_le (by omega : g ≤ m)]
  have hr := (hTail.mul_right (Real.log (1 / q) - 1)).add (hEx.mul_left q)
  have h := hs.tsum_le_tsum hbound hr.summable
  rw [hr.tsum_eq, mul_comm q, div_mul_cancel₀ _ hq0.ne'] at h
  exact ⟨hs, h.trans_eq (by ring)⟩

namespace ClippedCausalLaw

variable {q : ℝ} {m : ℕ} {α : Type*} [MeasurableSpace α]

/-- Joint mass of a mismatch and a fixed original arrival time. -/
def mismatchAt (L : ClippedCausalLaw q m α) (g : ℕ) : ℝ :=
  ∫ a, if L.physicalWait a g ≠ L.decision a g then geomPMF q g else 0 ∂(L.auxiliaryLaw : Measure α)

private theorem measurable_mismatch (L : ClippedCausalLaw q m α) (g : ℕ) :
    MeasurableSet {a : α | L.physicalWait a g ≠ L.decision a g} := by
  have h : {a : α | L.physicalWait a g ≠ L.decision a g} =
      (fun a => (L.physicalWait a g, L.decision a g)) ⁻¹' {p : ℕ × ℕ | p.1 ≠ p.2} := rfl
  rw [h]
  exact (L.measurable_physicalWait g |>.prodMk (L.measurable_decision g)) (Set.to_countable _).measurableSet

lemma mismatchAt_nonneg (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1) (g : ℕ) :
    0 ≤ L.mismatchAt g := integral_nonneg (fun a => by
      split_ifs
      · exact geomPMF_nonneg hq0 hq1 g
      · exact le_rfl)

lemma mismatchAt_le_tail (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1) (g : ℕ) :
    L.mismatchAt g ≤ (if m < g then geomPMF q g else 0) := by
  by_cases hg : m < g
  · rw [ite_eq_left hg]
    unfold mismatchAt
    have hf : Integrable (fun a => if L.physicalWait a g ≠ L.decision a g then geomPMF q g else 0)
        (L.auxiliaryLaw : Measure α) :=
      (integrable_const (geomPMF q g)).mono'
        (Measurable.ite (L.measurable_mismatch g) measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun a => by
          split_ifs <;> simp [Real.norm_of_nonneg (geomPMF_nonneg hq0 hq1 g), geomPMF_nonneg hq0 hq1 g]))
    have h := integral_mono hf (integrable_const (geomPMF q g)) (fun a => by
      split_ifs
      · exact le_rfl
      · exact geomPMF_nonneg hq0 hq1 g)
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using h
  · simp only [hg, ↓reduceIte, mismatchAt]
    simp [L.physicalWait_eq_of_le _ (by omega : g ≤ m)]

/-- Probability that the physical and clipped outputs differ. -/
def mismatchProbability (L : ClippedCausalLaw q m α) : ℝ := ∑' g, L.mismatchAt g

/-- The mean logarithm of the number of possible clipped outputs in the mismatch case. -/
def mismatchLogCost (L : ClippedCausalLaw q m α) : ℝ :=
  ∑' g, L.mismatchAt g * Real.log ((g - m : ℕ) : ℝ)

/-- Both terms from the mismatch event in the clipped error bound. -/
theorem mismatch_bounds (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ L.mismatchProbability ∧ L.mismatchProbability ≤ xGrid q m ∧
      L.mismatchLogCost ≤ xGrid q m * Real.log (1 / q) := by
  have hTail := geomPMF_tail_hasSum hq0 hq1 m
  have hs := hTail.summable.of_nonneg_of_le (L.mismatchAt_nonneg hq0 hq1) (L.mismatchAt_le_tail hq0 hq1)
  refine ⟨tsum_nonneg (L.mismatchAt_nonneg hq0 hq1),
    (hs.tsum_le_tsum (L.mismatchAt_le_tail hq0 hq1) hTail.summable).trans_eq hTail.tsum_eq, ?_⟩
  obtain ⟨hlogSum, hlogLe⟩ := geomPMF_tail_log_le hq0 hq1 m
  have hlog0 (g : ℕ) : 0 ≤ Real.log ((g - m : ℕ) : ℝ) := by
    by_cases hg : m < g
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ g - m by omega))
    · simp [Nat.sub_eq_zero_of_le (by omega : g ≤ m)]
  have hn (g : ℕ) : 0 ≤ L.mismatchAt g * Real.log ((g - m : ℕ) : ℝ) :=
    mul_nonneg (L.mismatchAt_nonneg hq0 hq1 g) (hlog0 g)
  have hterm (g : ℕ) : L.mismatchAt g * Real.log ((g - m : ℕ) : ℝ) ≤
      geomPMF q g * Real.log ((g - m : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (hlog0 g)
    exact (L.mismatchAt_le_tail hq0 hq1 g).trans (by
      split_ifs
      · exact le_rfl
      · exact geomPMF_nonneg hq0 hq1 g)
  exact ((hlogSum.of_nonneg_of_le hn hterm).tsum_le_tsum hterm hlogSum).trans hlogLe

end ClippedCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``geomPMF_tail_log_le, ``ClippedCausalLaw.mismatch_bounds] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
