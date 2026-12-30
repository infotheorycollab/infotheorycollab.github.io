import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedEntropyColumn
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedFiniteCoupling

/-! The finite capped outputs obey the printed conditional entropy budget
uniformly in the output cutoff. -/

noncomputable section

open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem binaryEnvelope_mono {b ε : ℝ} (hb : 0 ≤ b) (hbe : b ≤ ε) (he : 0 < ε) (he1 : ε ≤ 1) :
    b * (1 - Real.log b) ≤ ε * (1 - Real.log ε) := by
  have hlog := Real.log_nonpos he.le he1
  rcases hb.eq_or_lt with rfl | hb
  · simpa only [zero_mul] using mul_nonneg he.le (sub_nonneg.mpr (hlog.trans zero_le_one))
  have h := Real.negMulLog_le_one_sub_self (div_nonneg hb.le he.le)
  simp only [Real.negMulLog_eq_neg] at h
  rw [Real.log_div hb.ne' he.ne'] at h
  have hmul := mul_le_mul_of_nonneg_right h he.le
  have h1 : -(b / ε * (Real.log b - Real.log ε)) * ε = -(b * (Real.log b - Real.log ε)) := by
    field_simp [he.ne']
  have h2 : (1 - b / ε) * ε = ε - b := by field_simp [he.ne']
  rw [h1, h2] at hmul
  linarith [mul_nonneg (sub_nonneg.mpr hbe) (neg_nonneg.mpr hlog)]

namespace ClippedCausalLaw

variable {q : ℝ} {m : ℕ} {α : Type*} [MeasurableSpace α]

private def cappedMismatchCells (m N : ℕ) (t : Fin (N + 2)) : Finset (Fin (N + 2)) :=
  Finset.univ.filter (fun z => m ≤ z.val ∧ z.val < t.val)

private theorem cappedOutput_zero_of_outside (L : ClippedCausalLaw q m α) (hm : 1 ≤ m)
    (N : ℕ) {z t : Fin (N + 2)} (hnt : z ≠ t) (hz : z ∉ cappedMismatchCells m N t) :
    L.cappedJointOutput N z t = 0 := by
  have hz' : ¬ (m ≤ z.val ∧ z.val < t.val) := by simpa [cappedMismatchCells] using hz
  unfold cappedJointOutput
  have h0 (a : α) : L.cappedJointMass N a z t = 0 := by
    rw [L.cappedJointMass_eq]
    have h (g : ℕ) : ¬(outputCap N (L.decision a g) = z ∧ outputCap N (L.physicalWait a g) = t) := by
      intro heq
      have hn : outputCap N (L.decision a g) ≠ outputCap N (L.physicalWait a g) := by
        rw [heq.1, heq.2]
        exact hnt
      have hh := L.capped_mismatch_range hm N a g hn
      rw [heq.1, heq.2] at hh
      exact hz' ⟨hh.2.1, hh.2.2.1⟩
    simp [h]
  simp [h0]

private theorem cappedMismatchCells_card_le (m N : ℕ) (t : Fin (N + 2)) :
    (cappedMismatchCells m N t).card ≤ t.val - m := by
  rw [← Nat.card_Ico]
  apply Finset.card_le_card_of_injOn (f := Fin.val)
  · intro z hz
    simpa [cappedMismatchCells] using hz
  · exact Fin.val_injective.injOn

/-- Uniform bound on the conditional entropy of the finite capped clipped
output given the finite capped physical output. -/
theorem capped_conditionalEntropy_le (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) :
    (∑ z, ∑ t, negMulLog (L.cappedJointOutput N z t)) - ∑ t, negMulLog (∑ z, L.cappedJointOutput N z t) ≤
      xGrid q m * (1 - Real.log (xGrid q m) + Real.log (1 / q)) := by
  let J := L.cappedJointOutput N
  let S := cappedMismatchCells m N
  let a (t : Fin (N + 2)) := J t t
  let b (t : Fin (N + 2)) := ∑ z ∈ S t, J z t
  let B := ∑ t, b t
  let ε := xGrid q m
  have hε0 : 0 < ε := xGrid_pos hq1 m
  have hε1 : ε < 1 := by
    simpa [ε, xGrid] using pow_lt_one₀ (sub_nonneg.mpr hq1.le) (sub_lt_self 1 hq0) (by omega : m ≠ 0)
  have hJ0 (z t : Fin (N + 2)) : 0 ≤ J z t :=
    integral_nonneg (fun u => L.cappedJointMass_nonneg hq0 hq1 N u z t)
  have hb0 (t : Fin (N + 2)) : 0 ≤ b t := Finset.sum_nonneg (fun z _ => hJ0 z t)
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun t _ => hb0 t)
  have hDiag (t : Fin (N + 2)) : t ∉ S t := by simp [S, cappedMismatchCells]
  have hSupport (t : Fin (N + 2)) (F : ℝ → ℝ) (hF : F 0 = 0) :
      (∑ z, F (J z t)) = F (a t) + ∑ z ∈ S t, F (J z t) := by
    have hsum := Finset.sum_subset (Finset.subset_univ (insert t (S t))) (f := fun z => F (J z t))
      (fun z _ hz => by
        change F (L.cappedJointOutput N z t) = 0
        rw [L.cappedOutput_zero_of_outside hm N (fun h => hz (Finset.mem_insert.mpr (Or.inl h)))
          (fun h => hz (Finset.mem_insert.mpr (Or.inr h))), hF])
    rw [Finset.sum_insert (hDiag t)] at hsum
    exact hsum.symm
  have hP (t : Fin (N + 2)) : (∑ z, J z t) = a t + b t := hSupport t id rfl
  have hSplit (t : Fin (N + 2)) :
      (∑ z, negMulLog (J z t)) - negMulLog (∑ z, J z t) =
        negMulLog (a t) + (∑ z ∈ S t, negMulLog (J z t)) - negMulLog (a t + b t) := by
    rw [hP t, hSupport t negMulLog negMulLog_zero]
  have hB (t : Fin (N + 2)) : b t = ∑ z, J z t * (if z ≠ t then 1 else 0) := by
    change (∑ z ∈ S t, J z t) = _
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    apply Finset.sum_subset
    · intro z hz
      simp only [S, cappedMismatchCells, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact fun h => (ne_of_lt hz.2) (congrArg Fin.val h)
    · intro z hz hS
      exact L.cappedOutput_zero_of_outside hm N (Finset.mem_filter.mp hz).2 hS
  obtain ⟨hBbud, hDbud⟩ := L.capped_mismatch_budget hm hq0 hq1 N
  rw [Finset.sum_comm] at hBbud hDbud
  have hBe : B ≤ ε := by simpa only [B, hB] using hBbud
  have hD : (∑ t, b t * Real.log ((t.val - m : ℕ) : ℝ)) ≤ ε * Real.log (1 / q) := by
    simp_rw [hB, Finset.sum_mul]
    refine (le_of_eq (Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun z _ => ?_)))).trans hDbud
    by_cases h : z ≠ t
    · simp only [ite_eq_left h, mul_one]
      rfl
    · simp only [ite_eq_right h, mul_zero, zero_mul]
  have h1 : (∑ t, a t) = 1 - B := by
    have htot := L.cappedJointOutput_weighted_sum hq0 hq1 N (fun _ _ => 1)
    simp only [mul_one, (geomPMF_hasSum hq0 hq1).tsum_eq, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul] at htot
    change (∑ z, ∑ t, J z t) = 1 at htot
    rw [Finset.sum_comm] at htot
    simp_rw [hP, Finset.sum_add_distrib] at htot
    dsimp [B]
    linarith
  change (∑ z, ∑ t, negMulLog (J z t)) - ∑ t, negMulLog (∑ z, J z t) ≤ _
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  rcases hB0.eq_or_lt with hz | hBpos
  · have hbZ (t : Fin (N + 2)) : b t = 0 := by
      have ht : b t ≤ B := Finset.single_le_sum (fun u _ => hb0 u) (Finset.mem_univ t)
      exact le_antisymm (ht.trans_eq hz.symm) (hb0 t)
    have hZ (t : Fin (N + 2)) : (∑ z ∈ S t, negMulLog (J z t)) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have ht : J z t ≤ b t := Finset.single_le_sum (fun j _ => hJ0 j t) hz
      rw [hbZ t] at ht
      rw [le_antisymm ht (hJ0 z t), negMulLog_zero]
    simp only [hSplit, hZ, hbZ, add_zero, sub_self, Finset.sum_const_zero]
    have hl := Real.log_nonpos hε0.le hε1.le
    have hq := Real.log_nonneg ((one_le_div hq0).mpr hq1.le)
    exact mul_nonneg hε0.le (by linarith)
  · have hB1 := hBe.trans_lt hε1
    have hterm (t : Fin (N + 2)) :
        (∑ z, negMulLog (J z t)) - negMulLog (∑ z, J z t) ≤
          -a t * Real.log (1 - B) - b t * Real.log B + b t * Real.log ((t.val - m : ℕ) : ℝ) := by
      rw [hSplit]
      by_cases hS : (S t).Nonempty
      · have hu := matched_columnEntropy_le (S t) hS (fun z => J z t) (fun z _ => hJ0 z t) (hJ0 t t) hBpos hB1
        change _ ≤ -a t * Real.log (1 - B) - b t * Real.log B + b t * Real.log ((S t).card : ℝ) at hu
        have hlog := Real.log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr hS))
          (Nat.cast_le.mpr (cappedMismatchCells_card_le m N t))
        exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlog (hb0 t)) _)
      · have hS0 := Finset.not_nonempty_iff_eq_empty.mp hS
        have hbZ : b t = 0 := by simp [b, hS0]
        rw [hS0, Finset.sum_empty, hbZ, zero_mul, zero_mul, sub_zero, add_zero, add_zero, sub_self]
        have hlog : Real.log (1 - B) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr hB1.le) (by linarith)
        exact (mul_nonneg (hJ0 t t) (neg_nonneg.mpr hlog)).trans_eq (by ring)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hterm t)
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib] at hsum
    rw [h1, ← Finset.sum_sub_distrib] at hsum
    change _ ≤ -(1 - B) * Real.log (1 - B) - B * Real.log B + _ at hsum
    have hBinary := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hB1.le)
    simp only [Real.negMulLog_eq_neg] at hBinary
    have hEnv := binaryEnvelope_mono hB0 hBe hε0 hε1.le
    change _ ≤ ε * (1 - Real.log ε + Real.log (1 / q))
    linarith

end ClippedCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``ClippedCausalLaw.capped_conditionalEntropy_le
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "ClippedCausalLaw.capped_conditionalEntropy_le depends on disallowed axioms: {extra}"
