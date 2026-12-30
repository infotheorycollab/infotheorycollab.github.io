import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.TailEntropy

/-! An entropy bound for one column of the max-coupling distribution: one
matched value and finitely many mismatching values. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem negMulLog_le_affine_cross {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    negMulLog p ≤ -p * Real.log r + r - p := by
  by_cases h : p = 0
  · simpa [h, negMulLog_zero] using hr.le
  · have hg := bregman_nonneg hp hr
    rw [bregman, ite_eq_right h, Real.log_div h hr.ne'] at hg
    unfold negMulLog
    linarith

/-- Summing a finite column into a single cell cannot increase its entropy. -/
theorem merge_columnEntropy_le {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) :
    negMulLog (∑ i ∈ S, p i) ≤ ∑ i ∈ S, negMulLog (p i) := by
  let s := ∑ i ∈ S, p i
  have hle (i : ι) (hi : i ∈ S) : p i ≤ s := Finset.single_le_sum hp hi
  have hs : 0 ≤ s := Finset.sum_nonneg hp
  rcases hs.eq_or_lt with hz | hpos
  · have hzero (i : ι) (hi : i ∈ S) : p i = 0 := le_antisymm ((hle i hi).trans_eq hz.symm) (hp i hi)
    change negMulLog s ≤ _
    rw [← hz, negMulLog_zero, Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, negMulLog_zero])]
  · calc
      negMulLog s = ∑ i ∈ S, p i * (-Real.log s) := by unfold negMulLog; rw [← Finset.sum_mul]; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hz : p i = 0
        · simp [hz, negMulLog_zero]
        · have hlog := Real.log_le_log (lt_of_le_of_ne (hp i hi) (Ne.symm hz)) (hle i hi)
          unfold negMulLog
          nlinarith [mul_le_mul_of_nonneg_left hlog (hp i hi)]

/-- A finite column of arbitrary mass has conditional entropy at most its
cross entropy against a normalized reference law covering its support. -/
theorem columnEntropy_conditional_le_cross {ι : Type*} (S : Finset ι) (p r : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hr : ∀ i ∈ S, 0 ≤ r i) (hR : ∑ i ∈ S, r i = 1)
    (hsupp : ∀ i ∈ S, r i = 0 → p i = 0) :
    (∑ i ∈ S, negMulLog (p i)) - negMulLog (∑ i ∈ S, p i) ≤
      ∑ i ∈ S, -p i * Real.log (r i) := by
  let s := ∑ i ∈ S, p i
  have hs : 0 ≤ s := Finset.sum_nonneg hp
  rcases hs.eq_or_lt with hz | hs
  · have hzero (i : ι) (hi : i ∈ S) : p i = 0 :=
      le_antisymm ((Finset.single_le_sum hp hi).trans_eq hz.symm) (hp i hi)
    change _ - negMulLog s ≤ _
    rw [← hz, negMulLog_zero]
    apply le_of_eq
    rw [Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, negMulLog_zero]),
      Finset.sum_eq_zero (fun i hi => by rw [hzero i hi]; simp), sub_zero]
  · have hterm (i : ι) (hi : i ∈ S) : negMulLog (p i) ≤
      -p i * Real.log s - p i * Real.log (r i) + s * r i - p i := by
      by_cases h : r i = 0
      · simp [h, hsupp i hi h, negMulLog_zero]
      · have hrpos := lt_of_le_of_ne (hr i hi) (Ne.symm h)
        have hcross := negMulLog_le_affine_cross (hp i hi) (mul_pos hs hrpos)
        rw [Real.log_mul hs.ne' h] at hcross
        linarith
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum, hR, mul_one] at h
    rw [neg_mul] at h
    change (∑ i ∈ S, negMulLog (p i)) ≤ -(s * Real.log s) - ∑ i ∈ S, p i * Real.log (r i) + s - s at h
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    change (∑ i ∈ S, negMulLog (p i)) - -(s * Real.log s) ≤ -∑ i ∈ S, p i * Real.log (r i)
    linarith only [h]

/-- The entropy of a finite column of mass `s` is at most the entropy of its
mass plus `s` times the logarithm of the number of cells. -/
theorem finite_columnEntropy_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (p : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (∑ i ∈ S, negMulLog (p i)) ≤
      negMulLog (∑ i ∈ S, p i) + (∑ i ∈ S, p i) * Real.log (S.card : ℝ) := by
  let s := ∑ i ∈ S, p i
  let n := (S.card : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hs : 0 ≤ s := Finset.sum_nonneg hp
  rcases hs.eq_or_lt with hz | hpos
  · have hzero (i : ι) (hi : i ∈ S) : p i = 0 := by
      have hle : p i ≤ s := Finset.single_le_sum hp hi
      exact le_antisymm (hle.trans_eq hz.symm) (hp i hi)
    change _ ≤ negMulLog s + s * Real.log n
    rw [← hz, negMulLog_zero, zero_mul, add_zero]
    exact (Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, negMulLog_zero])).le
  · have hcross := Finset.sum_le_sum (fun i hi => negMulLog_le_affine_cross (hp i hi) (div_pos hpos hn))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hcross
    rw [neg_mul] at hcross
    change _ ≤ -(s * Real.log (s / n)) + n * (s / n) - s at hcross
    rw [Real.log_div hpos.ne' hn.ne', mul_comm n, div_mul_cancel₀ _ hn.ne'] at hcross
    change (∑ i ∈ S, negMulLog (p i)) ≤ -(s * Real.log s) + s * Real.log n
    linarith only [hcross]

/-- Splitting a mass into a match and a mismatch costs at most the binary
cross entropy with any strictly interior reference mismatch probability. -/
theorem binary_split_cost_le {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ) (hθ1 : θ < 1) :
    negMulLog a + negMulLog b - negMulLog (a + b) ≤ -a * Real.log (1 - θ) - b * Real.log θ := by
  rcases (add_nonneg ha hb).eq_or_lt with hz | hs
  · have hza : a = 0 := by linarith
    have hzb : b = 0 := by linarith
    simp [hza, hzb, negMulLog_zero]
  · have hγ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hA := negMulLog_le_affine_cross ha (mul_pos hs hγ)
    have hB := negMulLog_le_affine_cross hb (mul_pos hs hθ)
    rw [Real.log_mul hs.ne' hγ.ne'] at hA
    rw [Real.log_mul hs.ne' hθ.ne'] at hB
    change negMulLog a + negMulLog b - -((a + b) * Real.log (a + b)) ≤ _
    linarith only [hA, hB]

/-- If a column has one matched cell and at most `|S|` mismatching cells, its
unnormalized conditional entropy is at most the binary cross entropy plus the
mismatching mass times `log |S|`. -/
theorem matched_columnEntropy_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (p : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i) {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (hθ1 : θ < 1) :
    negMulLog a + (∑ i ∈ S, negMulLog (p i)) - negMulLog (a + ∑ i ∈ S, p i) ≤
      -a * Real.log (1 - θ) - (∑ i ∈ S, p i) * Real.log θ + (∑ i ∈ S, p i) * Real.log (S.card : ℝ) := by
  have h := finite_columnEntropy_le S hS p hp
  have hb := binary_split_cost_le ha (Finset.sum_nonneg hp) hθ hθ1
  linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``matched_columnEntropy_le
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "matched_columnEntropy_le depends on disallowed axioms: {extra}"
