import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableCausalLaw

/-! Exact availability moments and pointwise bounds for the max-coupling. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The first moment of the geometric availability law. -/
theorem geomPMF_mean_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun g : ℕ => (g : ℝ) * geomPMF q g) (1 / q) := by
  have hnorm : ‖1 - q‖ < 1 := by rw [Real.norm_of_nonneg (sub_nonneg.mpr hq1.le)]; linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm).mul_left q
  have hval : q * (1 / (1 - (1 - q)) ^ (1 + 1)) = 1 / q := by
    rw [show 1 - (1 - q) = q by ring]
    field_simp [hq0.ne']
  rw [hval] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert h using 1
  ext g
  simp only [Nat.choose_one_right, geomPMF, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  ring

/-- Geometric memorylessness as an identity of mass functions. -/
theorem geomPMF_shift_succ (q : ℝ) (m g : ℕ) :
    geomPMF q (g + (m + 1)) = xGrid q m * geomPMF q (g + 1) := by
  have h : g + (m + 1) = g + m + 1 := by omega
  rw [h]
  simp only [geomPMF, xGrid, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_add]
  ring

/-- The probability of the event changed by clipping at slot `m`. -/
theorem geomPMF_tail_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    HasSum (fun g : ℕ => if m < g then geomPMF q g else 0) (xGrid q m) := by
  have hp := (geomPMF_hasSum hq0 hq1).mul_left (xGrid q m)
  rw [mul_one, ← hasSum_nat_add_iff' 1] at hp
  have hp' : HasSum (fun g : ℕ => xGrid q m * geomPMF q (g + 1)) (xGrid q m) := by
    simpa [geomPMF] using hp
  rw [← hasSum_nat_add_iff' (m + 1)]
  have hz : (∑ g ∈ Finset.range (m + 1), if m < g then geomPMF q g else 0) = 0 := by
    exact Finset.sum_eq_zero (fun g hg => ite_eq_right (by have := Finset.mem_range.mp hg; omega))
  rw [hz, sub_zero]
  convert hp' using 1
  ext g
  rw [ite_eq_left (by omega), geomPMF_shift_succ]

/-- The mean excess time beyond slot `m` is `r^m / q`. -/
theorem geomPMF_excess_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    HasSum (fun g : ℕ => ((g - m : ℕ) : ℝ) * geomPMF q g) (xGrid q m / q) := by
  have hp := (geomPMF_mean_hasSum hq0 hq1).mul_left (xGrid q m)
  rw [← hasSum_nat_add_iff' 1] at hp
  have hp' : HasSum (fun g : ℕ => xGrid q m * ((g + 1 : ℕ) : ℝ) * geomPMF q (g + 1))
      (xGrid q m / q) := by
    simpa [geomPMF, mul_assoc, div_eq_mul_inv] using hp
  rw [← hasSum_nat_add_iff' (m + 1)]
  have hz : (∑ g ∈ Finset.range (m + 1), ((g - m : ℕ) : ℝ) * geomPMF q g) = 0 := by
    refine Finset.sum_eq_zero (fun g hg => ?_)
    simp [Nat.sub_eq_zero_of_le (by have := Finset.mem_range.mp hg; omega : g ≤ m)]
  rw [hz, sub_zero]
  convert hp' using 1
  ext g
  rw [show g + (m + 1) - m = g + 1 by omega, geomPMF_shift_succ]
  ring

/-- The mean clipped availability time is `(1 - r^m) / q`. -/
theorem geomPMF_clip_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    HasSum (fun g : ℕ => ((min g m : ℕ) : ℝ) * geomPMF q g) ((1 - xGrid q m) / q) := by
  have h := (geomPMF_mean_hasSum hq0 hq1).sub (geomPMF_excess_hasSum hq0 hq1 m)
  rw [← sub_div] at h
  refine h.congr_fun (fun g => ?_)
  have hg : ((min g m : ℕ) : ℝ) + ((g - m : ℕ) : ℝ) = (g : ℝ) := by
    exact_mod_cast (show min g m + (g - m) = g by omega)
  rw [← sub_mul, ← hg]
  ring

/-- The coupled physical encoder sends at its clipped decision or at the
availability time, whichever is later. -/
def maxCoupledWait (m : ℕ) (f : ℕ → ℕ) (g : ℕ) : ℕ := max (f (min g m)) g

theorem maxCoupledWait_eq_clipped {m g : ℕ} (f : ℕ → ℕ)
    (hf : ∀ t, 1 ≤ t → t ≤ m → t ≤ f t) (hg : g ≤ m) :
    maxCoupledWait m f g = f (min g m) := by
  unfold maxCoupledWait
  apply max_eq_left
  rw [min_eq_left hg]
  rcases Nat.eq_zero_or_pos g with rfl | h
  · exact Nat.zero_le _
  · exact hf g h hg

/-- The extra delay is bounded by the residual beyond the cutoff. -/
theorem maxCoupledWait_extra_le {m g : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ)
    (hf : ∀ t, 1 ≤ t → t ≤ m → t ≤ f t) :
    maxCoupledWait m f g - f (min g m) ≤ g - m := by
  by_cases hg : g ≤ m
  · simp [maxCoupledWait_eq_clipped f hf hg]
  · have hf' := hf m hm le_rfl
    unfold maxCoupledWait
    rw [min_eq_right (Nat.le_of_not_ge hg)]
    omega

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``geomPMF_mean_hasSum, ``geomPMF_tail_hasSum, ``geomPMF_excess_hasSum,
      ``geomPMF_clip_hasSum, ``maxCoupledWait_extra_le] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
