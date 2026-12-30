import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.UniformTails

/-! A deletion comparison for edges with small positive Bellman slack. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Every scheduled edge includes the first eligible arrival mass. -/
theorem edgeWeight_ge_first_slot {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {i j : ℕ} (hij : i < j) : q * xGrid q i ≤ edgeWeight q i j := by
  have h := (xGrid_strictAnti hq0 hq1).antitone (show i + 1 ≤ j by omega)
  have hStep : q * xGrid q i = xGrid q i - xGrid q (i + 1) := by
    unfold xGrid
    rw [pow_succ]
    ring
  rw [hStep, edgeWeight]
  exact sub_le_sub_left h _

/-- The entropy loss from joining two consecutive edges gives a lower bound
on the potential decrease, with an explicit error from the two edge slacks.
Short first steps have a uniform positive penalty. -/
theorem local_deletion_bound_with_slack {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V z : ℕ → ℝ)
    {i t j : ℕ} (hit : i < t) (htj : t < j) (hSkip : 0 ≤ edgeSlack q V z i j) :
    let u := edgeWeight q i t / edgeWeight q i j
    let penalty := binEnt u / u
    0 ≤ penalty ∧
      penalty - (edgeSlack q V z i t + edgeSlack q V z t j) / edgeWeight q i t ≤ z t - z j ∧
      ∀ d : ℕ, t - i ≤ d → -Real.log (1 - q * xGrid q d) ≤ penalty := by
  intro u penalty
  let w := edgeWeight q i j
  let b := edgeWeight q i t
  let e := edgeWeight q t j
  have hw : 0 < w := edgeWeight_pos hq0 hq1 (hit.trans htj)
  have hb : 0 < b := edgeWeight_pos hq0 hq1 hit
  have he : 0 < e := edgeWeight_pos hq0 hq1 htj
  have hSplit : w = b + e := by unfold w b e edgeWeight; ring
  have hu : 0 < u := div_pos hb hw
  have hB : b = u * w := (div_mul_cancel₀ b hw.ne').symm
  have hE : e = (1 - u) * w := by linarith only [hSplit, hB]
  have hU1 : u < 1 := (div_lt_one hw).mpr (by linarith only [hSplit, he])
  have h1U : 0 < 1 - u := sub_pos.mpr hU1
  have hLB : Real.log b = Real.log u + Real.log w := by rw [hB, Real.log_mul hu.ne' hw.ne']
  have hLE : Real.log e = Real.log (1 - u) + Real.log w := by rw [hE, Real.log_mul h1U.ne' hw.ne']
  have hSkipEq : w * (Real.log w + z j) - b * (Real.log b + z t) - e * (Real.log e + z j) =
      edgeSlack q V z i t + edgeSlack q V z t j - edgeSlack q V z i j := by
    unfold w b e edgeSlack branchF edgeWeight
    ring
  have hJoin : w * binEnt u - b * (z t - z j) =
      edgeSlack q V z i t + edgeSlack q V z t j - edgeSlack q V z i j := by
    rw [← hSkipEq, hLB, hLE, hB, hE]
    unfold binEnt negMulLog
    ring
  have hH0 : 0 ≤ binEnt u := by
    unfold binEnt
    exact add_nonneg (negMulLog_nonneg hu.le hU1.le)
      (negMulLog_nonneg h1U.le (sub_le_self _ hu.le))
  have hPenalty0 : 0 ≤ penalty := div_nonneg hH0 hu.le
  have hPenalty : penalty = (w * binEnt u) / b := by
    unfold penalty
    rw [hB]
    field_simp [hu.ne', hw.ne']
  refine ⟨hPenalty0, ?_, fun d hd => ?_⟩
  · change penalty - (edgeSlack q V z i t + edgeSlack q V z t j) / b ≤ _
    rw [hPenalty, ← sub_div, div_le_iff₀ hb]
    linarith only [hJoin, hSkip]
  · have hX : xGrid q t = xGrid q i * xGrid q (t - i) := by
      unfold xGrid
      rw [← pow_add, Nat.add_sub_of_le hit.le]
    have hWt : w ≤ xGrid q i := sub_le_self _ (xGrid_pos hq1 j).le
    have hEv : q * xGrid q t ≤ e := edgeWeight_ge_first_slot hq0 hq1 htj
    have hAnt : xGrid q d ≤ xGrid q (t - i) := (xGrid_strictAnti hq0 hq1).antitone hd
    have hQ : q * xGrid q d * w ≤ e := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAnt hq0.le) hw.le).trans ?_
      refine (mul_le_mul_of_nonneg_left hWt (mul_nonneg hq0.le (xGrid_pos hq1 _).le)).trans ?_
      rw [hX] at hEv
      nlinarith only [hEv]
    have hGap : q * xGrid q d ≤ 1 - u := by
      have h := (le_div_iff₀ hw).mpr hQ
      have hRatio : e / w = 1 - u := by rw [hE, mul_div_cancel_right₀ _ hw.ne']
      rwa [hRatio] at h
    have hLog : Real.log u ≤ Real.log (1 - q * xGrid q d) := Real.log_le_log hu (by linarith only [hGap])
    have hEntropy : -Real.log u ≤ penalty := by
      apply (le_div_iff₀ hu).mpr
      unfold binEnt negMulLog
      have hNonneg := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h1U.le
        (Real.log_nonpos h1U.le (sub_le_self _ hu.le)))
      linarith only [hNonneg]
    exact (neg_le_neg hLog).trans hEntropy

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``edgeWeight_ge_first_slot, ``local_deletion_bound_with_slack] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
