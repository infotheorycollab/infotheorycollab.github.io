import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanResults
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalRateRefinement
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CriticalPotentialPrefix
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CriticalScheduleCount
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteAlphabetCapacity
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RetainedSelectionControl

/-! At the critical parameter no finite causal alphabet can attain or
approach the timing capacity arbitrarily closely. -/

noncomputable section

open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The critical strict inequality of Theorem 4(2). A sufficiently
near-optimal finite-carrier law would cover a fixed finite prefix by schedules
whose robust deletion bounds prohibit such a cover. -/
theorem theorem4_critical_finite_alphabet_gap {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hCritical : capNats q = aParam q) {m : ℕ} (hm : 1 ≤ m) : capFinite q m < capNats q := by
  let c := capNats q
  obtain ⟨P, hP, hOpt, hUnique, hFull, _, _, _, _, _, _, hSlack, hSum, _, _, _, _, _⟩ :=
    lemma1_optimal_bellman_potential hq0 hq1
  let z := zPotential c P.outP
  let V := bellmanV q z
  let A := edgeSlack q V z
  obtain ⟨Q, hQ, hQopt, _, _, _, hTail, _⟩ := theorem3_optimal_output_tails hq0 hq1
  obtain ⟨a, B, ha, haB, hTail⟩ := hTail hCritical
  have hOut (t : ℕ) (ht : 2 ≤ t) : a * xGrid q t ≤ P.outP t ∧
      P.outP t ≤ B * (t : ℝ) * Real.log ((t : ℝ) + 1) * xGrid q t := by
    rw [← hUnique Q hQ hQopt t]
    exact hTail t ht
  obtain ⟨C, _, hSpan⟩ := exists_critical_potential_span hq1 hCritical P.outP hFull ha (ha.trans_le haB) hOut
  let δ := criticalShortPenalty q m
  have hδ : 0 < δ := criticalShortPenalty_pos hq0 hq1 m
  obtain ⟨N, hN, hSize⟩ := exists_critical_cover_cutoff hδ C hm
  let τ := δ * (q * xGrid q N) / (2 * ((N : ℝ) + 1))
  have hτ : 0 < τ := div_pos (mul_pos hδ (mul_pos hq0 (xGrid_pos hq1 N))) (by positivity)
  let pMin := min (P.outP 1) (a * xGrid q N)
  have hMin : 0 < pMin := lt_min (hFull 1 le_rfl) (mul_pos ha (xGrid_pos hq1 N))
  have hMinLower (t : ℕ) (ht : t ∈ Finset.Icc 1 N) : pMin ≤ P.outP t := by
    rcases (Finset.mem_Icc.mp ht).1.eq_or_lt with rfl | ht₂
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
        ((xGrid_strictAnti hq0 hq1).antitone (Finset.mem_Icc.mp ht).2) ha.le).trans (hOut t ht₂).1)
  obtain ⟨⟨hc, _⟩, _⟩ := proposition2_attainment_of_exists hq0 hq1 ⟨P, hP, hOpt⟩
  obtain ⟨M, hM, hControl⟩ := exists_near_optimal_retained_control hq0 hq1 P hP hOpt hFull V hSlack hSum
  let ε := min (c / 4) (min (pMin ^ 2 / (64 * M)) (pMin * τ / (4 * M)))
  have hε : 0 < ε := lt_min (by positivity)
    (lt_min (div_pos (pow_pos hMin _) (by positivity)) (div_pos (mul_pos hMin hτ) (by positivity)))
  have hεsmall : ε < c / 2 := (min_le_left _ _).trans_lt (by linarith only [hc])
  have hBound₁ : 2 * Real.sqrt (M * ε) ≤ pMin / 4 := by
    have hε₁ : ε ≤ pMin ^ 2 / (64 * M) := (min_le_right _ _).trans (min_le_left _ _)
    have hScaled := (le_div_iff₀ (show 0 < 64 * M by positivity)).mp hε₁
    have hS : Real.sqrt (M * ε) ≤ pMin / 8 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (mul_nonneg hM.le hε.le)]
      nlinarith only [hScaled]
    linarith only [hS]
  have hBound₂ : M * ε / τ ≤ pMin / 4 := by
    have hε₂ : ε ≤ pMin * τ / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have hScaled := (le_div_iff₀ (show 0 < 4 * M by positivity)).mp hε₂
    apply (div_le_iff₀ hτ).mpr
    nlinarith only [hScaled]
  by_contra! hCap
  obtain ⟨D, hD, hDnear⟩ := exists_discreteStrategy_of_lt_capFinite hq0 hq1 hm
    (show c - ε < capFinite q m from (sub_lt_self _ hε).trans_le hCap)
  obtain ⟨μ, hμ, hμRate, hSupport, _⟩ := D.exists_refined_schedule_law_of_rate_le hq0 hq1 hDnear.le
  obtain ⟨S, hS, hCarrier⟩ := hSupport m hD
  let bad := Continuation.overCost A τ
  let G := S.filter (fun J => J ∉ bad)
  let ν := Continuation.retainedLaw μ badᶜ
  let w := ((μ : Measure (Continuation 0)) badᶜ).toReal
  let R := Continuation.flowOfMeasure q (ν : Measure (Continuation 0))
  have hMeas : MeasurableSet bad := Continuation.measurableSet_overCost A τ
  obtain ⟨_, hDev, _⟩ := hControl μ ε τ hμ hε hεsmall hμRate hτ
  have hPos (t : ℕ) (ht : t ∈ Finset.Icc 1 N) : 0 < w * R.outP t := by
    have hDiff : |w * R.outP t - P.outP t| ≤ pMin / 2 :=
      (hDev t).trans (by linarith only [hBound₁, hBound₂])
    have hLower := neg_le_of_abs_le hDiff
    linarith only [hLower, hMinLower t ht, hMin]
  let visited (J : Continuation 0) := (Finset.Icc 1 N).filter (fun t => ∃ k, J.s k = t)
  have hCover : Finset.Icc 1 N ⊆ G.biUnion visited := by
    intro t ht
    by_contra hNo
    have hEmpty (i : ℕ) : (μ : Measure (Continuation 0)) (Continuation.traverses i t ∩ badᶜ) = 0 := by
      apply measure_mono_null _ hCarrier
      rintro J ⟨⟨k, _, hk⟩, hGood⟩ hS₀
      have hG : J ∈ G := Finset.mem_filter.mpr ⟨hS₀, hGood⟩
      have hV : t ∈ visited J := Finset.mem_filter.mpr ⟨ht, ⟨k + 1, hk⟩⟩
      exact hNo (Finset.mem_biUnion.mpr ⟨J, hG, hV⟩)
    have hZero (i : ℕ) : w * R.pi i t = 0 := by
      change w * ((ν : Measure (Continuation 0)) (Continuation.traverses i t)).toReal = 0
      rw [Continuation.retainedLaw_weighted_apply μ hMeas.compl, hEmpty i, ENNReal.toReal_zero]
    have hZeroOut : w * R.outP t = 0 := by
      rw [DAGFlow.outP, Finset.mul_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [← mul_assoc, hZero i, zero_mul])
    exact (hPos t ht).ne' hZeroOut
  have hGne : G.Nonempty := by
    obtain ⟨J, hG, _⟩ := Finset.mem_biUnion.mp (hCover (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
    exact ⟨J, hG⟩
  have hCount (J : Continuation 0) (hG : J ∈ G) : ((visited J).card : ℝ) < (N : ℝ) / (m : ℝ) :=
    J.critical_prefix_card_lt hq0 hq1 V z hSlack hm hN (hSpan N) hSize (Finset.mem_filter.mp hG).2
  have hGcard : G.card ≤ m := (Finset.card_filter_le _ _).trans hS
  have hCard : N ≤ ∑ J ∈ G, (visited J).card := calc
    N = (Finset.Icc 1 N).card := by rw [Nat.card_Icc]; omega
    _ ≤ (G.biUnion visited).card := Finset.card_le_card hCover
    _ ≤ _ := Finset.card_biUnion_le
  have hNle : (N : ℝ) ≤ ∑ J ∈ G, ((visited J).card : ℝ) := by exact_mod_cast hCard
  have hNlt : (N : ℝ) < ∑ J ∈ G, (N : ℝ) / (m : ℝ) :=
    hNle.trans_lt (Finset.sum_lt_sum_of_nonempty hGne hCount)
  rw [Finset.sum_const, nsmul_eq_mul] at hNlt
  have hMpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSumBound : (G.card : ℝ) * ((N : ℝ) / (m : ℝ)) ≤ (N : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hGcard) (div_nonneg (Nat.cast_nonneg N) hMpos.le)).trans_eq ?_
    rw [mul_comm (m : ℝ), div_mul_cancel₀ _ hMpos.ne']
  exact (not_lt_of_ge hSumBound) hNlt

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem4_critical_finite_alphabet_gap
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem4_critical_finite_alphabet_gap depends on disallowed axioms: {extra}"
