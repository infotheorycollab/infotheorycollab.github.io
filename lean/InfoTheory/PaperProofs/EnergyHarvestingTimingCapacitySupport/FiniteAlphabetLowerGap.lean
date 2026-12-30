import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanResults
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleDerandomization
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteAlphabetCapacity
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteCarrierMissingOutput
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.HighRateMeanBound
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalSlotWindow

/-! The subcritical lower bound on the finite-alphabet capacity gap. -/

noncomputable section

open scoped Topology
open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The lower inequality in the finite-alphabet bound of Theorem 4(2).
For `c < a`, every finite alphabet has a strictly positive capacity gap
with the exact exponent `c/(1-c/a)`. -/
theorem theorem4_subcritical_finite_alphabet_lower_gap {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hca : capNats q < aParam q) : ∃ b : ℝ, 0 < b ∧ ∀ m : ℕ, 1 ≤ m →
      b * Real.exp (-capNats q * (m : ℝ) / (1 - capNats q / aParam q)) ≤
        capNats q - capFinite q m := by
  let c := capNats q
  let a := aParam q
  obtain ⟨P, hP, hOpt, hUnique, _, hTail, _, _⟩ := theorem3_optimal_output_tails hq0 hq1
  obtain ⟨⟨hc, _⟩, Q, hQ, hQopt, _, hQfull, _⟩ :=
    proposition2_attainment_of_exists hq0 hq1 ⟨P, hP, hOpt⟩
  have hFull (t : ℕ) (ht : 1 ≤ t) : 0 < P.outP t := (hUnique Q hQ hQopt t) ▸ hQfull t ht
  have ha := aParam_pos hq0 hq1
  obtain ⟨A, C, t₀, hA, _, hAC⟩ := hTail hca
  let B := A / 2
  have hB : 0 < B := half_pos (one_pos.trans_le hA)
  have hErr : Tendsto (fun t : ℕ => C * (t : ℝ) * Real.exp (-(a - c) * (t : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a - c) (sub_pos.mpr hca)
    simpa only [Function.comp_def, Real.rpow_one, mul_zero, mul_assoc] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hErr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let T := max t₀ t₁
  have hTailLower (t : ℕ) (ht : T ≤ t) : B * Real.exp (-c * (t : ℝ)) ≤ P.outP t := by
    have hSmall := ht₁ t ((le_max_right _ _).trans ht)
    calc
      B * Real.exp (-c * (t : ℝ)) = (A * Real.exp (-c * (t : ℝ))) * (1 / 2) := by unfold B; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith only [hSmall])
        (mul_nonneg (zero_le_one.trans hA) (Real.exp_pos _).le)).trans
          (hAC t ((le_max_left _ _).trans ht)).1
  obtain ⟨K, hK, hWindow⟩ := exists_subcritical_slot_window ha hc hca hB T
  obtain ⟨M, hM, hMeanBound⟩ := exists_dagFlow_mean_bound_of_rate hq0 hq1 (half_pos hc)
  let η := (1 - Real.log 2) / 2
  have hη : 0 < η := by
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
    dsimp only [η]
    linarith only [h]
  let b := min (c / 2) (η * B * K / M)
  have hb : 0 < b := lt_min (half_pos hc) (div_pos (mul_pos (mul_pos hη hB) hK) hM)
  refine ⟨b, hb, fun m hm => ?_⟩
  let E := Real.exp (-c * (m : ℝ) / (1 - c / a))
  have hE : 0 < E := Real.exp_pos _
  have hDgap (D : DiscreteStrategy q) (hD : D.SupportLe m) : b * E ≤ c - D.rate := by
    by_cases hRate : c / 2 ≤ D.rate
    · let G := D.refinementFlow hq0 hq1
      have hG := D.refinementFlow_finiteMean hq0 hq1
      have hGmean : G.mean = D.meanT := by
        simp only [G, DAGFlow.mean, DiscreteStrategy.meanT, D.refinementFlow_outP hq0 hq1]
      have hDmean : 0 < D.meanT := by
        rw [← hGmean]
        exact one_pos.trans_le ((G.toDistN hq0 hq1).mean_ge_one hG)
      have hObjD : 0 ≤ D.mutualInfo - D.rate * D.meanT :=
        sub_nonneg.mpr ((le_div_iff₀ hDmean).mp (le_refl D.rate))
      obtain ⟨J, hObjJ, hSuppJ, _⟩ := D.exists_countable_schedule_table hq0 hq1 D.rate hObjD
      let μ := J.scheduleMeasure
      let F := Continuation.flowOfMeasure q μ
      obtain ⟨hμ, hMean, hInfo⟩ := J.scheduleMeasure_functionals hq0 hq1
      have hF : F.FiniteMean := (scheduleLawFiniteMean_iff q μ).mp hμ
      have hFmean : 0 < F.mean := one_pos.trans_le ((F.toDistN hq0 hq1).mean_ge_one hF)
      have hObj : 0 ≤ F.mutualInfo - D.rate * F.mean := by
        change 0 ≤ (Continuation.flowOfMeasure q μ).mutualInfo - D.rate * (Continuation.flowOfMeasure q μ).mean
        rw [← scheduleLawMutualInfo_eq_flow hq0 hq1 μ hμ, ← scheduleLawMean_eq_flow q μ, hMean, hInfo]
        exact hObjJ
      have hRF : D.rate ≤ F.rate := (le_div_iff₀ hFmean).mpr (sub_nonneg.mp hObj)
      have hMF := hMeanBound F hF (hRate.trans hRF)
      obtain ⟨k, N, hk, hCard, hGrid, hExp⟩ := hWindow m
      obtain ⟨S, hS, hCarried⟩ := J.scheduleMeasure_finite_carrier (hSuppJ m hD)
      obtain ⟨t, ht, hOut⟩ := scheduleLaw_exists_small_output_of_finite_carrier hq0 hq1 μ S hCarried
        (hS.trans_lt hCard)
      have ht₀ : T ≤ t := hk.trans (Finset.mem_Ioc.mp ht).1.le
      have htPos : 1 ≤ t := by have := (Finset.mem_Ioc.mp ht).1; omega
      have hTN : B * Real.exp (-c * (N : ℝ)) ≤ P.outP t := by
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le).trans (hTailLower t ht₀)
        have hle : (t : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp ht).2
        exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hc.le)
      rw [scheduleLawOutput_eq_flow, xGrid_eq_exp_aParam hq1] at hOut
      have hHalf : F.outP t ≤ P.outP t / 2 := (hOut.trans hGrid).trans (by linarith only [hTN])
      have hBreg := bregman_half_lower (F.outP_nonneg hq0 hq1 t) (hFull t htPos) hHalf
      have hNonneg (j : ℕ) : 0 ≤ bregman (F.outP j) (P.outP j) := by
        cases j with
        | zero => simp [F.outP_zero, P.outP_zero, bregman]
        | succ j => exact bregman_nonneg (F.outP_nonneg hq0 hq1 _) (hFull _ (by omega))
      have hLoss : bregman (F.outP t) (P.outP t) ≤ -lagrangian q F :=
        (Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_range.mpr (Nat.lt_succ_self t))).trans
          ((variational_bregman_bound hq0 hq1 P F hP hF hOpt).2 (t + 1))
      have hGap : 0 ≤ c - D.rate := sub_nonneg.mpr (D.rate_le_flowCapacity hq0 hq1)
      have hLossUpper : -lagrangian q F ≤ (c - D.rate) * M := by
        refine (show -lagrangian q F ≤ (c - D.rate) * F.mean from ?_).trans
          (mul_le_mul_of_nonneg_left hMF hGap)
        unfold lagrangian
        change -(F.mutualInfo - c * F.mean) ≤ (c - D.rate) * F.mean
        linarith only [hObj]
      have hScaled : η * B * K * E ≤ (c - D.rate) * M := by
        calc
          _ = η * (B * (K * E)) := by ring
          _ ≤ η * (B * Real.exp (-c * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hB.le) hη.le
          _ ≤ η * P.outP t := mul_le_mul_of_nonneg_left hTN hη.le
          _ ≤ _ := hBreg.trans (hLoss.trans hLossUpper)
      have hCoeff : (η * B * K / M) * E ≤ c - D.rate := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM]
        exact hScaled
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hE.le).trans hCoeff
    · have hw : 0 < 1 - c / a := sub_pos.mpr ((div_lt_one ha).mpr hca)
      have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _)) hw.le)
      exact (mul_le_of_le_one_right hb.le hE1).trans ((min_le_left _ _).trans (by linarith only [hRate]))
  change b * E ≤ c - capFinite q m
  by_contra! h
  obtain ⟨D, hD, hR⟩ := exists_discreteStrategy_of_lt_capFinite hq0 hq1 hm
    (show c - b * E < capFinite q m by linarith only [h])
  linarith only [hDgap D hD, hR]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem4_subcritical_finite_alphabet_lower_gap
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem4_subcritical_finite_alphabet_lower_gap depends on disallowed axioms: {extra}"
