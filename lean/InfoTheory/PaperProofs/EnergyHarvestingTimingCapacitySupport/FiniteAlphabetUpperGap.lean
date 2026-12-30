import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalFinitePhase
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensorPhysicalObjective
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteAlphabetCapacity
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalTailBudget

/-! The subcritical upper bound on the finite-alphabet capacity gap. -/

noncomputable section

open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The upper inequality in Theorem 4(2), with a causal alphabet of at most
`m` letters and the exact achievable exponent `c`. -/
theorem theorem4_subcritical_finite_alphabet_upper_gap {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hca : capNats q < aParam q) : ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 1 ≤ m →
      capNats q - capFinite q m ≤ B * Real.exp (-capNats q * (m : ℝ)) := by
  let c := capNats q
  obtain ⟨P, hP, hOpt, hUnique, _, hTail, _, _⟩ := theorem3_optimal_output_tails hq0 hq1
  obtain ⟨⟨hc, _⟩, _⟩ := proposition2_attainment_of_exists hq0 hq1 ⟨P, hP, hOpt⟩
  obtain ⟨p, hp, hfin, hμ, hνOpt, _⟩ := capacity_earliestFirst_phaseLaw_attains hq0 hq1
  let F := efFlow hq0 hq1 p hp
  let μ := phaseScheduleLaw F (efFlow_bCum_tendsto_atTop hq0 hq1 p hp)
  let L := Continuation.toMeasurableCausalLaw q μ hμ
  let G := Continuation.flowOfMeasure q (μ : Measure (Continuation 0))
  have hG : G.FiniteMean := (scheduleLawFiniteMean_iff q (μ : Measure (Continuation 0))).mp hμ
  have hGopt : lagrangian q G = 0 := by
    simpa only [causalScheduleObjective, lagrangian, causalTimingCapacity_eq_capNats hq0 hq1,
      scheduleLawMutualInfo_eq_flow hq0 hq1 _ hμ, scheduleLawMean_eq_flow, G] using hνOpt
  let R := L.outputDist hq0 hq1
  have hOut (t : ℕ) : R.p t = P.outP t := by
    refine Eq.trans ?_ ((scheduleLawOutput_eq_flow q (μ : Measure (Continuation 0)) t).trans
      (hUnique G hG hGopt t))
    change L.output t = scheduleLawOutput q (μ : Measure (Continuation 0)) t
    unfold MeasurableCausalLaw.output scheduleLawOutput
    apply integral_congr_ae
    exact Eventually.of_forall (fun C => by
      change (∑' g : ℕ, if (if g = 0 then 0 else C.firstAttempt g) = t then geomPMF q g else 0) = _
      apply tsum_congr
      intro g
      by_cases hg : g = 0 <;> simp [hg, geomPMF])
  have hGmean : 0 < G.mean := one_pos.trans_le ((G.toDistN hq0 hq1).mean_ge_one hG)
  have hμRate : scheduleLawRate q (μ : Measure (Continuation 0)) = c := by
    rw [scheduleLawRate_eq_flow hq0 hq1 _ hμ]
    exact (div_eq_iff hGmean.ne').mpr (sub_eq_zero.mp hGopt)
  have hLrate : L.mutualInfo / L.mean = c :=
    (Continuation.toMeasurableCausalLaw_rate q μ hμ).trans hμRate
  have hLmean : 0 < L.mean := one_pos.trans_le (R.mean_ge_one L.finiteMean)
  have hObj : L.mutualInfo - c * L.mean = 0 := sub_eq_zero.mpr ((div_eq_iff hLmean.ne').mp hLrate)
  obtain ⟨A, _, t₀, hA, _, hTailBound⟩ := hTail hca
  obtain ⟨K, hK, hClip⟩ := exists_subcritical_clipping_budget hq0 hq1 hc hca
  let β := Real.exp (-c)
  let J := A / (1 - β)
  let z := -Real.log (1 - β)
  have hβ : 0 < β := Real.exp_pos _
  have hβ1 : β < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hJ : 0 < J := div_pos (one_pos.trans_le hA) (sub_pos.mpr hβ1)
  have hz : 0 < z := neg_pos.mpr (Real.log_neg (sub_pos.mpr hβ1) (by linarith only [hβ]))
  let C := J * z + K
  let B := max C (c * Real.exp (c * (t₀ : ℝ)))
  have hC : 0 < C := add_pos (mul_pos hJ hz) hK
  refine ⟨B, hC.trans_le (le_max_left _ _), fun m hm => ?_⟩
  by_cases hLarge : t₀ ≤ m
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let T := (L.censorTiming (N + 1)).physicalLaw (by omega) hq0 hq1
    obtain ⟨D, hD, hRate⟩ := exists_finite_censored_phase_strategy hq0 hq1 p hp hfin N
    have hRate' : D.rate = T.mutualInfo / T.mean := hRate
    have hFeasible : R.Feasible q := by
      intro n
      simpa only [DistN.surv, hOut, DAGFlow.toDistN] using P.output_feasible hq0 hq1 hP n
    have hSurv0 : 0 < R.surv N := (xGrid_pos hq1 N).trans_le (hFeasible N)
    have hSurv : R.surv N ≤ J * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) := by
      apply R.surv_le_of_geometric_upper hc (zero_le_one.trans hA) N
      intro t ht
      rw [hOut]
      exact (hTailBound t (hLarge.trans (Nat.succ_le_of_lt ht))).2.le
    let ε := xGrid q (N + 1)
    have hLoss := L.censorTiming_physical_objective_loss hq0 hq1 N hc hSurv0
    change (L.mutualInfo - c * L.mean) - (T.mutualInfo - c * T.mean) ≤
      -R.surv N * Real.log (1 - β) + ε * (1 - Real.log ε + Real.log (1 / q)) + c * (ε / q) at hLoss
    rw [hObj, zero_sub, show -R.surv N * Real.log (1 - β) = R.surv N * z by unfold z; ring] at hLoss
    have hClipN : ε * (1 - Real.log ε + Real.log (1 / q)) + c * (ε / q) ≤
        K * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) := hClip (N + 1)
    have hSz := mul_le_mul_of_nonneg_right hSurv hz.le
    have hBudget : c * T.mean - T.mutualInfo ≤ C * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [C]
      linarith only [hLoss, hSz, hClipN]
    have hMean : 1 ≤ T.mean := (T.outputDist hq0 hq1).mean_ge_one T.finiteMean
    have hGap : 0 ≤ c - D.rate := sub_nonneg.mpr (D.rate_le_flowCapacity hq0 hq1)
    have hId : (c - D.rate) * T.mean = c * T.mean - T.mutualInfo := by
      rw [hRate', sub_mul, div_mul_cancel₀ _ (one_pos.trans_le hMean).ne']
    calc
      c - capFinite q (N + 1) ≤ c - D.rate :=
        sub_le_sub_left (D.rate_le_capFinite hq0 hq1 hD) _
      _ ≤ (c - D.rate) * T.mean := le_mul_of_one_le_right hGap hMean
      _ ≤ C * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) := by rwa [hId]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hExp : 1 ≤ Real.exp (c * (t₀ : ℝ)) * Real.exp (-c * (m : ℝ)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hle : (m : ℝ) ≤ (t₀ : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith only [mul_le_mul_of_nonneg_left hle hc.le]
    calc
      c - capFinite q m ≤ c := sub_le_self _ (capFinite_bounds hq0 hq1 hm).1
      _ ≤ c * Real.exp (c * (t₀ : ℝ)) * Real.exp (-c * (m : ℝ)) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right hc.le hExp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem4_subcritical_finite_alphabet_upper_gap
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem4_subcritical_finite_alphabet_upper_gap depends on disallowed axioms: {extra}"
