import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.AtomBoundCutoff
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanResults
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalRateRefinement
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RetainedScheduleAtom
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RetainedSelectionControl
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RetainedTailRatio
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RetainedVisitBudget
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalTailBudget
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalTailEnvelope

/-! The subcritical logarithmic atom bound for actual discrete causal
strategies, with arbitrary causal waits and a finite mean. -/

noncomputable section

open Classical Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem eventually_exp_le_rpow_neg {d s : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-d * (n : ℝ)) ≤ (n : ℝ) ^ (-s) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s d hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_neg hn0.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hn0 s)).mpr
  exact (by simpa only [Function.comp_apply, mul_comm] using hn.le)

/-- Equation (33): for every exponent below the stated threshold, the
largest atom of every sufficiently near-optimal discrete auxiliary decays
at the printed logarithmic rate. -/
theorem theorem4_subcritical_max_atom {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hca : capNats q < aParam q) (hs : 0 < s) (hsStar : s < sStar q) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ (ε : ℝ) (D : DiscreteStrategy q),
      0 < ε → ε < ε₀ → capNats q - ε ≤ D.rate →
      D.maxAtom ≤ C * (Real.log (1 / ε)) ^ (-s) := by
  let c := capNats q
  let a := aParam q
  let β := Real.exp (-c)
  obtain ⟨P, hP, hOpt, hUnique, hFull, _, _, _, _, _, _, hSlack, hSum, _, _, _, _, hCross⟩ :=
    lemma1_optimal_bellman_potential hq0 hq1
  obtain ⟨⟨hc, _⟩, _⟩ := proposition2_attainment_of_exists hq0 hq1 ⟨P, hP, hOpt⟩
  have ha : 0 < a := aParam_pos hq0 hq1
  let z := zPotential c P.outP
  let V := bellmanV q z
  let A := edgeSlack q V z
  obtain ⟨M, hM, hControl⟩ := exists_near_optimal_retained_control hq0 hq1 P hP hOpt hFull V hSlack hSum
  obtain ⟨k, lam, hk₀, hk₁, hlam, hlam₁, hθ⟩ := exists_k0_lambda hq0 hq1 hc hca hs hsStar
  have hβ : 0 < β := Real.exp_pos _
  have hβ₁ : β < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hβr : 1 - q < β := by
    have hh : Real.log (1 - q) < -c := by
      change c < -Real.log (1 - q) at hca
      linarith only [hca]
    exact (Real.exp_log (sub_pos.mpr hq1)).symm.trans_lt (Real.exp_lt_exp.mpr hh)
  have hk : 0 < k := (div_pos (sub_pos.mpr hβ₁) hβ).trans hk₀
  have hPow (t : ℕ) : Real.exp (-c * (t : ℝ)) = β ^ t := by rw [mul_comm (-c), Real.exp_nat_mul]
  obtain ⟨Q, hQ, hQopt, _, _, hTail, _, _⟩ := theorem3_optimal_output_tails hq0 hq1
  obtain ⟨A₀, C₀, t₀, hA₀, _, hOut⟩ := hTail hca
  have hTailP (t : ℕ) (ht : t₀ ≤ t) : A₀ * Real.exp (-c * (t : ℝ)) *
      (1 - C₀ * (t : ℝ) * Real.exp (-(a - c) * (t : ℝ))) ≤ P.outP t ∧
      P.outP t ≤ A₀ * Real.exp (-c * (t : ℝ)) := by
    rw [← hUnique Q hQ hQopt t]
    exact ⟨(hOut t ht).1, (hOut t ht).2.le⟩
  let p := P.toDistN hq0 hq1
  have hA₀p : 0 < A₀ := one_pos.trans_le hA₀
  obtain ⟨T₀, hT₀, hAT, j₀, hEnvelope⟩ :=
    exists_subcritical_tail_envelope hc hca hk₀ p hA₀p t₀ hTailP
  let f := a * q ^ 2 / (4 * (1 + rParam q))
  have hDen : 0 < 4 * (1 + rParam q) := by unfold rParam; linarith only [hq1]
  have hf : 0 < f := div_pos (mul_pos ha (pow_pos hq0 2)) hDen
  let K₁ := M / f
  let U := 2 * Real.sqrt M + K₁
  have hK₁ : 0 < K₁ := div_pos hM hf
  have hU : 0 < U := add_pos_of_nonneg_of_pos (by positivity) hK₁
  obtain ⟨j₁, c₃, C₂, hc₃, hC₂, hRatio⟩ :=
    exists_retained_ratio_caps hq1 hβr hk hA₀p hT₀ hU.le hAT p.p p.surv j₀ hEnvelope
  obtain ⟨B, hB, hVisit⟩ := Continuation.exists_retainedLaw_visit_bound hq0 hq1 hc hca hs hk hk₁
    hlam hlam₁ hθ hc₃ hC₂ j₁ A hCross
  have hRatePos : 0 < c - a * lam := by
    have h := (lt_div_iff₀ ha).mp hlam₁
    exact sub_pos.mpr (by simpa only [mul_comm lam a] using h)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((eventually_exp_le_rpow_neg (s := s) ha).and
    (eventually_exp_le_rpow_neg (s := s) hRatePos))
  let L₀ := max t₀ (max J 1)
  let ε₀ := min (c / 2) (Real.exp (-4 * a * ((L₀ : ℕ) : ℝ)))
  have hε₀ : 0 < ε₀ := lt_min (half_pos hc) (Real.exp_pos _)
  let K₀ := A₀ / (1 - β)
  let K₂ := K₀ + U
  have hK₀ : 0 < K₀ := div_pos hA₀p (sub_pos.mpr hβ₁)
  have hK₂ : 0 < K₂ := add_pos hK₀ hU
  let K := K₁ + B * lam ^ (-s) + K₂
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (add_nonneg hK₁.le (mul_nonneg hB0 (Real.rpow_nonneg hlam.le _))) hK₂
  let C := K * (4 * a) ^ s
  have hC : 0 < C := mul_pos hK (Real.rpow_pos_of_pos (by positivity) s)
  refine ⟨C, ε₀, hC, hε₀, fun ε D hε hεsmall hD => ?_⟩
  have hSmall : ε < c / 2 := hεsmall.trans_le (min_le_left _ _)
  have hεexp : ε < Real.exp (-4 * a * (L₀ : ℝ)) := hεsmall.trans_le (min_le_right _ _)
  have hL₀ : 1 ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hεone : ε < Real.exp (-4 * a) := hεexp.trans_le (Real.exp_le_exp.mpr (by
    have h := mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hL₀) (show -4 * a ≤ 0 by linarith only [ha])
    simpa only [Nat.cast_one, mul_one] using h))
  obtain ⟨N, hN, hNlow, _, _, hRoot⟩ := exists_atom_bound_cutoff ha hε hεone
  have hN₀ : L₀ ≤ N := by
    have hLog := Real.log_lt_log hε hεexp
    rw [Real.log_exp] at hLog
    have hL : (L₀ : ℝ) ≤ Real.log (1 / ε) / (4 * a) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * a)).mpr
      rw [one_div, Real.log_inv]
      linarith only [hLog]
    exact Nat.cast_le.mp (hL.trans hNlow)
  have hNtop : t₀ ≤ N := (le_max_left _ _).trans hN₀
  have hNdecay : J ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN₀
  let τ := tauMargin q N
  have hτEq : τ = f * xGrid q N := by unfold τ tauMargin f; ring
  have hτ : 0 < τ := by rw [hτEq]; exact mul_pos hf (xGrid_pos hq1 N)
  have hRootX : Real.sqrt ε ≤ xGrid q N := by rwa [xGrid_eq_exp_aParam hq1]
  have hεover : ε / xGrid q N ≤ Real.sqrt ε := by
    apply (div_le_iff₀ (xGrid_pos hq1 N)).mpr
    calc
      ε = Real.sqrt ε * Real.sqrt ε := by rw [← pow_two, Real.sq_sqrt hε.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hRootX (Real.sqrt_nonneg ε)
  have hBadErr : M * ε / τ ≤ K₁ * Real.sqrt ε := by
    rw [hτEq, show M * ε / (f * xGrid q N) = K₁ * (ε / xGrid q N) by
      unfold K₁
      field_simp [(xGrid_pos hq1 N).ne', hf.ne'] <;> ring]
    exact mul_le_mul_of_nonneg_left hεover hK₁.le
  have hBudget : 2 * Real.sqrt (M * ε) + M * ε / τ ≤ U * Real.sqrt ε := by
    rw [Real.sqrt_mul hM.le]
    unfold U
    linarith only [hBadErr]
  obtain ⟨μ, hμ, hμrate, _, hAtom⟩ := D.exists_refined_schedule_law_of_rate_le hq0 hq1 hD
  let bad := Continuation.overCost A τ
  let w := ((μ : Measure (Continuation 0)) badᶜ).toReal
  let R := Continuation.flowOfMeasure q (Continuation.retainedLaw μ badᶜ : Measure (Continuation 0))
  let pR := R.toDistN hq0 hq1
  obtain ⟨hBad, hDev, hDevTail⟩ := hControl μ ε τ hμ hε hSmall hμrate hτ
  have hNoise (j : ℕ) (hj : j ≤ N) : U * Real.sqrt ε ≤ U * xGrid q j :=
    mul_le_mul_of_nonneg_left (hRootX.trans ((xGrid_strictAnti hq0 hq1).antitone hj)) hU.le
  have hRho (j : ℕ) : w * R.rho j ≤ 1 := by
    have hw : w ≤ 1 := by
      change ((μ : Measure (Continuation 0)) badᶜ).toReal ≤ 1
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (μ : Measure (Continuation 0))))
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg (R.rho_le_one j)).trans hw
  have hVisits : ∀ j : ℕ, 1 ≤ j → j ≤ N → w * R.rho j ≤ B * (j : ℝ) ^ (-s) := by
    apply hVisit μ N τ le_rfl
    intro j hj hNj
    have hp := (hDev j).trans (hBudget.trans (hNoise j hNj))
    have ht := (hDevTail j).trans (hBudget.trans (hNoise j hNj))
    simpa only [← hPow] using hRatio j hj (w * R.outP j) (w * pR.surv j) (w * R.rho j)
      (hRho j) hp ht
  have hSurvStar := p.surv_le_of_geometric_upper hc hA₀p.le N
    (fun t ht => (hTailP t (hNtop.trans ht.le)).2)
  have hSurv : w * pR.surv N ≤ K₂ * Real.exp (-c * (N : ℝ)) := by
    have hNtail : K₀ * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) ≤ K₀ * Real.exp (-c * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Nat.cast_le.mpr (Nat.le_succ N)) (neg_nonpos.mpr hc.le))) hK₀.le
    have hx : xGrid q N ≤ Real.exp (-c * (N : ℝ)) := by
      rw [xGrid_eq_exp_aParam hq1]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hca.le (Nat.cast_nonneg N)])
    have hErr := (hDevTail N).trans (hBudget.trans ((hNoise N le_rfl).trans
      (mul_le_mul_of_nonneg_left hx hU.le)))
    have hSide := (le_abs_self (w * pR.surv N - p.surv N)).trans hErr
    change p.surv N ≤ K₀ * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) at hSurvStar
    unfold K₂
    linarith only [hSurvStar, hSide, hNtail]
  have hBad' : ((μ : Measure (Continuation 0)) bad).toReal ≤ K₁ * Real.exp (-a * (N : ℝ)) :=
    (hBad.trans hBadErr).trans (mul_le_mul_of_nonneg_left hRoot hK₁.le)
  have hBound := schedule_atom_bound_of_retained_visits hq0 hq1 μ A τ hN hs hlam
    hB0 hK₁.le hK₂.le (hJ N hNdecay).1 (hJ N hNdecay).2 hBad' hVisits hSurv
  letI : Nonempty (Continuation 0) := ⟨Continuation.unitStep 0⟩
  have hAtomN : D.maxAtom ≤ K * (N : ℝ) ^ (-s) := hAtom.trans (ciSup_le hBound)
  have hLogPos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr
    (hεone.trans (Real.exp_lt_one_iff.mpr (by linarith only [ha]))))
  have hDen0 : 0 < 4 * a := by positivity
  have hScale := Real.rpow_le_rpow_of_nonpos (div_pos hLogPos hDen0) hNlow (neg_nonpos.mpr hs.le)
  refine hAtomN.trans ((mul_le_mul_of_nonneg_left hScale hK.le).trans_eq ?_)
  rw [Real.div_rpow hLogPos.le hDen0.le, Real.rpow_neg hDen0.le, div_inv_eq_mul]
  unfold C
  ring

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem4_subcritical_max_atom
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem4_subcritical_max_atom depends on disallowed axioms: {extra}"
