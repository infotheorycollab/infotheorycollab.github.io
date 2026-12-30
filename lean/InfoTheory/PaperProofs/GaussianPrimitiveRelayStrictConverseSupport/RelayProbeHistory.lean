import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryGaussian

/-! The sufficient statistic for a history of equally weighted Gaussian probes. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The Gaussian probe statistic is the sum divided by the square root of the
number of observations. -/
noncomputable def relayProbeHistoryStatistic {n j : ℕ} (a : Fin j → V n) : V n :=
  (1 / Real.sqrt (j : ℝ)) • ∑ i, a i

private theorem dot_finset_sum_left {n : ℕ} {I : Type*} (s : Finset I) (a : I → V n) (z : V n) :
    dot (∑ i ∈ s, a i) z = ∑ i ∈ s, dot (a i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dot_add_left, ih]

/-- The log likelihood ratio of the whole Gaussian probe history against zero input
equals the same ratio evaluated at the single normalized statistic. -/
theorem relayProbeHistory_logLikelihood {n j : ℕ} (hj : 0 < j) (a : Fin j → V n)
    (u : ℝ) (z : V n) :
    let T := relayProbeHistoryStatistic a
    (∑ i, (Real.log (gd 1 (a i - u • z)) - Real.log (gd 1 (a i)))) =
      Real.log (gd 1 (T - (Real.sqrt (j : ℝ) * u) • z)) - Real.log (gd 1 T) := by
  have hLog (b : V n) (v : ℝ) :
      Real.log (gd 1 (b - v • z)) - Real.log (gd 1 b) =
        v * dot b z - v ^ 2 / 2 * nsq z := by
    rw [log_gd_one, log_gd_one, nsq_sub, dot_smul_right, nsq_smul]
    ring
  let r := Real.sqrt (j : ℝ)
  let T := relayProbeHistoryStatistic a
  change (∑ i, (Real.log (gd 1 (a i - u • z)) - Real.log (gd 1 (a i)))) =
    Real.log (gd 1 (T - (r * u) • z)) - Real.log (gd 1 T)
  have hjR : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hR : 0 < r := Real.sqrt_pos.mpr hjR
  have hr2 : r ^ 2 = (j : ℝ) := Real.sq_sqrt hjR.le
  have hCoeff : r * u * (1 / r) = u := by field_simp [hR.ne']
  simp_rw [hLog]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← dot_finset_sum_left]
  change u * dot (∑ i, a i) z - (j : ℝ) * (u ^ 2 / 2 * nsq z) =
    r * u * dot ((1 / r) • ∑ i, a i) z - (r * u) ^ 2 / 2 * nsq z
  rw [dot_smul_left, ← mul_assoc (r * u) (1 / r), hCoeff, mul_pow, hr2]
  ring

/-- The history likelihood factors through the normalized Gaussian probe statistic.
The other factor is independent of the input `z`. -/
theorem relayProbeHistory_likelihood_factor {n j : ℕ} (hj : 0 < j) (a : Fin j → V n)
    (u : ℝ) (z : V n) :
    let T := relayProbeHistoryStatistic a
    (∏ i, gd 1 (a i - u • z)) * gd 1 T =
      (∏ i, gd 1 (a i)) * gd 1 (T - (Real.sqrt (j : ℝ) * u) • z) := by
  let T := relayProbeHistoryStatistic a
  let r := Real.sqrt (j : ℝ)
  let F i := gd 1 (a i - u • z)
  let G i := gd 1 (a i)
  have hF : 0 < ∏ i, F i := Finset.prod_pos fun _ _ => gd_pos zero_lt_one _
  have hG : 0 < ∏ i, G i := Finset.prod_pos fun _ _ => gd_pos zero_lt_one _
  have hT : 0 < gd 1 T := gd_pos zero_lt_one _
  have hTZ : 0 < gd 1 (T - (r * u) • z) := gd_pos zero_lt_one _
  have hLog : Real.log ((∏ i, F i) * gd 1 T) =
      Real.log ((∏ i, G i) * gd 1 (T - (r * u) • z)) := by
    rw [Real.log_mul hF.ne' hT.ne', Real.log_mul hG.ne' hTZ.ne',
      Real.log_prod (fun i _ => (gd_pos zero_lt_one (a i - u • z)).ne'),
      Real.log_prod (fun i _ => (gd_pos zero_lt_one (a i)).ne')]
    have h := relayProbeHistory_logLikelihood hj a u z
    change (∑ i, (Real.log (F i) - Real.log (G i))) =
      Real.log (gd 1 (T - (r * u) • z)) - Real.log (gd 1 T) at h
    rw [Finset.sum_sub_distrib] at h
    linarith
  exact Real.strictMonoOn_log.injOn (mul_pos hF hT) (mul_pos hG hTZ) hLog

theorem measurable_relayProbeHistoryStatistic {n j : ℕ} :
    Measurable (relayProbeHistoryStatistic : (Fin j → V n) → V n) := by
  unfold relayProbeHistoryStatistic
  fun_prop

/-- The normalized sum of any positive number of independent standard Gaussian probe
noises is standard Gaussian in the relay's vector space. -/
theorem relayProbeHistoryStatistic_gaussian (n : ℕ) {j : ℕ} (hj : 0 < j) :
    (Measure.pi fun _ : Fin j => gam n 1).map relayProbeHistoryStatistic = gam n 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain rfl | hjPositive := Nat.eq_zero_or_pos j
    · have hStat : (relayProbeHistoryStatistic : (Fin 1 → V n) → V n) = fun a => a 0 := by
        funext a
        simp [relayProbeHistoryStatistic]
      rw [hStat]
      exact (measurePreserving_eval (fun _ : Fin 1 => gam n 1) 0).map_eq
    · let ν := gam n 1
      let π := Measure.pi fun _ : Fin j => ν
      let π' := Measure.pi fun _ : Fin (j + 1) => ν
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0
      let A (p : V n × (Fin j → V n)) := (p.1, relayProbeHistoryStatistic p.2)
      let r := Real.sqrt ((j + 1 : ℕ) : ℝ)
      let s := Real.sqrt (j : ℝ)
      let B (p : V n × V n) := (1 / r) • p.1 + (s / r) • p.2
      have hE : π'.map e = ν.prod π :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => ν) 0).map_eq
      have hA : Measurable A :=
        measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd)
      have hB : Measurable B :=
        (((measurable_const (a := 1 / r)).smul measurable_fst).add
          ((measurable_const (a := s / r)).smul measurable_snd))
      have hMap : (ν.prod π).map A = ν.prod ν := by
        change (ν.prod π).map (Prod.map id relayProbeHistoryStatistic) = _
        rw [← Measure.map_prod_map _ _ measurable_id measurable_relayProbeHistoryStatistic, Measure.map_id]
        rw [show π.map relayProbeHistoryStatistic = ν from ih hjPositive]
      have hjR : 0 < (j : ℝ) := Nat.cast_pos.mpr hjPositive
      have hR : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hS : 0 < s := Real.sqrt_pos.mpr hjR
      have hr2 : r ^ 2 = (j : ℝ) + 1 := by dsimp [r]; rw [Real.sq_sqrt (by positivity)]; norm_num
      have hs2 : s ^ 2 = (j : ℝ) := Real.sq_sqrt hjR.le
      have hUnit : (1 / r) ^ 2 + (s / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, one_pow, hs2, hr2]
        field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]
        ring
      have hStat : (relayProbeHistoryStatistic : (Fin (j + 1) → V n) → V n) = B ∘ A ∘ e := by
        funext q
        have hParts : e q = (q 0, fun i => q i.succ) := by
          simp [e, MeasurableEquiv.piFinSuccAbove]
          rfl
        simp only [Function.comp_apply, hParts, B, A, relayProbeHistoryStatistic,
          Fin.sum_univ_succ]
        rw [smul_add, smul_smul, show s / r * (1 / s) = 1 / r by field_simp [hS.ne', hR.ne']]
      change π'.map relayProbeHistoryStatistic = ν
      rw [hStat, ← Measure.map_map hB (hA.comp e.measurable), ← Measure.map_map hA e.measurable,
        hE, hMap]
      exact gam_linear_combination_standard n _ _ hUnit

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
