import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistory
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Model

/-! The law of a Gaussian probe history is tilted by its normalized statistic. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem shifted_standard_gaussian_withDensity {n : ℕ} (a : V n) :
    (gam n 1).map (fun z => a + z) =
      (gam n 1).withDensity fun z => ENNReal.ofReal (gd 1 (z - a) / gd 1 z) := by
  let f (z : V n) := gd 1 (z - a)
  have hf : Measurable f := (measurable_gd 1).comp (measurable_id.sub measurable_const)
  have hT : Measurable (fun z : V n => a + z) := measurable_const.add measurable_id
  have hVol :
      (gam n 1).map (fun z => a + z) = volume.withDensity (fun z => ENNReal.ofReal (f z)) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF hT, lintegral_gam_shift_one a hF,
      lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hF]
    exact lintegral_congr fun z => mul_comm (F z) (ENNReal.ofReal (f z))
  exact withDensity_eq_gam_withDensity hf (fun z => (gd_pos zero_lt_one (z - a)).le) hVol

/-- Relative to independent standard Gaussian observations, the full history law has
the likelihood ratio of a single Gaussian observation of the normalized statistic. -/
theorem relayProbeHistory_map_eq_withDensity {n j : ℕ} (hj : 0 < j) (u : ℝ) (z : V n) :
    let P := Measure.pi fun _ : Fin j => gam n 1
    let T := relayProbeHistoryStatistic (n := n) (j := j)
    P.map (fun a i => u • z + a i) =
      P.withDensity fun a => ENNReal.ofReal
        (gd 1 (T a - (Real.sqrt (j : ℝ) * u) • z) / gd 1 (T a)) := by
  let ν := gam n 1
  let P := Measure.pi fun _ : Fin j => ν
  let T := relayProbeHistoryStatistic (n := n) (j := j)
  let shift (a : V n) := u • z + a
  let d (a : V n) := ENNReal.ofReal (gd 1 (a - u • z) / gd 1 a)
  have hShiftMeas : Measurable shift := measurable_const.add measurable_id
  have hd : Measurable d :=
    (((measurable_gd 1).comp (measurable_id.sub measurable_const)).div (measurable_gd 1)).ennreal_ofReal
  have hShift : ν.map shift = ν.withDensity d := shifted_standard_gaussian_withDensity (u • z)
  have hProb : IsProbabilityMeasure (ν.map shift) :=
    (Measure.isProbabilityMeasure_map_iff hShiftMeas.aemeasurable).2 inferInstance
  have hProbD : IsProbabilityMeasure (ν.withDensity d) := hShift ▸ hProb
  have : ∀ _ : Fin j, SigmaFinite (ν.map shift) := fun _ => inferInstance
  have : ∀ _ : Fin j, SigmaFinite (ν.withDensity d) := fun _ => inferInstance
  have hMap : P.map (fun a i => shift (a i)) = Measure.pi (fun _ : Fin j => ν.map shift) :=
    Measure.pi_map_pi (fun _ => hShiftMeas.aemeasurable)
  have hProd : Measure.pi (fun _ : Fin j => ν.withDensity d) =
      P.withDensity (fun a => ∏ i : Fin j, d (a i)) :=
    InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading.pi_withDensity (fun _ => hd)
  change P.map (fun a i => shift (a i)) = _
  rw [hMap, hShift, hProd]
  apply congrArg (fun g : (Fin j → V n) → ℝ≥0∞ => P.withDensity g)
  funext a
  change (∏ i, ENNReal.ofReal (gd 1 (a i - u • z) / gd 1 (a i))) =
    ENNReal.ofReal (gd 1 (T a - (Real.sqrt (j : ℝ) * u) • z) / gd 1 (T a))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    div_nonneg (gd_pos zero_lt_one _).le (gd_pos zero_lt_one (a i)).le), Finset.prod_div_distrib]
  congr 1
  have hPos : 0 < ∏ i, gd 1 (a i) := Finset.prod_pos fun _ _ => gd_pos zero_lt_one _
  apply (div_eq_div_iff hPos.ne' (gd_pos zero_lt_one (T a)).ne').2
  rw [mul_comm (gd 1 (T a - (Real.sqrt (j : ℝ) * u) • z))]
  exact relayProbeHistory_likelihood_factor hj a u z

/-- The normalized statistic of a shifted noise history has the corresponding single
Gaussian observation law. For unit noise and shift coefficient `u`, the statistic's
shift coefficient is `sqrt j * u`. -/
theorem relayProbeHistoryStatistic_observationLaw {n j : ℕ} (hj : 0 < j) (u : ℝ) (z : V n) :
    let P := Measure.pi fun _ : Fin j => gam n 1
    P.map (fun a => relayProbeHistoryStatistic (fun i => u • z + a i)) =
      (gam n 1).map (fun g => (Real.sqrt (j : ℝ) * u) • z + g) := by
  let P := Measure.pi fun _ : Fin j => gam n 1
  let r := Real.sqrt (j : ℝ)
  let T := relayProbeHistoryStatistic (n := n) (j := j)
  let shift (g : V n) := (r * u) • z + g
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)
  have hr2 : r ^ 2 = (j : ℝ) := Real.sq_sqrt (Nat.cast_nonneg j)
  have hStat (a : Fin j → V n) : T (fun i => u • z + a i) = shift (T a) := by
    have hCoeff : (1 / r) * (j : ℝ) * u = r * u := by
      rw [mul_assoc]
      field_simp [hr.ne']
      rw [← hr2]
    change (1 / r) • (∑ i, (u • z + a i)) = (r * u) • z + ((1 / r) • ∑ i, a i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, smul_smul, hCoeff]
  have hShift : Measurable shift := measurable_const.add measurable_id
  have hT : Measurable T := measurable_relayProbeHistoryStatistic
  change P.map (fun a => T (fun i => u • z + a i)) = (gam n 1).map shift
  rw [show (fun a : Fin j → V n => T (fun i => u • z + a i)) = shift ∘ T from funext hStat,
    ← Measure.map_map hShift hT, relayProbeHistoryStatistic_gaussian n hj]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
