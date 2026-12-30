import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryGaussian
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeProjection

/-! The operational probe's linear-estimator bound holds under any finite input prior. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The normalized conditional-mean squared error of the relay probe is at most
(1/(1+t)) under any prior on the transmitted codeword. -/
theorem relayProbe_conditionalMeanError_le_prior [NeZero M] (hn : 0 < n) (S : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let obs (p : Fin M × V n × V n) := ((c.x p.1, c.J S p), c.relayProbe S t p)
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    (1 / (n : ℝ)) *
      (∫ p, nsq (c.Z S p - WithLp.ofLp ((μ[enc ∘ c.Z S | MeasurableSpace.comap obs inferInstance]) p)) ∂μ)
      ≤ 1 / (1 + t) := by
  let μ := priorLaw n π
  let obs (p : Fin M × V n × V n) := ((c.x p.1, c.J S p), c.relayProbe S t p)
  let k := Real.sqrt t / (1 + t)
  let r := Real.sqrt (1 + t)
  let est (p : (V n × Fin K) × V n) :=
    Real.sqrt S • p.1.1 + k • (p.2 - Real.sqrt t • (Real.sqrt S • p.1.1))
  let G (p : V n × V n) := (1 / r) • p.1 + (-Real.sqrt t / r) • p.2
  let R (z : V n) := (1 / (1 + t)) * nsq z
  have hObs : Measurable obs := by
    have hProbe : Measurable (c.relayProbe S t) :=
      ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
        (measurable_snd.comp measurable_snd)
    exact (((measurable_of_finite c.x).comp measurable_fst).prodMk (c.measurable_J S)).prodMk hProbe
  have hEst : Measurable est := by dsimp [est]; fun_prop
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hR : Measurable R := measurable_const.mul measurable_nsq
  have hpos : 0 < 1 + t := by linarith
  have hr2 : r ^ 2 = 1 + t := Real.sq_sqrt hpos.le
  have hunit : (1 / r) ^ 2 + (-Real.sqrt t / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, neg_sq, Real.sq_sqrt ht, hr2]
    field_simp [hpos.ne']
  have hPres : MeasurePreserving (fun p : Fin M × V n × V n => G p.2) μ (gam n 1) :=
    (⟨hG, gam_linear_combination_standard n _ _ hunit⟩ :
      MeasurePreserving G ((gam n 1).prod (gam n 1)) (gam n 1)).comp
        (measurePreserving_snd (μ := π) (ν := (gam n 1).prod (gam n 1)))
  have ha : 1 - k * Real.sqrt t = (1 / r) ^ 2 := by
    have hroot : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
    dsimp [k]
    rw [div_mul_eq_mul_div, hroot, div_pow, one_pow, hr2]
    field_simp [hpos.ne']
    ring
  have hb : -k = (1 / r) * (-Real.sqrt t / r) := by
    rw [div_mul_div_comm, one_mul, ← pow_two, hr2]
    simp [k, neg_div]
  have hErr (p : Fin M × V n × V n) : nsq (c.Z S p - est (obs p)) = R (G p.2) := by
    have hvec : c.Z S p - est (obs p) = (1 / r) • G p.2 := by
      ext i
      simp only [RelayCode.Z, est, obs, relayProbe, G, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        _ = (1 - k * Real.sqrt t) * p.2.1 i + -k * p.2.2 i := by ring
        _ = _ := by rw [ha, hb]; ring
    rw [hvec, nsq_smul, div_pow, one_pow, hr2]
  have hRisk : Integrable (fun p => nsq (c.Z S p - est (obs p))) μ :=
    (hPres.integrable_comp_of_integrable (integrable_nsq_gam_one.const_mul _)).congr
      (ae_of_all _ fun p => (hErr p).symm)
  have hExp : ∫ p, nsq (c.Z S p - est (obs p)) ∂μ = (n : ℝ) / (1 + t) := by
    simp_rw [hErr]
    rw [← integral_map hPres.measurable.aemeasurable hR.aestronglyMeasurable, hPres.map_eq]
    unfold R
    rw [integral_const_mul, integral_nsq_gam_one]
    ring
  have hBdd : BddBelow {e : ℝ | ∃ g : (V n × Fin K) × V n → V n, Measurable g ∧
      Integrable (fun p => nsq (c.Z S p - g (obs p))) μ ∧
      e = ∫ p, nsq (c.Z S p - g (obs p)) ∂μ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact integral_nonneg fun _ => nsq_nonneg _
  have hMin := csInf_le hBdd ⟨est, hEst, hRisk, rfl⟩
  have hBridge := block_sqError_inf_eq_conditionalMean (c.measurable_Z S)
    (c.relay_output_sq_integrable_prior S π) hObs
  rw [hBridge, hExp] at hMin
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (mul_le_mul_of_nonneg_left hMin (by positivity)).trans_eq (by field_simp [hn'.ne'])

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
