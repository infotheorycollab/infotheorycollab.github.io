import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalProjectionData

/-! Affine estimation with the centered second moment of a probe input. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- An input with centered second moment `n*d` has squared error at most
`n*d/(1+d*t)` under the matching affine estimator. -/
theorem awgnMMSE_le_affine {n : ℕ} {μ : Measure (V n)} [IsProbabilityMeasure μ]
    {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (a : V n)
    (hInt : Integrable (fun z => nsq (z - a)) μ)
    (hPower : (∫ z, nsq (z - a) ∂μ) = (n : ℝ) * d) :
    awgnMMSE μ t ≤ (n : ℝ) * d / (1 + d * t) := by
  let c := d * Real.sqrt t / (1 + d * t)
  let γ := gam n 1
  let ζ := μ.prod γ
  let T (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  let est (w : V n) := a + c • (w - Real.sqrt t • a)
  let g (p : V n × V n) := nsq (p.1 - est p.2)
  let B (p : V n × V n) := (1 - c * Real.sqrt t) • (p.1 - a)
  let G (p : V n × V n) := c • p.2
  have hT : Measurable T := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  have hEst : Measurable est := measurable_const.add
    ((measurable_const (a := c)).smul (measurable_id.sub measurable_const))
  have hg : Measurable g := measurable_nsq.comp (measurable_fst.sub (hEst.comp measurable_snd))
  have hB : Measurable B := (measurable_const (a := 1 - c * Real.sqrt t)).smul
    (measurable_fst.sub measurable_const)
  have hG : Measurable G := (measurable_const (a := c)).smul measurable_snd
  have hEq (p : V n × V n) : g (T p) = nsq (B p - G p) := by
    have hVec : p.1 - est (Real.sqrt t • p.1 + p.2) = B p - G p := by
      funext i
      simp only [est, B, G, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change nsq (p.1 - est (Real.sqrt t • p.1 + p.2)) = _
    rw [hVec]
  have iB : Integrable (fun p => nsq (B p)) ζ := by
    simp_rw [B, nsq_smul]
    exact (hInt.comp_fst γ).const_mul _
  have iG : Integrable (fun p => nsq (G p)) ζ := by
    simp_rw [G, nsq_smul]
    exact (integrable_nsq_gam_one.comp_snd μ).const_mul _
  have hRisk : Integrable g (awgnJoint μ t) :=
    (integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).2
      ((integrable_square_sub hB hG iB iG).congr (ae_of_all _ fun p => (hEq p).symm))
  have hC : Integrable (fun p => dot (B p) (G p)) ζ := integrable_dot_of_square hB hG iB iG
  have eB : (∫ p, nsq (B p) ∂ζ) = (1 - c * Real.sqrt t) ^ 2 * ((n : ℝ) * d) := by
    simp_rw [B, nsq_smul]
    rw [integral_const_mul, integral_prod _ (hInt.comp_fst γ)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [hPower]
  have eG : (∫ p, nsq (G p) ∂ζ) = c ^ 2 * (n : ℝ) := by
    simp_rw [G, nsq_smul]
    rw [integral_const_mul, integral_prod _ (integrable_nsq_gam_one.comp_snd μ)]
    simp [γ, integral_nsq_gam_one]
  have eC : (∫ p, dot (B p) (G p) ∂ζ) = 0 := by
    rw [integral_prod _ hC]
    simp [B, G, γ, dot_smul_right, integral_const_mul, integral_dot_const_gam_one]
  have hRiskValue : (∫ p, g p ∂(awgnJoint μ t)) = (n : ℝ) * d / (1 + d * t) := by
    change (∫ p, g p ∂(ζ.map T)) = _
    rw [integral_map hT.aemeasurable hg.aestronglyMeasurable]
    simp_rw [hEq, nsq_sub]
    have hExpand : (∫ x, nsq (B x) - 2 * dot (B x) (G x) + nsq (G x) ∂ζ) =
        (∫ x, nsq (B x) - 2 * dot (B x) (G x) ∂ζ) + ∫ x, nsq (G x) ∂ζ :=
      integral_add (iB.sub (hC.const_mul 2)) iG
    rw [hExpand, integral_sub iB (hC.const_mul 2), integral_const_mul, eB, eC, eG]
    have hPos : 0 < 1 + d * t := by positivity
    have hC : 1 - c * Real.sqrt t = 1 / (1 + d * t) := by
      dsimp [c]
      rw [div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt ht]
      field_simp [hPos.ne']
      <;> ring
    rw [hC]
    dsimp [c]
    simp only [div_pow, mul_pow, Real.sq_sqrt ht]
    field_simp [hPos.ne']
    <;> ring
  have hBdd : BddBelow {e : ℝ | ∃ f : V n → V n, Measurable f ∧
      Integrable (fun p => nsq (p.1 - f p.2)) (awgnJoint μ t) ∧
      e = ∫ p, nsq (p.1 - f p.2) ∂(awgnJoint μ t)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨f, _, _, rfl⟩
    exact integral_nonneg fun _ => nsq_nonneg _
  rw [← hRiskValue]
  exact csInf_le hBdd ⟨est, hEst, hRisk, rfl⟩

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
