import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeTransportOperational
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeAffineRisk

/-! Equality for the relay transport bound under a common isotropic conditional covariance. -/

open MeasureTheory ProbabilityTheory InformationTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- A location and scale transform of the standard block Gaussian has the
specified centered second moment. -/
theorem centered_sq_of_mapped_standardGaussian {n : ℕ} {μ : Measure (V n)}
    (a : V n) {d : ℝ} (hd : 0 ≤ d)
    (hμ : μ = (gam n 1).map (fun z => a + Real.sqrt d • z)) :
    Integrable (fun z => nsq (z - a)) μ ∧ (∫ z, nsq (z - a) ∂μ) = (n : ℝ) * d := by
  let T (z : V n) := a + Real.sqrt d • z
  have hT : Measurable T :=
    measurable_const.add ((measurable_const (a := Real.sqrt d)).smul measurable_id)
  have hq : Measurable (fun z : V n => nsq (z - a)) :=
    measurable_nsq.comp (measurable_id.sub measurable_const)
  have hEq (z : V n) : nsq (T z - a) = d * nsq z := by
    simp [T, nsq_smul, Real.sq_sqrt hd]
  rw [hμ]
  refine ⟨(integrable_map_measure hq.aestronglyMeasurable hT.aemeasurable).2 ?_, ?_⟩
  · exact (integrable_nsq_gam_one.const_mul d).congr
      (ae_of_all _ fun z => (hEq z).symm)
  · rw [integral_map hT.aemeasurable hq.aestronglyMeasurable]
    simp_rw [hEq, integral_const_mul, integral_nsq_gam_one]
    ring

/-- No admissible Gaussian can correlate with the old state; the joint residual
power bounds its normalized correlation with the relay output. -/
theorem stateGaussianJointCorrelations_le_sqrt_residual {F : Type*}
    [MeasurableSpace F] {n : ℕ} (hn : 0 < n)
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {a : F → V n} (ha : Measurable a) {d : ℝ} (hd : 0 ≤ d)
    (iA : Integrable (fun f => nsq (a f)) ρ)
    (iR : Integrable (fun p => nsq (p.2 - a p.1)) (ρ ⊗ₘ κ))
    (hR : (∫ p, nsq (p.2 - a p.1) ∂(ρ ⊗ₘ κ)) = (n : ℝ) * d)
    {r : ℝ} (hr : r ∈ stateGaussianJointCorrelations ρ κ) : r ≤ Real.sqrt d := by
  obtain ⟨ν, hν, hBase, hNoise, hCorr⟩ := hr
  let _ : IsProbabilityMeasure ν := hν
  let X (p : (F × V n) × V n) := p.1.2
  let M (p : (F × V n) × V n) := a p.1.1
  let R (p : (F × V n) × V n) := X p - M p
  let G := (Prod.snd : (F × V n) × V n → V n)
  let U (p : (F × V n) × V n) := (p.1.1, p.2)
  have hU : Measurable U := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hX : Measurable X := measurable_snd.comp measurable_fst
  have hM : Measurable M := ha.comp (measurable_fst.comp measurable_fst)
  have hR' : Measurable R := hX.sub hM
  let C (p : (F × V n) × V n) := p.1.1
  have hC : Measurable C := measurable_fst.comp measurable_fst
  have hAmap : ν.map C = ρ := by
    change ν.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst]
    change ν.fst.map Prod.fst = _
    rw [hBase]
    exact Measure.fst_compProd ρ κ
  have hGmap : ν.map G = gam n 1 := by
    change ν.map (Prod.snd ∘ U) = _
    rw [← Measure.map_map measurable_snd hU, hNoise, Measure.map_snd_prod, measure_univ, one_smul]
  have iM : Integrable (fun p => nsq (M p)) ν :=
    (integrable_map_measure (measurable_nsq.comp ha).aestronglyMeasurable
      (measurable_fst.comp measurable_fst).aemeasurable).1 (hAmap.symm ▸ iA)
  have iG : Integrable (fun p => nsq (G p)) ν :=
    (integrable_map_measure measurable_nsq.aestronglyMeasurable measurable_snd.aemeasurable).1
      (hGmap.symm ▸ integrable_nsq_gam_one)
  have hg : Measurable (fun p : F × V n => nsq (p.2 - a p.1)) :=
    measurable_nsq.comp (measurable_snd.sub (ha.comp measurable_fst))
  have iRFst : Integrable (fun p => nsq (p.2 - a p.1)) ν.fst := by
    rw [hBase]
    exact iR
  have iR' : Integrable (fun p => nsq (R p)) ν :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).1 iRFst
  have iX : Integrable (fun p => nsq (X p)) ν :=
    (integrable_square_add hR' hM iR' iM).congr
      (ae_of_all _ fun p => by change nsq (X p - M p + M p) = nsq (X p); rw [sub_add_cancel])
  have hJoint : ν.map (fun p => (M p, G p)) = (ν.map M).prod (gam n 1) := by
    let T := Prod.map a (id : V n → V n)
    have hT : Measurable T := (ha.comp measurable_fst).prodMk measurable_snd
    change ν.map (T ∘ U) = _
    rw [← Measure.map_map hT hU, hNoise, ← Measure.map_prod_map _ _ ha measurable_id,
      Measure.map_id]
    have hMmap : ν.map M = ρ.map a := by
      change ν.map (a ∘ C) = _
      rw [← Measure.map_map ha hC, hAmap]
    rw [hMmap]
  have hZero : ∫ p, dot (M p) (G p) ∂ν = 0 :=
    integral_dot_eq_zero_of_gaussian_product hM measurable_snd iM hJoint
  have hDot : (∫ p, dot (R p) (G p) ∂ν) = ∫ p, dot (X p) (G p) ∂ν := by
    rw [integral_dot_sub_left_of_square hX hM measurable_snd iX iM iG, hZero, sub_zero]
  have hRpow : (∫ p, nsq (R p) ∂ν) = (n : ℝ) * d := by
    rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
    change (∫ p, nsq (p.2 - a p.1) ∂ν.fst) = _
    rw [hBase]
    exact hR
  have hGpow : (∫ p, nsq (G p) ∂ν) = n := by
    rw [← integral_map measurable_snd.aemeasurable measurable_nsq.aestronglyMeasurable,
      hGmap, integral_nsq_gam_one]
  have hCS := (le_abs_self _).trans
    (abs_integral_dot_le_sqrt_sqErrors hR' measurable_snd iR' iG)
  rw [hRpow, hGpow, Real.sqrt_mul (Nat.cast_nonneg n), hDot] at hCS
  have hScale : (1 / (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt d * Real.sqrt (n : ℝ)) =
      Real.sqrt d := by
    rw [show Real.sqrt (n : ℝ) * Real.sqrt d * Real.sqrt (n : ℝ) =
      (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt d by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) : (n : ℝ) ≠ 0)]
  change r = (1 / (n : ℝ)) * ∫ p, dot (X p) (G p) ∂ν at hCorr
  rw [hCorr, ← hScale]
  exact mul_le_mul_of_nonneg_left hCS (by positivity)

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Both transport–I–MMSE inequalities are equalities if the conditional relay
output is Gaussian with a common isotropic covariance `d Iₙ`. -/
theorem relayProbe_transport_gaussian_equality [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (hinj : Function.Injective c.x)
    (hn : 0 < n) (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (a : Fin M × Fin K → V n)
    (hGaussian : ∀ᵐ f ∂((priorLaw n π).map (fun p => (p.1, c.J S p))),
      c.relaySliceKernel S f = (gam n 1).map
        (fun z => a f + Real.sqrt (c.relayProbeInitialEntropyPower S π) • z))
    {T : ℝ} (hT : 0 < T) :
    let m t := c.relayProbeMeanRisk_prior S t π
    let L t := c.relayProbeInformation_prior S t π
    let κ t := c.relayProbeKappa S t π
    let d := c.relayProbeInitialEntropyPower S π
    let k := (sSup (c.relayPriorCorrelations S π)) ^ 2
    ((∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) = k) ∧
      (∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * L t) * transportG (κ t)) = k - d := by
  let F := Fin M × Fin K
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let P := c.relaySliceKernel S
  let d := c.relayProbeInitialEntropyPower S π
  let m t := c.relayProbeMeanRisk_prior S t π
  let L t := c.relayProbeInformation_prior S t π
  let κ t := c.relayProbeKappa S t π
  let k := (sSup (c.relayPriorCorrelations S π)) ^ 2
  let v (t : ℝ) := d / (1 + d * t)
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  have hd : 0 < d := Real.exp_pos _
  have ha : Measurable a := measurable_of_finite a
  have hCell : ∀ᵐ f ∂ρ, Integrable (fun z => nsq (z - a f)) (P f) ∧
      (∫ z, nsq (z - a f) ∂(P f)) = (n : ℝ) * d :=
    hGaussian.mono fun f hf => centered_sq_of_mapped_standardGaussian (a f) hd.le hf
  have hResMeas : Measurable (fun p : F × V n => nsq (p.2 - a p.1)) :=
    measurable_nsq.comp (measurable_snd.sub (ha.comp measurable_fst))
  have iR : Integrable (fun p => nsq (p.2 - a p.1)) (ρ ⊗ₘ P) :=
    (Measure.integrable_compProd_iff hResMeas.aestronglyMeasurable).2
      ⟨hCell.mono fun _ h => h.1, Integrable.of_finite⟩
  have hR : (∫ p, nsq (p.2 - a p.1) ∂(ρ ⊗ₘ P)) = (n : ℝ) * d := by
    rw [Measure.integral_compProd iR,
      integral_congr_ae (hCell.mono fun _ h => h.2)]
    simp
  have hJoint : stateGaussianJointCorrelations ρ P = c.relayPriorCorrelations S π :=
    stateGaussianJointCorrelations_eq ρ P
  have hUpper (r : ℝ) (hr : r ∈ c.relayPriorCorrelations S π) : r ≤ Real.sqrt d := by
    rw [← hJoint] at hr
    exact stateGaussianJointCorrelations_le_sqrt_residual hn ρ P ha hd.le
      Integrable.of_finite iR hR hr
  obtain ⟨r, hr, hc⟩ := c.exists_relayPriorCorrelation hCT hn S π
  have hBdd : BddAbove (c.relayPriorCorrelations S π) := ⟨Real.sqrt d, hUpper⟩
  have hs : 0 ≤ sSup (c.relayPriorCorrelations S π) :=
    (Real.exp_nonneg _).trans (hc.trans (le_csSup hBdd hr))
  have hk : k = d := le_antisymm
    (by
      change (sSup (c.relayPriorCorrelations S π)) ^ 2 ≤ d
      rw [← Real.sq_sqrt hd.le]
      exact pow_le_pow_left₀ hs (csSup_le ⟨r, hr⟩ hUpper) 2)
    (c.relayProbe_entropyPower_le_correlation hCT hn S π)
  have hLift (t : ℝ) (ht : 0 ≤ t) : m t ≤ v t := by
    have hCellBound : ∀ᵐ f ∂ρ, awgnMMSE (P f) t ≤ (n : ℝ) * d / (1 + d * t) :=
      hCell.mono fun f h => awgnMMSE_le_affine ht hd.le (a f) h.1 h.2
    have hAvg := integral_mono_ae (Integrable.of_finite (f := fun f => awgnMMSE (P f) t))
      (integrable_const ((n : ℝ) * d / (1 + d * t))) hCellBound
    have hAvg' : (∫ f, awgnMMSE (P f) t ∂ρ) ≤ (n : ℝ) * d / (1 + d * t) := by
      simpa using hAvg
    unfold m
    rw [c.relayProbeMeanRisk_eq_fibreAverage hinj S t π]
    apply (mul_le_mul_of_nonneg_left hAvg' (by positivity)).trans_eq
    dsimp [v]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) : (n : ℝ) ≠ 0)]
  obtain ⟨hAnti, hIntegral⟩ := c.relayProbe_conditionalIMMSE hIM hinj S π
  change AntitoneOn m (Set.Ici 0) at hAnti
  change ∀ t, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s at hIntegral
  have hLog (t : ℝ) (ht : 0 ≤ t) : L t = Real.log (1 + d * t) := by
    have hDeriv (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
        HasDerivAt (fun x : ℝ => Real.log (1 + d * x)) (v s) s := by
      rw [Set.uIcc_of_le ht] at hs
      have hs0 : 0 ≤ s := hs.1
      have hPos : 0 < 1 + d * s := by positivity
      have hLin : HasDerivAt (fun x : ℝ => 1 + d * x) d s := by
        simpa [mul_comm] using (hasDerivAt_id s |>.const_mul d).const_add 1
      simpa [v] using hLin.log hPos.ne'
    have hv : IntervalIntegrable v volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have hs0 : 0 ≤ s := hs.1
      exact (show 0 < 1 + d * s by positivity).ne'
    have hm : IntervalIntegrable m volume 0 t :=
      (hAnti.mono (fun s hs => by rw [Set.uIcc_of_le ht] at hs; exact hs.1)).intervalIntegrable
    have hU := intervalIntegral.integral_mono_on ht hm hv (fun s hs => hLift s hs.1)
    rw [← hIntegral t ht, intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hv] at hU
    have hUp : L t ≤ Real.log (1 + d * t) := by simpa using hU
    by_cases ht0 : t = 0
    · subst t
      simp [hIntegral 0 le_rfl]
    · have hLo := (c.lemma_5_part2_on_codewords hIM hn hinj S π t
        (lt_of_le_of_ne ht (Ne.symm ht0))).1
      exact le_antisymm hUp hLo
  have hValues (t : ℝ) (ht : 0 ≤ t) : m t = v t ∧ κ t = 0 := by
    have hPos : 0 < 1 + d * t := by positivity
    have hv : 0 < v t := div_pos hd hPos
    have hKappa := c.relayProbeKappa_identity hn hinj S t π
    have hId : m t = d * Real.exp (-L t) * Real.exp (2 * κ t) := hKappa.2.2
    rw [hLog t ht, Real.exp_neg, Real.exp_log hPos, ← div_eq_mul_inv] at hId
    change m t = v t * Real.exp (2 * κ t) at hId
    have hNonneg : 0 ≤ κ t := hKappa.1
    have hExp : 1 ≤ Real.exp (2 * κ t) := Real.one_le_exp (by linarith)
    have hLower : v t ≤ m t := hId.symm ▸ le_mul_of_one_le_right hv.le hExp
    have hM : m t = v t := (hLift t ht).antisymm hLower
    have hOne : Real.exp (2 * κ t) = Real.exp 0 := by
      apply mul_left_cancel₀ hv.ne'
      rw [Real.exp_zero, mul_one, ← hId, hM]
    exact ⟨hM, by have h0 := Real.exp_injective hOne; linarith⟩
  have hMInt : (∫ t in (0 : ℝ)..T, m t ^ 2) = ∫ t in (0 : ℝ)..T, v t ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    exact congrArg (fun r : ℝ => r ^ 2) (hValues t ht.1).1
  have hKInt : (∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * L t) * transportG (κ t)) =
      ∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * Real.log (1 + d * t)) * transportG 0 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    change d ^ 2 * Real.exp (-2 * L t) * transportG (κ t) =
      d ^ 2 * Real.exp (-2 * Real.log (1 + d * t)) * transportG 0
    rw [(hValues t ht.1).2, hLog t ht.1]
  change ((∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) = k) ∧
    (∫ t in (0 : ℝ)..T, d ^ 2 * Real.exp (-2 * L t) * transportG (κ t)) = k - d
  rw [hMInt, hKInt, hLog T hT.le, hk]
  exact lemma_4_gaussian_equality hT hd

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
