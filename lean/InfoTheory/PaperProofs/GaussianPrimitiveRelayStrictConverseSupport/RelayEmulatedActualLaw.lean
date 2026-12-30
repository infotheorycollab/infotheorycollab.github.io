import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedTransport
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeActualPosterior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateEntropy

/-! The physical relay experiment and the Gaussian emulation reference use the
same conditional synthetic-observation kernel. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (entropyRelativeTo llr_withDensity)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The actual experiment with a fresh synthetic observation has the exact
extension law used in the emulation KL comparison, including repeated
codewords in the original code. -/
theorem relayEmulated_actual_jointLaw [NeZero M] [NeZero K] (S t : ℝ)
    {w : ℝ} (hw : 0 < w) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := Fin M × V n × V n
    let F := (Set.range c.x × Fin K) × V n
    let μ := priorLaw n π
    let ξ (p : Ω) : F := (c.actualCodewordState S p, c.relayProbe S t p)
    let ρ := μ.map ξ
    let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
    let b₀ (p : F × V n) := p.2 + (w * Real.sqrt S) • p.1.1.1.val
    let γ := gaussianProbeKernel b₀ w
    (relaySyntheticLaw n π).map (fun p => ((ξ p.1, c.Z S p.1), c.relaySyntheticB S w p)) =
      (ρ ⊗ₘ κ) ⊗ₘ γ := by
  let Ω := Fin M × V n × V n
  let F := (Set.range c.x × Fin K) × V n
  let μ := priorLaw n π
  let ξ (p : Ω) : F := (c.actualCodewordState S p, c.relayProbe S t p)
  let ρ := μ.map ξ
  let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
  let U (p : Ω) := (ξ p, c.Z S p)
  let x (f : F) := f.1.1.val
  let b₀ (p : F × V n) := p.2 + (w * Real.sqrt S) • x p.1
  have hx : Measurable x := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hZ : Measurable (c.Z S) := c.measurable_Z S
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add (measurable_snd.comp measurable_snd)
  have hU : Measurable U := ((c.measurable_actualCodewordState S).prodMk hA).prodMk hZ
  have hb₀ : Measurable b₀ := measurable_snd.add
    ((measurable_const (a := w * Real.sqrt S)).smul (hx.comp measurable_fst))
  have hJoint : μ.map U = ρ ⊗ₘ κ := c.relayProbeActualPosterior_jointLaw S t π
  change ((μ.prod (gam n 1)).map (fun p => (U p.1, b₀ (U p.1) + Real.sqrt w • p.2))) =
    (ρ ⊗ₘ κ) ⊗ₘ gaussianProbeKernel b₀ w
  rw [gaussianProbeKernel_fresh_extension μ hU hb₀ hw, hJoint]

/-- The actual mean in the Gaussian reference is the conditional mean given
the actual codeword, relay index, and probe. -/
theorem relayEmulated_actual_posteriorMean [NeZero M] [NeZero K]
    (S t : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := Fin M × V n × V n
    let μ := priorLaw n π
    let ξ (p : Ω) := (c.actualCodewordState S p, c.relayProbe S t p)
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
    let 𝓕 := MeasurableSpace.comap ξ inferInstance
    μ[enc ∘ c.Z S | 𝓕] =ᵐ[μ] fun p => ∫ z, enc z ∂(κ (ξ p)) := by
  let Ω := Fin M × V n × V n
  let μ := priorLaw n π
  let ξ (p : Ω) := (c.actualCodewordState S p, c.relayProbe S t p)
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
  have hZ : Measurable (c.Z S) := c.measurable_Z S
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add (measurable_snd.comp measurable_snd)
  have hξ : Measurable ξ := (c.measurable_actualCodewordState S).prodMk hA
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hPow := c.relay_output_sq_integrable_prior S π
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp (enc ∘ c.Z S) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hEnc.comp_measurable hZ).aestronglyMeasurable).2
      (hPow.congr (ae_of_all _ fun p => (hNorm (c.Z S p)).symm))
  have hJoint : μ.map (fun p => (ξ p, c.Z S p)) = (μ.map ξ) ⊗ₘ κ :=
    c.relayProbeActualPosterior_jointLaw S t π
  have hCond := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) hξ hZ hJoint
  have h := condExp_ae_eq_integral_condDistrib hξ hZ.aemeasurable hEnc
    (hLp.integrable (by norm_num))
  filter_upwards [h, ae_of_ae_map hξ.aemeasurable hCond] with p hp hk
  exact hp.trans (congrArg (fun ν : Measure (V n) => ∫ z, enc z ∂ν) hk)

set_option maxHeartbeats 600000 in
/-- The scalar probe has a positive-mass posterior log density that is
integrable on the full state–output law. The normalized entropy is the
entropy-power term minus half the actual probe information. -/
theorem relayProbeScalar_entropy_prior [NeZero M] [NeZero K] (hn : 0 < n) (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let O := (Fin M × Fin K) × V n
    let μ := priorLaw n π
    let obs (p : Fin M × V n × V n) : O := ((p.1, c.J S p), c.relayProbe S t p)
    let Q := μ.map (fun p => (obs p, c.Z S p))
    ∃ d : O → V n → ℝ, Measurable (Function.uncurry d) ∧ (∀ a z, 0 ≤ d a z) ∧
      (∀ a, relayProbeStatePosterior (c.relaySliceKernel S) t a =
        volume.withDensity (fun z => ENNReal.ofReal (d a z))) ∧
      Integrable (fun q => Real.log (d q.1 q.2)) Q ∧
      -(1 / (n : ℝ)) * (∫ q, Real.log (d q.1 q.2) ∂Q) =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * c.relayProbeInitialEntropyPower S π) -
          c.relayProbeInformation_prior S t π / 2 := by
  let F := Fin M × Fin K
  let H := Fin 1 → V n
  let O₀ := F × H
  let O := F × V n
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let u := Real.sqrt t
  let J := relayProbeHistoryStateJoint ρ κ 1 u
  let Hist (p : F × V n × H) := ((p.1, p.2.2), p.2.1)
  let Q₀ := J.map Hist
  let obs (p : Fin M × V n × V n) : O := ((p.1, c.J S p), c.relayProbe S t p)
  let Q := μ.map (fun p => (obs p, c.Z S p))
  let Stat (a : O₀) : O := (a.1, relayProbeHistoryStatistic a.2)
  let Lift (a : O) : O₀ := (a.1, fun _ => a.2)
  let E := Prod.map Stat (id : V n → V n)
  let Compress (p : F × V n × H) := (p.1, p.2.1, relayProbeHistoryStatistic p.2.2)
  let Swap (p : F × V n × V n) := ((p.1, p.2.2), p.2.1)
  let Base (p : Fin M × V n × V n) := ((p.1, c.J S p), c.Z S p, c.relayProbe S t p)
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  have hStat : Measurable Stat :=
    measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd)
  have hLift : Measurable Lift := measurable_fst.prodMk
    (Measurable.of_eval fun _ => measurable_snd)
  have hE : Measurable E := (hStat.comp measurable_fst).prodMk measurable_snd
  have hHist : Measurable Hist := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  have hCompress : Measurable Compress := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_relayProbeHistoryStatistic.comp (measurable_snd.comp measurable_snd)))
  have hSwap : Measurable Swap :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  have hZ : Measurable (c.Z S) := c.measurable_Z S
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add (measurable_snd.comp measurable_snd)
  have hBase : Measurable Base := (measurable_fst.prodMk (c.measurable_J S)).prodMk (hZ.prodMk hProbe)
  have hSNR : Real.sqrt t = Real.sqrt (1 : ℝ) * u := by simp [u]
  have hQ : Q₀.map E = Q := by
    change (J.map Hist).map E = μ.map (Swap ∘ Base)
    rw [Measure.map_map hE hHist, show E ∘ Hist = Swap ∘ Compress from rfl,
      ← Measure.map_map hSwap hCompress,
      c.relayProbeHistory_stateStatistic_prior S (Nat.zero_lt_succ 0) hSNR π,
      Measure.map_map hSwap hBase]
  have hStatEval (h : H) : relayProbeHistoryStatistic h = h 0 := by
    simp [relayProbeHistoryStatistic, Fin.sum_univ_one]
  have hL (a : O₀) : Lift (Stat a) = a := by
    refine Prod.ext rfl ?_
    funext i
    change relayProbeHistoryStatistic a.2 = a.2 i
    rw [hStatEval, show i = 0 from Subsingleton.elim _ _]
  obtain ⟨p, hp, hp0, hpD, hpLog, hpEnt⟩ :=
    c.relayProbeHistory_entropy_prior hn S (Nat.zero_lt_succ 0) hSNR π
  let d (a : O) (z : V n) := p (Lift a) z
  have hd : Measurable (Function.uncurry d) :=
    hp.comp ((hLift.comp measurable_fst).prodMk measurable_snd)
  have hD (a : O) : relayProbeStatePosterior κ t a =
      volume.withDensity (fun z => ENNReal.ofReal (d a z)) := by
    have h := hpD (Lift a)
    change awgnPosterior (κ a.1) t (relayProbeHistoryStatistic (fun _ : Fin 1 => a.2)) = _ at h
    rw [hStatEval] at h
    exact h
  let g (q : O × V n) := Real.log (d q.1 q.2)
  let g₀ (q : O₀ × V n) := Real.log (p q.1 q.2)
  have hPull (q : O₀ × V n) : g (E q) = g₀ q := by
    change Real.log (p (Lift (Stat q.1)) q.2) = Real.log (p q.1 q.2)
    rw [hL]
  have hg : Measurable g := hd.log
  have hgInt : Integrable g Q := by
    rw [← hQ]
    exact (integrable_map_measure hg.aestronglyMeasurable hE.aemeasurable).2
      (hpLog.congr (ae_of_all _ fun q => (hPull q).symm))
  have hgIntegral : (∫ q, g q ∂Q) = ∫ q, g₀ q ∂Q₀ := by
    rw [← hQ, integral_map hE.aemeasurable hg.aestronglyMeasurable,
      integral_congr_ae (ae_of_all _ hPull)]
  refine ⟨d, hd, fun a z => hp0 (Lift a) z, hD, hgInt, ?_⟩
  change -(1 / (n : ℝ)) * (∫ q, g q ∂Q) = _
  rw [hgIntegral]
  exact hpEnt

set_option maxHeartbeats 650000 in
/-- The reference Gaussian joint KL is finite and gives the normalized
entropy-power expression when its variance is the normalized error power
of the center. -/
theorem relayProbeScalar_gaussianReference_kl [NeZero M] [NeZero K] (hn : 0 < n)
    (S t : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {a : (Fin M × Fin K) × V n → V n} (ha : Measurable a) {v : ℝ} (hv : 0 < v)
    (hRisk : Integrable (fun p => nsq (c.Z S p - a ((p.1, c.J S p), c.relayProbe S t p)))
      (priorLaw n π))
    (hVar : (1 / (n : ℝ)) * ∫ p, nsq (c.Z S p - a ((p.1, c.J S p), c.relayProbe S t p))
      ∂(priorLaw n π) = v) :
    let μ := priorLaw n π
    let obs (p : Fin M × V n × V n) := ((p.1, c.J S p), c.relayProbe S t p)
    let ρ := μ.map obs
    let Q := μ.map (fun p => (obs p, c.Z S p))
    let R := gaussianProbeReference ρ a v
    klDiv Q R ≠ ⊤ ∧
      (1 / (n : ℝ)) * (klDiv Q R).toReal =
        (1 / 2 : ℝ) * Real.log
          (v * Real.exp (c.relayProbeInformation_prior S t π) / c.relayProbeInitialEntropyPower S π) := by
  let Ω := Fin M × V n × V n
  let O := (Fin M × Fin K) × V n
  let μ := priorLaw n π
  let obs (p : Ω) : O := ((p.1, c.J S p), c.relayProbe S t p)
  let T (p : Ω) := (obs p, c.Z S p)
  let ρ := μ.map obs
  let Q := μ.map T
  let R := gaussianProbeReference ρ a v
  let B := ρ.prod (volume : Measure (V n))
  let L := c.relayProbeInformation_prior S t π
  let d₀ := c.relayProbeInitialEntropyPower S π
  let H := entropyRelativeTo Q B
  let cost (q : O × V n) := nsq (q.2 - a q.1)
  have hZ : Measurable (c.Z S) := c.measurable_Z S
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add (measurable_snd.comp measurable_snd)
  have hObs : Measurable obs := (measurable_fst.prodMk (c.measurable_J S)).prodMk hProbe
  have hT : Measurable T := hObs.prodMk hZ
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hCost : Measurable cost :=
    measurable_nsq.comp (measurable_snd.sub (ha.comp measurable_fst))
  have iCost : Integrable cost Q :=
    (integrable_map_measure hCost.aestronglyMeasurable hT.aemeasurable).2 hRisk
  have hQVar : (1 / (n : ℝ)) * (∫ q, cost q ∂Q) = v := by
    change (1 / (n : ℝ)) * (∫ q, cost q ∂(μ.map T)) = _
    rw [integral_map hT.aemeasurable hCost.aestronglyMeasurable]
    exact hVar
  obtain ⟨p, hp, hp0, hpLaw, hpLog, hpEnt⟩ := c.relayProbeScalar_entropy_prior hn S t π
  let f (q : O × V n) := ENNReal.ofReal (p q.1 q.2)
  let κ := relayProbeStatePosterior (c.relaySliceKernel S) t
  have hf : Measurable f := hp.ennreal_ofReal
  have hDensity : Q = B.withDensity f := by
    let K := (Kernel.const O (volume : Measure (V n))).withDensity
      (fun o z => ENNReal.ofReal (p o z))
    have hK : κ = K := by
      refine Kernel.ext fun o => ?_
      change κ o =
        (Kernel.const O (volume : Measure (V n))).withDensity (fun o z => ENNReal.ofReal (p o z)) o
      rw [Kernel.withDensity_apply _ hf, Kernel.const_apply]
      exact hpLaw o
    haveI : IsSFiniteKernel K := hK ▸ (inferInstance : IsSFiniteKernel κ)
    have hQ : Q = ρ ⊗ₘ κ := c.relayProbeScalarJoint_prior_disintegrate S t π
    change Q = ((ρ.prod (volume : Measure (V n))).withDensity f)
    rw [hQ, hK]
    change ρ ⊗ₘ (Kernel.const O (volume : Measure (V n))).withDensity
      (fun o z => ENNReal.ofReal (p o z)) = _
    rw [Measure.compProd_withDensity hf, Measure.compProd_const]
  have hAc : Q ≪ B := hDensity.symm ▸ withDensity_absolutelyContinuous _ _
  have hLLR : llr Q B =ᵐ[Q] fun q => Real.log (p q.1 q.2) := by
    apply hAc
    have h := llr_withDensity B hf
    rw [← hDensity] at h
    exact h.mono fun q hq => by simpa only [f, ENNReal.toReal_ofReal (hp0 q.1 q.2)] using hq
  have hEntropyInt : Integrable (llr Q B) Q := hpLog.congr hLLR.symm
  have hNormEnt : (1 / (n : ℝ)) * H =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d₀) - L / 2 := by
    change (1 / (n : ℝ)) * (-(∫ q, llr Q B q ∂Q)) = _
    rw [integral_congr_ae hLLR, mul_neg, ← neg_mul]
    exact hpEnt
  obtain ⟨hFin, hKL⟩ := gaussianProbeReference_kl Q ρ ha hv hAc hEntropyInt iCost
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd₀ : 0 < d₀ := Real.exp_pos _
  have hEqE : (∫ q, cost q ∂Q) = (n : ℝ) * v := by
    calc
      _ = (n : ℝ) * ((1 / (n : ℝ)) * (∫ q, cost q ∂Q)) := by field_simp [hn'.ne']
      _ = _ := congrArg ((n : ℝ) * ·) hQVar
  have hNormalized : (1 / (n : ℝ)) * (klDiv Q R).toReal =
      -((1 / (n : ℝ)) * H) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * v) + 1 / 2 := by
    have hKL' : (klDiv Q R).toReal = -H + (n : ℝ) / 2 * Real.log (2 * Real.pi * v) +
        (∫ q, cost q ∂Q) / (2 * v) := hKL
    rw [hKL', hEqE]
    field_simp [hn'.ne', hv.ne'] <;> ring
  have hLogG : Real.log (2 * Real.pi * v) = Real.log (2 * Real.pi) + Real.log v :=
    Real.log_mul (by positivity) hv.ne'
  have hLogH : Real.log (2 * Real.pi * Real.exp 1 * d₀) =
      Real.log (2 * Real.pi) + 1 + Real.log d₀ := by
    rw [Real.log_mul (by positivity) hd₀.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hLogK : Real.log (v * Real.exp L / d₀) = Real.log v + L - Real.log d₀ := by
    rw [Real.log_div (by positivity) hd₀.ne', Real.log_mul hv.ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨hFin, ?_⟩
  change (1 / (n : ℝ)) * (klDiv Q R).toReal = (1 / 2 : ℝ) * Real.log (v * Real.exp L / d₀)
  rw [hNormalized, hNormEnt, hLogG, hLogH, hLogK]
  ring

set_option maxHeartbeats 750000 in
/-- For the true codeword state, the posterior has finite joint Gaussian
reference divergence equal to the normalized `κ` of the probe. The projection
from messages onto distinct codewords preserves the physical experiment. -/
theorem relayEmulated_actual_referenceKL [NeZero M] [NeZero K] (hn : 0 < n)
    (S t : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := Fin M × V n × V n
    let F := (Set.range c.x × Fin K) × V n
    let μ := priorLaw n π
    let ξ (p : Ω) : F := (c.actualCodewordState S p, c.relayProbe S t p)
    let ρ := μ.map ξ
    let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
    let m (f : F) := WithLp.ofLp
      (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
    let v := c.relayProbeMeanRisk_prior S t π
    let R := ρ ⊗ₘ gaussianProbeKernel m v
    0 < v ∧ Measurable m ∧ klDiv (ρ ⊗ₘ κ) R ≠ ⊤ ∧
      (1 / (n : ℝ)) * (klDiv (ρ ⊗ₘ κ) R).toReal =
        c.compressed.relayProbeKappa S t (π.map c.compressedLabel) := by
  let Ω := Fin M × V n × V n
  let Ω' := Fin (Fintype.card (Set.range c.x)) × V n × V n
  let F := (Set.range c.x × Fin K) × V n
  let μ := priorLaw n π
  let π' := π.map c.compressedLabel
  let μ' := priorLaw n π'
  let ξ (p : Ω) : F := (c.actualCodewordState S p, c.relayProbe S t p)
  let ξ' (p : Ω') := ((p.1, c.compressed.J S p), c.compressed.relayProbe S t p)
  let ρ := μ.map ξ
  let ρ' := μ'.map ξ'
  let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let m (f : F) := dec (∫ z, enc z ∂(κ f))
  let v := c.relayProbeMeanRisk_prior S t π
  let Q := ρ ⊗ₘ κ
  let R := ρ ⊗ₘ gaussianProbeKernel m v
  let E := (c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K))).prodCongr
    (MeasurableEquiv.refl (V n))
  let T := E.prodCongr (MeasurableEquiv.refl (V n))
  let Z := c.Z S
  let Z' := c.compressed.Z S
  have hZ : Measurable Z := c.measurable_Z S
  have hZ' : Measurable Z' := c.compressed.measurable_Z S
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add (measurable_snd.comp measurable_snd)
  have hξ : Measurable ξ := (c.measurable_actualCodewordState S).prodMk hA
  have hξ' : Measurable ξ' := (measurable_fst.prodMk (c.compressed.measurable_J S)).prodMk
    (((measurable_const (a := Real.sqrt t)).smul hZ').add (measurable_snd.comp measurable_snd))
  have hObs (p : Ω) : E (ξ' (c.compressedSample p)) = ξ p :=
    Prod.ext (c.compressed_state_label S p) (c.compressed_relayProbe S t p)
  have hμ' : μ.map c.compressedSample = μ' := c.compressed_priorLaw π
  have hρ : ρ'.map E = ρ := by
    change (μ'.map ξ').map E = μ.map ξ
    rw [← hμ', Measure.map_map hξ' c.measurable_compressedSample,
      Measure.map_map E.measurable (hξ'.comp c.measurable_compressedSample)]
    exact congrArg (fun f => μ.map f) (funext hObs)
  let Q' := μ'.map (fun p => (ξ' p, Z' p))
  have hQ : Q'.map T = Q := by
    change Q'.map T = ρ ⊗ₘ κ
    rw [← c.relayProbeActualPosterior_jointLaw S t π]
    change (μ'.map (fun p => (ξ' p, Z' p))).map T = μ.map (fun p => (ξ p, Z p))
    rw [← hμ', Measure.map_map (hξ'.prodMk hZ') c.measurable_compressedSample,
      Measure.map_map T.measurable ((hξ'.prodMk hZ').comp c.measurable_compressedSample)]
    apply congrArg (fun f => μ.map f)
    funext p
    exact Prod.ext (hObs p) (c.compressed_Z S p)
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hDec : Measurable dec := (show Continuous dec from by dsimp [dec]; fun_prop).measurable
  have hm : Measurable m := hDec.comp (hEnc.integral_kernel (κ := κ)).measurable
  have hv' : c.compressed.relayProbeMeanRisk_prior S t π' = v := c.compressed_relayProbeMeanRisk S t π
  have hv : 0 < v := hv' ▸ c.compressed.relayProbe_conditionalMeanError_pos hn
    c.compressed_injective S t π'
  let obs (p : Ω) := ((c.x p.1, c.J S p), c.relayProbe S t p)
  have hObsMeas : Measurable obs := (((measurable_of_finite c.x).comp measurable_fst).prodMk
    (c.measurable_J S)).prodMk hA
  obtain ⟨est, _, hEstInt, _, hEst⟩ :=
    block_sqError_inf_minimizer hZ (c.relay_output_sq_integrable_prior S π) hObsMeas
  have hErr : (fun p => nsq (Z p - est (obs p))) =ᵐ[μ] fun p => nsq (Z p - m (ξ p)) := by
    filter_upwards [c.relayProbeActualPosterior_mean_ae S t π] with p hp
    exact congrArg (fun a => nsq (Z p - a)) ((hEst p).trans hp)
  let a := m ∘ E
  let err (p : Ω') := nsq (Z' p - a (ξ' p))
  have ha : Measurable a := hm.comp E.measurable
  have hErrMeas : Measurable err := measurable_nsq.comp (hZ'.sub (ha.comp hξ'))
  have hErrEq (p : Ω) : err (c.compressedSample p) = nsq (Z p - m (ξ p)) := by
    change nsq (Z' (c.compressedSample p) - m (E (ξ' (c.compressedSample p)))) = _
    rw [show Z' (c.compressedSample p) = Z p from c.compressed_Z S p, hObs]
  have iErr : Integrable err μ' := by
    rw [← hμ', integrable_map_measure hErrMeas.aestronglyMeasurable
      c.measurable_compressedSample.aemeasurable]
    exact (hEstInt.congr hErr).congr (ae_of_all _ fun p => (hErrEq p).symm)
  have hVar : (1 / (n : ℝ)) * (∫ p, err p ∂μ') = v := by
    change (1 / (n : ℝ)) * (∫ p, err p ∂μ') =
      (1 / (n : ℝ)) * ∫ p, nsq (Z p - c.relayProbeMean_prior S t π p) ∂μ
    rw [← hμ', integral_map c.measurable_compressedSample.aemeasurable hErrMeas.aestronglyMeasurable]
    apply congrArg ((1 / (n : ℝ)) * ·)
    apply integral_congr_ae
    filter_upwards [c.relayProbeActualPosterior_mean_ae S t π] with p hp
    rw [hErrEq, hp]
  obtain ⟨hFin', hValue⟩ := c.compressed.relayProbeScalar_gaussianReference_kl
    hn S t π' (a := a) ha hv iErr hVar
  let R' := gaussianProbeReference ρ' a v
  haveI : IsProbabilityMeasure ρ' :=
    (Measure.isProbabilityMeasure_map_iff hξ'.aemeasurable).2 inferInstance
  haveI : IsMarkovKernel (gaussianProbeKernel a v) := gaussianProbeKernel_isMarkov ha hv
  have hR' : R' = ρ' ⊗ₘ gaussianProbeKernel a v := by
    let F' := (Fin (Fintype.card (Set.range c.x)) × Fin K) × V n
    have hD : Measurable (fun p : F' × V n => ENNReal.ofReal (gd v (p.2 - a p.1))) :=
      ((measurable_gd v).comp (measurable_snd.sub (ha.comp measurable_fst))).ennreal_ofReal
    haveI : IsSFiniteKernel ((Kernel.const F' volume).withDensity
        (fun f z => ENNReal.ofReal (gd v (z - a f)))) :=
      inferInstanceAs (IsSFiniteKernel (gaussianProbeKernel a v))
    change gaussianProbeReference ρ' a v = ρ' ⊗ₘ gaussianProbeKernel a v
    rw [gaussianProbeKernel, Measure.compProd_withDensity hD, Measure.compProd_const]
    rfl
  have hK : (gaussianProbeKernel a v).comap E.symm E.symm.measurable = gaussianProbeKernel m v := by
    apply Kernel.ext
    intro f
    rw [Kernel.comap_apply, gaussianProbeKernel_map_gam ha hv, gaussianProbeKernel_map_gam hm hv]
    have he : a (E.symm f) = m f := congrArg m (E.apply_symm_apply f)
    rw [he]
  have hR : R'.map T = R := by
    rw [hR', ← compProd_map_measurableEquiv ρ' (gaussianProbeKernel a v) E, hK, hρ] <;> rfl
  haveI : IsFiniteMeasure R' := hR'.symm ▸
    (inferInstance : IsFiniteMeasure (ρ' ⊗ₘ gaussianProbeKernel a v))
  haveI : IsFiniteMeasure R := hR ▸ (inferInstance : IsFiniteMeasure (R'.map T))
  have hKL : klDiv Q R = klDiv Q' R' := by
    apply le_antisymm
    · rw [← hQ, ← hR]
      exact klDiv_map_le Q' R' T.measurable
    · have h := klDiv_map_le Q R T.symm.measurable
      rw [← hQ, ← hR, Measure.map_map T.symm.measurable T.measurable,
        Measure.map_map T.symm.measurable T.measurable] at h
      have hInv : T.symm ∘ T = id := funext T.symm_apply_apply
      simpa only [hInv, Measure.map_id, hQ, hR] using h
  change klDiv Q' R' ≠ ⊤ at hFin'
  change (1 / (n : ℝ)) * (klDiv Q' R').toReal = _ at hValue
  change 0 < v ∧ Measurable m ∧ klDiv Q R ≠ ⊤ ∧ _
  refine ⟨hv, hm, hKL.symm ▸ hFin', ?_⟩
  rw [hKL, hValue, ← hv']
  exact (c.compressed.relayProbeKappa_identity hn c.compressed_injective S t π').2.1.symm

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
