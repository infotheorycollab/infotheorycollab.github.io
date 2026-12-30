import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryTransportPrior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryMeanMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryRiskPrior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistorySignalStep
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeCoupledDrawsProjection
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalProjectionData
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeCoupledMean

/-! The covariance lower bound holds on each actual relay probe history step. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

set_option maxHeartbeats 650000 in
/-- An innovation coupling at the actual relay history step contributes the
normalized correlation `u * m(t_{j+1})`, with standard Gaussian law conditional
on the preceding state and history. -/
theorem relayProbeHistory_correlation_prior [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE)
    (hinj : Function.Injective c.x) (hn : 0 < n) (S : ℝ) (j : ℕ) {u : ℝ} (hu : 0 < u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let F := Fin M × Fin K
    let O (k : ℕ) := F × (Fin k → V n)
    let Ω (k : ℕ) := F × V n × (Fin k → V n)
    let t (k : ℕ) := (k : ℝ) * u ^ 2
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let J (k : ℕ) := relayProbeHistoryStateJoint ρ κ k u
    let obs (k : ℕ) (p : Ω k) : O k := (p.1, p.2.2)
    let m (k : ℕ) (p : O k) :=
      c.relayProbeStateMean S (t k) (p.1, relayProbeHistoryStatistic p.2)
    let hm (k : ℕ) : Measurable (m k) := (c.measurable_relayProbeStateMean S (t k)).comp
      (measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd))
    let e := relayProbeStateHistoryCenteredEquiv (hm j) u
    let hE : Measurable (e ∘ obs (j + 1)) := e.measurable.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    let χ := relayProbeInnovationKernel (relayProbeHistoryStatePosterior κ (t j)) (m j) u
    ∃ (η : Kernel (O j × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ o ∂((J j).map (obs j)), (χ o).bind (fun a => η (o, a)) = gam n 1) ∧
      let P := J (j + 1) ⊗ₘ η.comap (e ∘ obs (j + 1)) hE
      u * c.relayProbeMeanRisk_prior S (t (j + 1)) π ≤
        (1 / (n : ℝ)) * ∫ p : Ω (j + 1) × V n, dot p.1.2.1 p.2 ∂P := by
  let F := Fin M × Fin K
  let O (k : ℕ) := F × (Fin k → V n)
  let Ω (k : ℕ) := F × V n × (Fin k → V n)
  let t (k : ℕ) := (k : ℝ) * u ^ 2
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let J (k : ℕ) := relayProbeHistoryStateJoint ρ κ k u
  let obs (k : ℕ) (p : Ω k) : O k := (p.1, p.2.2)
  let Z (k : ℕ) (p : Ω k) := p.2.1
  let σ (k : ℕ) := (J k).map (obs k)
  let m (k : ℕ) (p : O k) :=
    c.relayProbeStateMean S (t k) (p.1, relayProbeHistoryStatistic p.2)
  have hObs (k : ℕ) : Measurable (obs k) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hZ (k : ℕ) : Measurable (Z k) := measurable_fst.comp measurable_snd
  have hm (k : ℕ) : Measurable (m k) := (c.measurable_relayProbeStateMean S (t k)).comp
    (measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd))
  let e := relayProbeStateHistoryCenteredEquiv (hm j) u
  let E : Ω (j + 1) → O j × V n := e ∘ obs (j + 1)
  have hE : Measurable E := e.measurable.comp (hObs (j + 1))
  let Q (k : ℕ) := relayProbeHistoryStatePosterior (j := k) κ (t k)
  let χ := relayProbeInnovationKernel (Q j) (m j) u
  let J' := J (j + 1)
  let X := Z (j + 1)
  let oldMean (p : Ω (j + 1)) := m j (E p).1
  let newMean (p : Ω (j + 1)) := m (j + 1) (obs (j + 1) p)
  let A (p : Ω (j + 1)) := (E p).2
  let V₀ := c.relayProbeMeanRisk_prior S (t j) π
  let V₁ := c.relayProbeMeanRisk_prior S (t (j + 1)) π
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have hρ : Measurable (fun p : Fin M × V n × V n => (p.1, c.J S p)) :=
    measurable_fst.prodMk (c.measurable_J S)
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  haveI (k : ℕ) : IsProbabilityMeasure (J k) := by
    let W (p : (F × V n) × (Fin k → V n)) :=
      (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
    have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_relayProbeHistoryShift u).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  haveI (k : ℕ) : IsProbabilityMeasure (σ k) :=
    (Measure.isProbabilityMeasure_map_iff (hObs k).aemeasurable).2 inferInstance
  haveI : IsMarkovKernel χ := relayProbeInnovationKernel_isMarkov _ (hm j) u
  have hObsE : J'.map E = σ j ⊗ₘ χ := by
    change J'.map (e ∘ obs (j + 1)) = _
    rw [← Measure.map_map e.measurable (hObs (j + 1))]
    exact relayProbeHistoryState_transition_innovation ρ κ hu.le (hm j)
  obtain ⟨η, hη, hGaussian, hCostInt, hCost⟩ :=
    c.relayProbeHistory_transportCost_prior hCT hIM hinj S j hu.le π
  haveI : IsMarkovKernel η := hη
  let K := η.comap E hE
  let P := J' ⊗ₘ K
  let G := (Prod.snd : Ω (j + 1) × V n → V n)
  let out (p : Ω (j + 1) × V n) := (E p.1, p.2)
  let cost (p : (O j × V n) × V n) := nsq (p.1.2 - p.2)
  have hout : Measurable out := (hE.comp measurable_fst).prodMk measurable_snd
  have hcost : Measurable cost := measurable_nsq.comp
    ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hOut : P.map out = (σ j ⊗ₘ χ) ⊗ₘ η := by
    change (J' ⊗ₘ η.comap E hE).map (Prod.map E id) = _
    rw [map_state_compProd_comap J' η hE, hObsE]
  have hFst : P.map Prod.fst = J' := Measure.fst_compProd _ _
  have hOldG : P.map (fun p => ((E p.1).1, p.2)) = (σ j).prod (gam n 1) := by
    let D (p : (O j × V n) × V n) := (p.1.1, p.2)
    have hD : Measurable D := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    change P.map (D ∘ out) = _
    rw [← Measure.map_map hD hout, hOut]
    exact relayProbeInnovation_draw_oldHistory_law (σ j) χ η hGaussian
  have hG : P.map G = gam n 1 := by
    let W (p : Ω (j + 1) × V n) := ((E p.1).1, p.2)
    have hW : Measurable W := ((measurable_fst.comp hE).comp measurable_fst).prodMk
      measurable_snd
    change P.map (Prod.snd ∘ W) = _
    rw [← Measure.map_map measurable_snd hW, hOldG, Measure.map_snd_prod, measure_univ,
      one_smul]
  have iG : Integrable (fun p => nsq (G p)) P :=
    (integrable_map_measure measurable_nsq.aestronglyMeasurable measurable_snd.aemeasurable).1
      (hG.symm ▸ integrable_nsq_gam_one)
  have hX : Measurable X := hZ (j + 1)
  have iX : Integrable (fun p => nsq (X p)) J' := by
    let W (p : Ω (j + 1)) := (p.1, p.2.1)
    let Y (p : Fin M × V n × V n) := ((p.1, c.J S p), c.Z S p)
    have hW : Measurable W := measurable_fst.prodMk hX
    have hY : Measurable Y := hρ.prodMk (c.measurable_Z S)
    have hLaw : J'.map W = (priorLaw n π).map Y := by
      rw [relayProbeHistoryStateJoint_map_input ρ κ u, c.relaySlice_jointLaw_prior S π]
    have hG : Measurable (fun p : F × V n => nsq p.2) := measurable_nsq.comp measurable_snd
    have hi := (integrable_map_measure hG.aestronglyMeasurable hY.aemeasurable).2
      (c.relay_output_sq_integrable_prior S π)
    exact (integrable_map_measure hG.aestronglyMeasurable hW.aemeasurable).1 (hLaw.symm ▸ hi)
  obtain ⟨_, iResidual0, eRisk0⟩ := c.relayProbeHistory_residual_prior hinj S j hu.le π
  obtain ⟨_, iResidual1, eRisk1⟩ :=
    c.relayProbeHistory_residual_prior hinj S (j + 1) hu.le π
  obtain ⟨iA, hSignal⟩ := relayProbeHistory_centered_fresh_moments ρ κ u (hm j) iResidual0
  let τ (p : Ω (j + 1)) : Ω j := (p.1, p.2.1, fun i => p.2.2 i.succ)
  have hτ : Measurable τ := measurable_fst.prodMk (hX.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp
      (measurable_snd.comp measurable_snd)))
  have hτLaw : J'.map τ = J j := relayProbeHistoryStateJoint_map_tail ρ κ u
  have hTail (p : Ω (j + 1)) : (E p).1 = obs j (τ p) := by
    change (p.1, ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0)
      p.2.2).2) = (p.1, fun i : Fin j => p.2.2 i.succ)
    simp [MeasurableEquiv.piFinSuccAbove] <;> rfl
  have hErr (p : Ω (j + 1)) : X p - oldMean p = Z j (τ p) - m j (obs j (τ p)) := by
    change X p - m j (E p).1 = _
    rw [hTail]
  let residual (p : Ω j) := nsq (Z j p - m j (obs j p))
  have hres : Measurable residual := measurable_nsq.comp ((hZ j).sub ((hm j).comp (hObs j)))
  have iPrev : Integrable (fun p => nsq (X p - oldMean p)) J' := by
    simp_rw [hErr]
    exact (integrable_map_measure hres.aestronglyMeasurable hτ.aemeasurable).1
      (hτLaw.symm ▸ iResidual0)
  have hRiskPrev : (1 / (n : ℝ)) * (∫ p, nsq (X p - oldMean p) ∂J') = V₀ := by
    simp_rw [hErr]
    rw [← integral_map hτ.aemeasurable hres.aestronglyMeasurable, hτLaw]
    exact eRisk0
  have hRiskCurr : (1 / (n : ℝ)) * (∫ p, nsq (X p - newMean p) ∂J') = V₁ := eRisk1
  let ambient : MeasurableSpace (Ω (j + 1)) := Prod.instMeasurableSpace
  let visible : MeasurableSpace (O (j + 1)) := Prod.instMeasurableSpace
  let ℱ : MeasurableSpace (Ω (j + 1)) := visible.comap (obs (j + 1))
  letI : MeasurableSpace (Ω (j + 1)) := ambient
  have hℱ : ℱ ≤ ambient :=
    @Measurable.comap_le (Ω (j + 1)) (O (j + 1)) ambient visible (obs (j + 1)) (hObs (j + 1))
  have hObsℱ : @Measurable (Ω (j + 1)) (O (j + 1)) ℱ visible (obs (j + 1)) :=
    @comap_measurable (Ω (j + 1)) (O (j + 1)) visible (obs (j + 1))
  have hPrevℱ : @Measurable (Ω (j + 1)) (V n) ℱ _ oldMean :=
    ((hm j).comp (measurable_fst.comp e.measurable)).comp hObsℱ
  have hCurrℱ : @Measurable (Ω (j + 1)) (V n) ℱ _ newMean := (hm (j + 1)).comp hObsℱ
  have hAℱ : @Measurable (Ω (j + 1)) (V n) ℱ _ A :=
    (measurable_snd.comp e.measurable).comp hObsℱ
  have hPrev : Measurable oldMean := hPrevℱ.mono hℱ le_rfl
  have hCurr : Measurable newMean := hCurrℱ.mono hℱ le_rfl
  have hA : Measurable A := hAℱ.mono hℱ le_rfl
  have hEnc : StronglyMeasurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hLp : MemLp (fun p => enc (X p)) 2 J' := by
    apply (memLp_two_iff_integrable_sq_norm
      (hEnc.comp_measurable hX).aestronglyMeasurable).2
    exact iX.congr (ae_of_all _ fun p => (hNorm (X p)).symm)
  have hMean : (enc ∘ newMean) =ᵐ[J'] J'[enc ∘ X | ℱ] :=
    (relayProbeHistoryState_condExp_all ρ κ (j + 1) hu.le hEnc
      (hLp.integrable (by norm_num))).symm
  obtain ⟨iD, iDA, hDiff, hCov⟩ := relayProbeTransport_projection_data
    (mΩ := ambient) (μ := J') (Z := X) (prev := oldMean) (curr := newMean) (A := A) hℱ hX
    hPrevℱ hCurrℱ hAℱ hMean iX iPrev iResidual1 iA
  let D (p : Ω (j + 1)) := newMean p - oldMean p
  have hD : Measurable D := hCurr.sub hPrev
  have hDiff' : (1 / (n : ℝ)) * (∫ p, nsq (D p) ∂J') = V₀ - V₁ := by
    rw [hDiff, mul_sub, hRiskPrev, hRiskCurr]
  have hSignal' : (∫ p : Ω (j + 1), dot (X p - oldMean p) (A p) ∂J') =
      u * ∫ p : Ω j, residual p ∂(J j) := hSignal
  have hRisk0 : (1 / (n : ℝ)) * (∫ p : Ω j, residual p ∂(J j)) = V₀ := eRisk0
  have hCov' : (1 / (n : ℝ)) * (∫ p, dot (D p) (A p) ∂J') = u * V₀ := by
    calc
      _ = u * ((1 / (n : ℝ)) * (∫ p : Ω j, residual p ∂(J j))) := by
        rw [hCov, hSignal']
        ring
      _ = _ := congrArg (u * ·) hRisk0
  have iOld : Integrable (fun p => nsq (oldMean p)) J' :=
    (integrable_square_sub hX (hX.sub hPrev) iX iPrev).congr
      (ae_of_all _ fun p => by
        change nsq (X p - (X p - oldMean p)) = nsq (oldMean p)
        rw [sub_sub_cancel])
  have iNew : Integrable (fun p => nsq (newMean p)) J' :=
    (integrable_square_sub hX (hX.sub hCurr) iX iResidual1).congr
      (ae_of_all _ fun p => by
        change nsq (X p - (X p - newMean p)) = nsq (newMean p)
        rw [sub_sub_cancel])
  have hGaussOld : P.map (fun p => (oldMean p.1, G p)) =
      (P.map (oldMean ∘ Prod.fst)).prod (gam n 1) := by
    let W (p : Ω (j + 1) × V n) := ((E p.1).1, p.2)
    let L := Prod.map (m j) (id : V n → V n)
    have hW : Measurable W := ((measurable_fst.comp hE).comp measurable_fst).prodMk
      measurable_snd
    have hL : Measurable L := ((hm j).comp measurable_fst).prodMk measurable_snd
    have hOld : (σ j).map (m j) = J'.map oldMean := by
      calc
        _ = ((P.map W).map Prod.fst).map (m j) := by rw [hOldG]; simp [Measure.map_fst_prod]
        _ = J'.map oldMean := by
          rw [Measure.map_map measurable_fst hW, Measure.map_map (hm j) (measurable_fst.comp hW)]
          change P.map (oldMean ∘ Prod.fst) = _
          rw [← Measure.map_map hPrev measurable_fst, hFst]
    change P.map (L ∘ W) = _
    rw [← Measure.map_map hL hW, hOldG, ← Measure.map_prod_map _ _ (hm j) measurable_id,
      Measure.map_id, hOld, ← Measure.map_map hPrev measurable_fst, hFst]
  have hcond : J'.map (fun p => (obs (j + 1) p, X p)) = σ (j + 1) ⊗ₘ Q (j + 1) := by
    let U (p : Ω (j + 1)) := (obs (j + 1) p, X p)
    have hU : Measurable U := (hObs (j + 1)).prodMk hX
    have hU₁ : (J'.map U).fst = σ (j + 1) := by
      change (J'.map U).map Prod.fst = _
      rw [Measure.map_map measurable_fst hU] <;> rfl
    rw [← hU₁]
    exact relayProbeHistoryStateJoint_eq_posterior_all ρ κ (j + 1) hu.le
  let U := η.comap e e.measurable
  have hKeq : U.comap (obs (j + 1)) (hObs (j + 1)) = K := by
    apply Kernel.ext
    intro p
    rfl
  have hMeanG : (∫ p, dot (X p.1) (G p) ∂P) =
      ∫ p, dot (newMean p.1) (G p) ∂P := by
    have h := relayProbeCoupledDraw_correlation_mean J' (hObs (j + 1)) hX
      (Q (j + 1)) U (hm (j + 1)) hcond
      (ae_of_all _ fun o i => (c.relayProbeHistory_mean_coord S (t (j + 1)) o i).1)
      (ae_of_all _ fun o i => (c.relayProbeHistory_mean_coord S (t (j + 1)) o i).2)
      iX iNew (hKeq.symm ▸ iG)
    simpa only [hKeq] using h
  have liftInt {g : Ω (j + 1) → ℝ} (hg : Measurable g) (ig : Integrable g J') :
      Integrable (fun p : Ω (j + 1) × V n => g p.1) P :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).1 (hFst.symm ▸ ig)
  have liftIntegral {g : Ω (j + 1) → ℝ} (hg : Measurable g) :
      (∫ p : Ω (j + 1) × V n, g p.1 ∂P) = ∫ p, g p ∂J' := by
    rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, hFst]
  have iOld' := liftInt (measurable_nsq.comp hPrev) iOld
  have iNew' := liftInt (measurable_nsq.comp hCurr) iNew
  have hOld0 : ∫ p, dot (oldMean p.1) (G p) ∂P = 0 :=
    integral_dot_eq_zero_of_gaussian_product (hPrev.comp measurable_fst) measurable_snd
      iOld' hGaussOld
  have hOrtho : (∫ p, dot (X p.1) (G p) ∂P) = ∫ p, dot (D p.1) (G p) ∂P := by
    have hLinear : (∫ p, dot (D p.1) (G p) ∂P) =
        (∫ p, dot (newMean p.1) (G p) ∂P) - ∫ p, dot (oldMean p.1) (G p) ∂P :=
      integral_dot_sub_left_of_square (hCurr.comp measurable_fst) (hPrev.comp measurable_fst)
        measurable_snd iNew' iOld' iG
    rw [hLinear, hOld0, sub_zero]
    exact hMeanG
  have iE : Integrable (fun p => nsq (A p.1 - G p)) P :=
    (integrable_map_measure hcost.aestronglyMeasurable hout.aemeasurable).1 (hOut.symm ▸ hCostInt)
  have hCost' : (1 / (n : ℝ)) * (∫ p, nsq (A p.1 - G p) ∂P) ≤ u ^ 2 * (V₀ - V₁) := by
    rw [← integral_map hout.aemeasurable hcost.aestronglyMeasurable, hOut]
    exact hCost
  have hΔ : 0 < u ^ 2 := sq_pos_of_pos hu
  have hOrder : V₁ ≤ V₀ := by
    have hnn : 0 ≤ (1 / (n : ℝ)) * (∫ p, nsq (D p) ∂J') :=
      mul_nonneg (by positivity) (integral_nonneg fun p => nsq_nonneg (D p))
    rw [hDiff'] at hnn
    exact sub_nonneg.mp hnn
  have hLiftCov : (∫ p : Ω (j + 1) × V n, dot (D p.1) (A p.1) ∂P) =
      ∫ p : Ω (j + 1), dot (D p) (A p) ∂J' :=
    liftIntegral (g := fun p => dot (D p) (A p)) (measurable_dot.comp (hD.prodMk hA))
  have hLiftRisk : (∫ p : Ω (j + 1) × V n, nsq (D p.1) ∂P) =
      ∫ p : Ω (j + 1), nsq (D p) ∂J' :=
    liftIntegral (g := fun p => nsq (D p)) (measurable_nsq.comp hD)
  have hFinalCov : (1 / (n : ℝ)) * (∫ p : Ω (j + 1) × V n, dot (D p.1) (A p.1) ∂P) =
      Real.sqrt (u ^ 2) * V₀ := by
    rw [hLiftCov, hCov', Real.sqrt_sq hu.le]
  have hFinalRisk : (1 / (n : ℝ)) * (∫ p : Ω (j + 1) × V n, nsq (D p.1) ∂P) =
      V₀ - V₁ := by
    rw [hLiftRisk, hDiff']
  have hStepCovariance := relayProbeTransport_step_correlation hn hΔ hOrder
    (hD.comp measurable_fst) (hA.comp measurable_fst) measurable_snd
    (liftInt (measurable_nsq.comp hD) iD) iE
    (liftInt (measurable_dot.comp (hD.prodMk hA)) iDA) hOrtho hFinalCov hFinalRisk hCost'
  rw [Real.sqrt_sq hu.le] at hStepCovariance
  exact ⟨η, hη, hGaussian, hStepCovariance⟩

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
