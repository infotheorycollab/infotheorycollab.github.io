import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryState
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryEntropy
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeKappa

/-! The posterior entropy of the actual history gives the last transport coupling. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (entropyRelativeTo)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

set_option maxHeartbeats 650000 in
/-- The posterior of the relay observation given the actual state and history has
a measurable density with integrable logarithm. Its conditional entropy is the
single-probe entropy at accumulated SNR, as needed for the last transport draw. -/
theorem relayProbeHistory_entropy_prior [NeZero M] [NeZero K] (hn : 0 < n)
    (S : ℝ) {j : ℕ} (hj : 0 < j) {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let O := (Fin M × Fin K) × (Fin j → V n)
    let U := fun p : (Fin M × Fin K) × V n × (Fin j → V n) => ((p.1, p.2.2), p.2.1)
    let Q := (relayProbeHistoryStateJoint ρ κ j u).map U
    ∃ p : O → V n → ℝ, Measurable (Function.uncurry p) ∧
      (∀ a z, 0 ≤ p a z) ∧
      (∀ a, relayProbeHistoryStatePosterior κ t a =
        volume.withDensity (fun z => ENNReal.ofReal (p a z))) ∧
      Integrable (fun q => Real.log (p q.1 q.2)) Q ∧
      -(1 / (n : ℝ)) * (∫ q, Real.log (p q.1 q.2) ∂Q) =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * c.relayProbeInitialEntropyPower S π) -
          c.relayProbeInformation_prior S t π / 2 := by
  let F := Fin M × Fin K
  let H := Fin j → V n
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let U (p : F × V n × H) := ((p.1, p.2.2), p.2.1)
  let J := relayProbeHistoryStateJoint ρ κ j u
  let Q := J.map U
  let K₀ := Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u)
  let d (f : F) (z : V n) := ENNReal.ofReal (c.relaySliceDensity S f.1 f.2 z)
  let p (a : F × H) (z : V n) :=
    (d a.1 z * awgnPosteriorRatio (κ a.1) t (relayProbeHistoryStatistic a.2) z).toReal
  let P (f : F) := (awgnJoint (κ f) t).map Prod.swap
  let R (f : F) := (awgnMarg (κ f) t).prod (volume : Measure (V n))
  let g (q : (F × H) × V n) := Real.log (p q.1 q.2)
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  have hU : Measurable U := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  haveI : IsMarkovKernel K₀ := ⟨fun f => by
    change IsProbabilityMeasure (relayProbeHistoryJoint j (κ f) u)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
  have hJ : J = ρ ⊗ₘ K₀ := relayProbeHistoryStateJoint_eq_compProd ρ κ j u
  have hd (f : F) : Measurable (d f) :=
    (c.measurable_relaySliceDensity S f.1 f.2).ennreal_ofReal
  have hdLaw (f : F) : κ f = volume.withDensity (d f) := rfl
  have hPCell (f : F) : Measurable (fun q : H × V n => p (f, q.1) q.2) ∧
      (∀ a z, 0 ≤ p (f, a) z) ∧
      (∀ a, relayProbeHistoryPosterior (κ f) t a =
        volume.withDensity (fun z => ENNReal.ofReal (p (f, a) z))) :=
    relayProbeHistory_posteriorDensity (κ f) t (hd f) (fun _ => ENNReal.ofReal_ne_top) (hdLaw f)
  have hP : Measurable (Function.uncurry p) := by
    let E : (F × H) × V n ≃ᵐ F × H × V n := MeasurableEquiv.prodAssoc
    let g (q : F × H × V n) := p (q.1, q.2.1) q.2.2
    have hP₀ : Measurable g :=
      measurable_from_prod_countable_right (f := g) fun f => (hPCell f).1
    change Measurable (g ∘ E)
    exact hP₀.comp E.measurable
  have hg : Measurable g := hP.log
  have hLogCell (f : F) :
      Integrable (fun q : H × V n => Real.log (p (f, q.1) q.2))
        ((relayProbeHistoryJoint j (κ f) u).map Prod.swap) ∧
      (∫ q : H × V n, Real.log (p (f, q.1) q.2) ∂((relayProbeHistoryJoint j (κ f) u).map Prod.swap)) =
        ∫ q, llr (P f) (R f) q ∂(P f) :=
    relayProbeHistory_posteriorLog_eq hj (κ f) hu (hd f) (hdLaw f)
      (c.relaySlice_sq_integrable S f) (c.relaySlice_llr_volume_integrable S f)
  have hGLaw : Integrable (fun q => g (U q)) (ρ ⊗ₘ K₀) := by
    have hMeas : Measurable (fun q => g (U q)) := hg.comp hU
    refine (Measure.integrable_compProd_iff hMeas.aestronglyMeasurable).2 ⟨?_, Integrable.of_finite⟩
    refine ae_of_all _ fun f => ?_
    have hf : Measurable (fun q : H × V n => Real.log (p (f, q.1) q.2)) := (hPCell f).1.log
    exact (integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable).1 (hLogCell f).1
  have hG : Integrable g Q := by
    rw [show Q = (ρ ⊗ₘ K₀).map U by rw [← hJ]]
    exact (integrable_map_measure hg.aestronglyMeasurable hU.aemeasurable).2 hGLaw
  have hAverage : (∫ q, g q ∂Q) = -∫ f, entropyRelativeTo (P f) (R f) ∂ρ := by
    change (∫ q, g q ∂(J.map U)) = _
    rw [integral_map hU.aemeasurable hg.aestronglyMeasurable, hJ,
      Measure.integral_compProd hGLaw, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    have hf : Measurable (fun q : H × V n => Real.log (p (f, q.1) q.2)) := (hPCell f).1.log
    change (∫ q : V n × H, Real.log (p (f, q.2) q.1) ∂(relayProbeHistoryJoint j (κ f) u)) =
      -entropyRelativeTo (P f) (R f)
    calc
      _ = ∫ q : H × V n, Real.log (p (f, q.1) q.2)
          ∂((relayProbeHistoryJoint j (κ f) u).map Prod.swap) :=
        (integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := (hLogCell f).2.trans (by simp [entropyRelativeTo])
  refine ⟨p, hP, fun a z => (hPCell a.1).2.1 a.2 z, fun a => (hPCell a.1).2.2 a.2, hG, ?_⟩
  change -(1 / (n : ℝ)) * (∫ q, g q ∂Q) = _
  rw [hAverage, mul_neg, neg_mul, neg_neg]
  exact c.relayProbe_normalized_conditionalEntropy hn S t π

/-- The final conditional transport coupling has the entropy-power correlation
after the full Gaussian probe history. Its draw is standard given the history. -/
theorem relayProbeHistory_finalCoupling [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hn : 0 < n)
    (S : ℝ) {j : ℕ} (hj : 0 < j) {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    let O := (Fin M × Fin K) × (Fin j → V n)
    let U := fun p : (Fin M × Fin K) × V n × (Fin j → V n) => ((p.1, p.2.2), p.2.1)
    let Q := (relayProbeHistoryStateJoint ρ κ j u).map U
    ∃ (η : Kernel (O × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ a ∂Q.fst, (relayProbeHistoryStatePosterior κ t a).bind
        (fun z => η (a, z)) = gam n 1) ∧
      Real.sqrt (c.relayProbeInitialEntropyPower S π *
        Real.exp (-c.relayProbeInformation_prior S t π)) ≤
        (1 / (n : ℝ)) * ∫ z, dot z.1.2 z.2 ∂(Q ⊗ₘ η) := by
  let F := Fin M × Fin K
  let H := Fin j → V n
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  let N := relayProbeHistoryNoise n j
  let U (p : F × V n × H) := ((p.1, p.2.2), p.2.1)
  let Q := (relayProbeHistoryStateJoint ρ κ j u).map U
  let κH := relayProbeHistoryStatePosterior (j := j) κ t
  let Z : Fin M × V n × V n → V n := c.Z S
  let W (p : (Fin M × V n × V n) × H) :=
    ((p.1.1, c.J S p.1), Z p.1, fun i => u • Z p.1 + p.2 i)
  have hZ : Measurable Z := c.measurable_Z S
  have hU : Measurable U := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  have hW : Measurable W := ((measurable_fst.prodMk (c.measurable_J S)).comp measurable_fst).prodMk
    ((measurable_relayProbeHistoryShift u).comp ((hZ.comp measurable_fst).prodMk measurable_snd))
  have hMap : (μ.prod N).map (U ∘ W) = Q := by
    rw [← Measure.map_map hU hW, c.relayProbeHistoryJoint_prior S u j π]
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure Q := by
    rw [← hMap]
    exact (Measure.isProbabilityMeasure_map_iff (hU.comp hW).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure Q.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hDis : Q = Q.fst ⊗ₘ κH := relayProbeHistoryStateJoint_eq_posterior hj ρ κ hu
  obtain ⟨p, hp, hNonneg, hDensity, hLog, hEntropy⟩ := c.relayProbeHistory_entropy_prior hn S hj hu π
  have hSqQ : Integrable (fun p : (F × H) × V n => nsq p.2) Q := by
    rw [← hMap]
    exact (integrable_map_measure (measurable_nsq.comp measurable_snd).aestronglyMeasurable
      (hU.comp hW).aemeasurable).2 ((c.relay_output_sq_integrable_prior S π).comp_fst N)
  have hSq : Integrable (fun z : (F × H) × V n => nsq z.2) (Q.fst ⊗ₘ κH) := hDis ▸ hSqQ
  have hLog' : Integrable (fun z => Real.log (p z.1 z.2)) (Q.fst ⊗ₘ κH) := by
    rw [← hDis]
    exact hLog
  obtain ⟨η, hη, hLaw, hCorr⟩ :=
    lemma_1_conditional hCT hn Q.fst κH hp hNonneg hDensity hSq hLog'
  refine ⟨η, hη, hLaw, ?_⟩
  rw [← hDis, hEntropy] at hCorr
  let C := 2 * Real.pi * Real.exp 1
  let d := c.relayProbeInitialEntropyPower S π
  let L := c.relayProbeInformation_prior S t π
  have hC : 0 < C := by dsimp [C]; positivity
  have hd : 0 < d := Real.exp_pos _
  have hSqrt (x : ℝ) (hx : 0 < x) :
      Real.exp ((1 / 2 : ℝ) * Real.log x) = Real.sqrt x := by
    rw [show (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) by rw [Real.log_sqrt hx.le]; ring,
      Real.exp_log (Real.sqrt_pos.mpr hx)]
  have hExpL : Real.exp (-(L / 2)) = Real.sqrt (Real.exp (-L)) := by
    rw [← hSqrt _ (Real.exp_pos _), Real.log_exp]
    ring_nf
  have hRoot :
      Real.exp ((1 / 2 : ℝ) * Real.log (C * d) - L / 2) / Real.sqrt C =
        Real.sqrt (d * Real.exp (-L)) := by
    rw [sub_eq_add_neg, Real.exp_add, hSqrt _ (mul_pos hC hd), hExpL, Real.sqrt_mul hC.le,
      mul_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hC).ne', ← Real.sqrt_mul hd.le]
  change Real.sqrt (d * Real.exp (-L)) ≤ _
  rw [← hRoot]
  exact hCorr

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
