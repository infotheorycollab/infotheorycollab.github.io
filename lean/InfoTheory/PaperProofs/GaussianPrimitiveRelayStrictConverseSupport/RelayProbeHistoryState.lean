import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryPosterior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorLaw

/-! The actual Gaussian history and posterior for the relay channel under any finite prior. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Apply a conditionally independent probe history to each input in the state and input law. -/
noncomputable def relayProbeHistoryStateJoint {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure F) (κ : Kernel F (V n)) (j : ℕ) (u : ℝ) :
    Measure (F × V n × (Fin j → V n)) :=
  ((ρ ⊗ₘ κ).prod (relayProbeHistoryNoise n j)).map
    (fun p => (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i))

theorem relayProbeHistoryStateJoint_eq_compProd {F : Type*} [MeasurableSpace F] {n : ℕ}
    [Countable F] [MeasurableSingletonClass F] (ρ : Measure F) [IsProbabilityMeasure ρ]
    (κ : Kernel F (V n)) [IsMarkovKernel κ] (j : ℕ) (u : ℝ) :
    relayProbeHistoryStateJoint ρ κ j u =
      ρ ⊗ₘ Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u) := by
  let N := relayProbeHistoryNoise n j
  let R := Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u)
  let T (p : (F × V n) × (Fin j → V n)) := (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
  let U (p : V n × (Fin j → V n)) := (p.1, fun i => u • p.1 + p.2 i)
  have hU : Measurable U := measurable_relayProbeHistoryShift u
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    (hU.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  haveI : IsMarkovKernel R := ⟨fun f =>
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance⟩
  change (((ρ ⊗ₘ κ).prod N).map T) = ρ ⊗ₘ R
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have hGT : Measurable (fun p => G (T p)) := hG.comp hT
  have hInner : Measurable (fun q : F × V n => ∫⁻ a, G (q.1, q.2, fun i => u • q.2 + a i) ∂N) :=
    hGT.lintegral_prod_right'
  rw [lintegral_map hG hT, lintegral_prod _ hGT.aemeasurable,
    Measure.lintegral_compProd hInner, Measure.lintegral_compProd hG]
  refine lintegral_congr fun f => ?_
  have hGf : Measurable (fun p : V n × (Fin j → V n) => G (f, p)) := hG.comp measurable_prodMk_left
  have hGU : Measurable (fun p => G (f, U p)) := hGf.comp hU
  change _ = ∫⁻ p, G (f, p) ∂(((κ f).prod N).map U)
  rw [lintegral_map hGf hU, lintegral_prod _ hGU.aemeasurable]

/-- Conditional posterior of the source under the old relay state and its probe history. -/
noncomputable def relayProbeHistoryStatePosterior {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ}
    (κ : Kernel F (V n)) [IsMarkovKernel κ] (t : ℝ) :
    Kernel (F × (Fin j → V n)) (V n) where
  toFun a := relayProbeHistoryPosterior (κ a.1) t a.2
  measurable' := measurable_from_prod_countable_right fun f =>
    (relayProbeHistoryPosterior (κ f) t).measurable

instance {F : Type*} [MeasurableSpace F] [Countable F] [MeasurableSingletonClass F] {n j : ℕ}
    (κ : Kernel F (V n)) [IsMarkovKernel κ] (t : ℝ) :
    IsMarkovKernel (relayProbeHistoryStatePosterior (j := j) κ t) := ⟨fun a => by
  change IsProbabilityMeasure (relayProbeHistoryPosterior (κ a.1) t a.2)
  infer_instance⟩

/-- The joint law of the input and history disintegrates over the actual state and
history distribution, using the probe posterior for that relay cell. -/
theorem relayProbeHistoryStateJoint_eq_posterior {F : Type*} [MeasurableSpace F] {n j : ℕ}
    [Countable F] [MeasurableSingletonClass F] (hj : 0 < j)
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) :
    let T := fun p : F × V n × (Fin j → V n) => ((p.1, p.2.2), p.2.1)
    let J := (relayProbeHistoryStateJoint ρ κ j u).map T
    J = J.fst ⊗ₘ relayProbeHistoryStatePosterior κ t := by
  let O := Fin j → V n
  let K := Kernel.ofFunOfCountable (fun f => (relayProbeHistoryJoint j (κ f) u).map Prod.snd)
  let G := Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u)
  let R := relayProbeHistoryStatePosterior (j := j) κ t
  let J₀ := relayProbeHistoryStateJoint ρ κ j u
  let T (p : F × V n × O) := ((p.1, p.2.2), p.2.1)
  let U := Prod.map (id : F → F) (Prod.swap : V n × O → O × V n)
  let A : (F × O) × V n ≃ᵐ F × O × V n := MeasurableEquiv.prodAssoc
  have hU : Measurable U := measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  have hUs : Measurable (Prod.swap : V n × O → O × V n) := measurable_swap
  have hT : T = A.symm ∘ U := by funext p; rfl
  have hKProb (f : F) : IsProbabilityMeasure (relayProbeHistoryJoint j (κ f) u) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_relayProbeHistoryShift u).aemeasurable).2
      inferInstance
  haveI : IsMarkovKernel G := ⟨hKProb⟩
  haveI : IsMarkovKernel K := ⟨fun f => by
    haveI := hKProb f
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance⟩
  have hKR : K ⊗ₖ R = G.map Prod.swap := by
    ext f s hs
    rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.map_apply _ hUs]
    have hSect : Kernel.sectR R f = relayProbeHistoryPosterior (κ f) t := by
      ext a q hq
      rfl
    rw [hSect]
    change (((relayProbeHistoryJoint j (κ f) u).map Prod.snd) ⊗ₘ
      relayProbeHistoryPosterior (κ f) t) s =
        ((relayProbeHistoryJoint j (κ f) u).map Prod.swap) s
    rw [relayProbeHistoryMarg_eq_withDensity hj (κ f) hu,
      ← relayProbeHistoryJoint_swap_eq_posterior hj (κ f) hu]
  have hJ : J₀.map T = (ρ ⊗ₘ K) ⊗ₘ R := by
    change (relayProbeHistoryStateJoint ρ κ j u).map T = _
    rw [hT, ← Measure.map_map A.symm.measurable hU, relayProbeHistoryStateJoint_eq_compProd,
      ← Measure.compProd_map hUs, ← hKR, Measure.compProd_assoc]
  change J₀.map T = (J₀.map T).fst ⊗ₘ R
  rw [hJ, Measure.fst_compProd]

namespace RelayCode

/-- The finite history built with independent noise on the actual relay probability
space has the conditional relay-state history law. -/
theorem relayProbeHistoryJoint_prior {n M K : ℕ} (c : RelayCode n M K)
    [NeZero M] [NeZero K] (S u : ℝ) (j : ℕ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    (μ.prod (relayProbeHistoryNoise n j)).map
      (fun p => ((p.1.1, c.J S p.1), c.Z S p.1, fun i => u • c.Z S p.1 + p.2 i)) =
      relayProbeHistoryStateJoint ρ (c.relaySliceKernel S) j u := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let N := relayProbeHistoryNoise n j
  let Q (p : Fin M × V n × V n) := ((p.1, c.J S p), c.Z S p)
  let T (p : ((Fin M × Fin K) × V n) × (Fin j → V n)) :=
    (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
  have hQ : Measurable Q := (measurable_fst.prodMk (c.measurable_J S)).prodMk (c.measurable_Z S)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_relayProbeHistoryShift u).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hQI : Measurable (Prod.map Q (id : (Fin j → V n) → Fin j → V n)) :=
    (hQ.comp measurable_fst).prodMk measurable_snd
  have hMap : (μ.prod N).map (Prod.map Q id) = (ρ ⊗ₘ c.relaySliceKernel S).prod N := by
    rw [← Measure.map_prod_map _ _ hQ measurable_id, Measure.map_id, c.relaySlice_jointLaw_prior S π]
  change (μ.prod N).map (T ∘ Prod.map Q id) = _
  rw [← Measure.map_map hT hQI, hMap]
  rfl

end RelayCode

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
