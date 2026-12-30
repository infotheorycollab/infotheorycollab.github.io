import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateStatistics
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateExtension
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationUpdate

/-! The independent Gaussian family grows by one draw at each relay history step. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Reparametrize the longer relay history by the shorter history and its centered
innovation. Both maps preserve the original finite relay state. -/
noncomputable def relayProbeStateHistoryCenteredEquiv {F : Type*} [MeasurableSpace F]
    {n j : ℕ} {m : F × (Fin j → V n) → V n} (hm : Measurable m) (u : ℝ) :
    (F × (Fin (j + 1) → V n)) ≃ᵐ ((F × (Fin j → V n)) × V n) :=
  let e : (Fin (j + 1) → V n) ≃ᵐ V n × (Fin j → V n) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => V n) 0
  let old (p : F × (Fin (j + 1) → V n)) := (p.1, (e p.2).2)
  have hOld : Measurable old := measurable_fst.prodMk
    (measurable_snd.comp (e.measurable.comp measurable_snd))
  let E (p : F × (Fin (j + 1) → V n)) :=
    (old p, (e p.2).1 - u • m (old p))
  let I (p : (F × (Fin j → V n)) × V n) :=
    (p.1.1, e.symm (p.2 + u • m p.1, p.1.2))
  { toEquiv :=
      { toFun := E
        invFun := I
        left_inv := fun p => by
          change (p.1, e.symm ((e p.2).1 - u • m (old p) + u • m (old p), (e p.2).2)) = p
          rw [sub_add_cancel, Prod.eta, e.symm_apply_apply]
        right_inv := fun p => by
          change ((p.1.1, (e (e.symm (p.2 + u • m p.1, p.1.2))).2),
            (e (e.symm (p.2 + u • m p.1, p.1.2))).1 -
              u • m (p.1.1, (e (e.symm (p.2 + u • m p.1, p.1.2))).2)) = p
          rw [e.apply_symm_apply]
          simp [add_sub_cancel_right, Prod.eta] }
    measurable_toFun := hOld.prodMk
      ((measurable_fst.comp (e.measurable.comp measurable_snd)).sub
        ((measurable_const (a := u)).smul (hm.comp hOld)))
    measurable_invFun := (measurable_fst.comp measurable_fst).prodMk (e.symm.measurable.comp
      ((measurable_snd.add ((measurable_const (a := u)).smul (hm.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst))) }

/-- Adding any probe history preserves the joint law of the old relay state
and its input. -/
theorem relayProbeHistoryStateJoint_map_input {F : Type*} [MeasurableSpace F] {n j : ℕ}
    (ρ : Measure F) (κ : Kernel F (V n)) (u : ℝ) :
    (relayProbeHistoryStateJoint ρ κ j u).map (fun p => (p.1, p.2.1)) = ρ ⊗ₘ κ := by
  let T (p : (F × V n) × (Fin j → V n)) := (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
  let A (p : F × V n × (Fin j → V n)) := (p.1, p.2.1)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_relayProbeHistoryShift u).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hA : Measurable A := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  change (((ρ ⊗ₘ κ).prod (relayProbeHistoryNoise n j)).map T).map A = _
  rw [Measure.map_map hA hT]
  change ((ρ ⊗ₘ κ).prod (relayProbeHistoryNoise n j)).map Prod.fst = _
  simp [Measure.map_fst_prod]

/-- The physical next history, expressed as the previous history and centered
innovation, has the distribution needed for the coupling update. -/
theorem relayProbeHistoryState_transition_innovation {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {u : ℝ} (hu : 0 ≤ u)
    {m : F × (Fin j → V n) → V n} (hm : Measurable m) :
    let σ (k : ℕ) : Measure (F × (Fin k → V n)) :=
      (relayProbeHistoryStateJoint ρ κ k u).map (fun p => (p.1, p.2.2))
    (σ (j + 1)).map (relayProbeStateHistoryCenteredEquiv hm u) =
      σ j ⊗ₘ relayProbeInnovationKernel
        (relayProbeHistoryStatePosterior κ ((j : ℝ) * u ^ 2)) m u := by
  let H := Fin j → V n
  let H' := Fin (j + 1) → V n
  let J := relayProbeHistoryStateJoint ρ κ j u
  let J' := relayProbeHistoryStateJoint ρ κ (j + 1) u
  let U (p : F × V n × H) := ((p.1, p.2.2), p.2.1)
  let A (p : F × V n × H') := (p.1, p.2.2)
  let B (p : F × V n × H) := (p.1, p.2.2)
  let E := relayProbeStateHistoryCenteredEquiv hm u
  have hU : Measurable U := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  have hA : Measurable A := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hFst : (J.map U).fst = J.map B := by
    change (J.map U).map Prod.fst = _
    rw [Measure.map_map measurable_fst hU] <;> rfl
  change (J'.map A).map E = J.map B ⊗ₘ _
  rw [Measure.map_map E.measurable hA, ← hFst]
  exact relayProbeHistoryStateJoint_innovation ρ κ hu hm

/-- Appending a conditional innovation coupling preserves the joint law of the old
draws and adds an independent Gaussian, under the reparametrized next-state law. -/
theorem relayProbeInnovation_independent_history_step {F H S O : Type*}
    [MeasurableSpace F] [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace O]
    {n : ℕ} (σ : Measure O) [IsProbabilityMeasure σ]
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (e : O ≃ᵐ F × V n) (hE : σ.map e = ρ ⊗ₘ κ)
    (χ : Kernel F H) [IsMarkovKernel χ]
    (η : Kernel (F × V n) (V n)) [IsMarkovKernel η]
    (hGaussian : ∀ᵐ f ∂ρ, (κ f).bind (fun a => η (f, a)) = gam n 1)
    {s : F → S} (hs : Measurable s)
    (τ : Measure S) [IsProbabilityMeasure τ] (ν : Measure H) [IsProbabilityMeasure ν]
    (hOld : (ρ ⊗ₘ χ).map (fun p => (s p.1, p.2)) = τ.prod ν) :
    let I := χ.comap Prod.fst measurable_fst ×ₖ η
    (σ ⊗ₘ I.comap e e.measurable).map
        (fun p => ((s (e p.1).1, p.2.1), p.2.2)) =
      (τ.prod ν).prod (gam n 1) := by
  let I := χ.comap Prod.fst measurable_fst ×ₖ η
  let T (p : (F × V n) × (H × V n)) := ((p.1.1, p.2.1), p.2.2)
  let oldState (p : F × H) := (s p.1, p.2)
  let R := Prod.map oldState (id : V n → V n)
  let E := Prod.map (e : O → F × V n) (id : H × V n → H × V n)
  have hT : Measurable T :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hV : Measurable oldState := (hs.comp measurable_fst).prodMk measurable_snd
  have hR : Measurable R := (hV.comp measurable_fst).prodMk measurable_snd
  have hEI : Measurable E := (e.measurable.comp measurable_fst).prodMk measurable_snd
  have hMap : (σ ⊗ₘ I.comap e e.measurable).map E = (ρ ⊗ₘ κ) ⊗ₘ I := by
    rw [map_state_compProd_comap σ I e.measurable, hE]
  change (σ ⊗ₘ I.comap e e.measurable).map (R ∘ T ∘ E) = _
  rw [← Measure.map_map hR (hT.comp hEI), ← Measure.map_map hT hEI, hMap,
    relayProbeInnovation_coupled_product ρ χ κ η hGaussian]
  change ((ρ ⊗ₘ χ).prod (gam n 1)).map (Prod.map oldState id) = _
  rw [← Measure.map_prod_map _ _ hV measurable_id, Measure.map_id, hOld]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
