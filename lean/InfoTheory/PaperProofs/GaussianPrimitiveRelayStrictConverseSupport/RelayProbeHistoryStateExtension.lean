import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateZero
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryExtension
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovation

/-! The actual state and innovation law between consecutive Gaussian probe histories. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The longer state history can be realized by adding one independent noise draw
to the shorter state history. -/
theorem relayProbeHistoryStateJoint_succ {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ] (u : ℝ) :
    ((relayProbeHistoryStateJoint ρ κ j u).prod (gam n 1)).map
        (fun p => (p.1.1, p.1.2.1, relayProbeHistoryCons (u • p.1.2.1 + p.2) p.1.2.2)) =
      relayProbeHistoryStateJoint ρ κ (j + 1) u := by
  let H := Fin j → V n
  let H' := Fin (j + 1) → V n
  let γ := gam n 1
  let K := Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u)
  let K' := Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint (j + 1) (κ f) u)
  let e : H' ≃ᵐ V n × H := MeasurableEquiv.piFinSuccAbove (fun _ => V n) 0
  let D (p : (V n × H) × V n) := (p.1.1, relayProbeHistoryCons (u • p.1.1 + p.2) p.1.2)
  let W (p : (F × V n × H) × V n) := (p.1.1, D (p.1.2, p.2))
  have hD : Measurable D :=
    (measurable_fst.comp measurable_fst).prodMk (e.symm.measurable.comp
      ((((measurable_const (a := u)).smul (measurable_fst.comp measurable_fst)).add
        measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk
    (hD.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  haveI : IsMarkovKernel K := ⟨fun f => by
    change IsProbabilityMeasure (relayProbeHistoryJoint j (κ f) u)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
  haveI : IsMarkovKernel K' := ⟨fun f => by
    change IsProbabilityMeasure (relayProbeHistoryJoint (j + 1) (κ f) u)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
  change ((relayProbeHistoryStateJoint ρ κ j u).prod γ).map W =
    relayProbeHistoryStateJoint ρ κ (j + 1) u
  rw [relayProbeHistoryStateJoint_eq_compProd, relayProbeHistoryStateJoint_eq_compProd]
  change ((ρ ⊗ₘ K).prod γ).map W = ρ ⊗ₘ K'
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  have hLW : Measurable (fun p => L (W p)) := hL.comp hW
  have hInner : Measurable (fun p : F × V n × H => ∫⁻ g, L (W (p, g)) ∂γ) :=
    hLW.lintegral_prod_right'
  rw [lintegral_map hL hW, lintegral_prod _ hLW.aemeasurable,
    Measure.lintegral_compProd hInner, Measure.lintegral_compProd hL]
  refine lintegral_congr fun f => ?_
  have hLf : Measurable (fun q : V n × H' => L (f, q)) := hL.comp measurable_prodMk_left
  have hLfD : Measurable (fun p => L (f, D p)) := hLf.comp hD
  change (∫⁻ q, ∫⁻ g, L (f, D (q, g)) ∂γ ∂(relayProbeHistoryJoint j (κ f) u)) =
    ∫⁻ q, L (f, q) ∂(relayProbeHistoryJoint (j + 1) (κ f) u)
  rw [← lintegral_prod _ hLfD.aemeasurable, ← lintegral_map hLf hD,
    relayProbeHistoryJoint_succ (κ f) u]

/-- Extracting the shorter history and centering the next observation in the
longer history gives the conditional innovation kernel on the shorter history. -/
theorem relayProbeHistoryStateJoint_innovation {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {u : ℝ} (hu : 0 ≤ u)
    {m : F × (Fin j → V n) → V n} (hm : Measurable m) :
    let t := (j : ℝ) * u ^ 2
    let H := Fin j → V n
    let H' := Fin (j + 1) → V n
    let e : H' ≃ᵐ V n × H := MeasurableEquiv.piFinSuccAbove (fun _ => V n) 0
    let U := fun p : F × V n × H => ((p.1, p.2.2), p.2.1)
    let Q := (relayProbeHistoryStateJoint ρ κ j u).map U
    let C := fun p : F × V n × H' =>
      let s := (p.1, (e p.2.2).2)
      (s, (e p.2.2).1 - u • m s)
    (relayProbeHistoryStateJoint ρ κ (j + 1) u).map C =
      Q.fst ⊗ₘ relayProbeInnovationKernel (relayProbeHistoryStatePosterior κ t) m u := by
  let H := Fin j → V n
  let H' := Fin (j + 1) → V n
  let e : H' ≃ᵐ V n × H := MeasurableEquiv.piFinSuccAbove (fun _ => V n) 0
  let t := (j : ℝ) * u ^ 2
  let J := relayProbeHistoryStateJoint ρ κ j u
  let J' := relayProbeHistoryStateJoint ρ κ (j + 1) u
  let U (p : F × V n × H) := ((p.1, p.2.2), p.2.1)
  let Q := J.map U
  let κH := relayProbeHistoryStatePosterior (j := j) κ t
  let C (p : F × V n × H') :=
    let s := (p.1, (e p.2.2).2)
    (s, (e p.2.2).1 - u • m s)
  let W (p : (F × V n × H) × V n) :=
    (p.1.1, p.1.2.1, relayProbeHistoryCons (u • p.1.2.1 + p.2) p.1.2.2)
  let L (p : ((F × H) × V n) × V n) := (p.1.1, u • (p.1.2 - m p.1.1) + p.2)
  let E (p : F × V n × H') := e p.2.2
  let S (p : F × V n × H') := (p.1, (e p.2.2).2)
  have hE : Measurable E := e.measurable.comp (measurable_snd.comp measurable_snd)
  have hS : Measurable S := measurable_fst.prodMk (measurable_snd.comp hE)
  have hC : Measurable C := hS.prodMk ((measurable_fst.comp hE).sub
    (((measurable_const (a := u)).smul (hm.comp hS))))
  have hU : Measurable U := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (e.symm.measurable.comp
      ((((measurable_const (a := u)).smul (measurable_fst.comp
        (measurable_snd.comp measurable_fst))).add measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hL : Measurable L := (measurable_fst.comp measurable_fst).prodMk
    ((((measurable_const (a := u)).smul ((measurable_snd.comp measurable_fst).sub
      (hm.comp (measurable_fst.comp measurable_fst))))).add measurable_snd)
  have hUI : Measurable (Prod.map U (id : V n → V n)) :=
    (hU.comp measurable_fst).prodMk measurable_snd
  have hFn : C ∘ W = L ∘ Prod.map U id := by
    funext p
    change ((p.1.1, (e (e.symm (u • p.1.2.1 + p.2, p.1.2.2))).2),
      (e (e.symm (u • p.1.2.1 + p.2, p.1.2.2))).1 -
        u • m (p.1.1, (e (e.symm (u • p.1.2.1 + p.2, p.1.2.2))).2)) =
      ((p.1.1, p.1.2.2), u • (p.1.2.1 - m (p.1.1, p.1.2.2)) + p.2)
    rw [e.apply_symm_apply, smul_sub]
    congr 1
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hJ : (J.prod (gam n 1)).map W = J' := relayProbeHistoryStateJoint_succ ρ κ u
  have hQ : Q = Q.fst ⊗ₘ κH := relayProbeHistoryStateJoint_eq_posterior_all ρ κ j hu
  haveI : IsProbabilityMeasure Q.fst := by
    haveI : IsProbabilityMeasure J := by
      haveI : IsMarkovKernel
          (Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u)) :=
        ⟨fun f => by
          change IsProbabilityMeasure (relayProbeHistoryJoint j (κ f) u)
          exact (Measure.isProbabilityMeasure_map_iff
            (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
      change IsProbabilityMeasure (relayProbeHistoryStateJoint ρ κ j u)
      rw [relayProbeHistoryStateJoint_eq_compProd]
      infer_instance
    haveI : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  change J'.map C = Q.fst ⊗ₘ relayProbeInnovationKernel κH m u
  calc
    _ = ((J.prod (gam n 1)).map (Prod.map U id)).map L := by
      rw [← hJ, Measure.map_map hC hW, Measure.map_map hL hUI, hFn]
    _ = (Q.prod (gam n 1)).map L := by
      rw [← Measure.map_prod_map J (gam n 1) hU measurable_id, Measure.map_id]
    _ = ((Q.fst ⊗ₘ κH).prod (gam n 1)).map L :=
      congrArg (fun ν : Measure ((F × H) × V n) => (ν.prod (gam n 1)).map L) hQ
    _ = _ := relayProbeInnovation_jointLaw Q.fst κH hm u

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
