import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryJoint

/-! Extending an independent Gaussian probe history by one fresh observation. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The first coordinate holds the new probe. The remaining coordinates retain the
previous history in its original order. -/
noncomputable def relayProbeHistoryCons {n j : ℕ} (a : V n) (b : Fin j → V n) :
    Fin (j + 1) → V n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0).symm (a, b)

/-- Adding fresh Gaussian noise to the next observation agrees with sampling the longer
independent noise history at once. The result includes the original input coordinate. -/
theorem relayProbeHistoryJoint_succ {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (u : ℝ) :
    ((relayProbeHistoryJoint j μ u).prod (gam n 1)).map
        (fun p => (p.1.1, relayProbeHistoryCons (u • p.1.1 + p.2) p.1.2)) =
      relayProbeHistoryJoint (j + 1) μ u := by
  let γ := gam n 1
  let P := relayProbeHistoryNoise n j
  let P' := relayProbeHistoryNoise n (j + 1)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0
  let A (p : V n × (Fin j → V n)) := (p.1, fun i => u • p.1 + p.2 i)
  let A' (p : V n × (Fin (j + 1) → V n)) := (p.1, fun i => u • p.1 + p.2 i)
  let S := Prod.map (id : V n → V n) e
  let U := Prod.map (id : V n → V n) (Prod.swap : V n × (Fin j → V n) → (Fin j → V n) × V n)
  let R : ((V n × (Fin j → V n)) × V n) ≃ᵐ V n × (Fin j → V n) × V n :=
    MeasurableEquiv.prodAssoc
  let L := R.symm ∘ U ∘ S
  let D := Prod.map A (id : V n → V n)
  let W (p : (V n × (Fin j → V n)) × V n) :=
    (p.1.1, relayProbeHistoryCons (u • p.1.1 + p.2) p.1.2)
  have hA : Measurable A := measurable_relayProbeHistoryShift u
  have hS : Measurable S := measurable_fst.prodMk (e.measurable.comp measurable_snd)
  have hU : Measurable U := measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  have hL : Measurable L := R.symm.measurable.comp (hU.comp hS)
  have hD : Measurable D := (hA.comp measurable_fst).prodMk measurable_snd
  have hW : Measurable W :=
    (measurable_fst.comp measurable_fst).prodMk (e.symm.measurable.comp
      ((((measurable_const (a := u)).smul (measurable_fst.comp measurable_fst)).add
        measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  have hENoise : P'.map e = γ.prod P :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => γ) 0).map_eq
  have hRaw : (μ.prod P').map L = (μ.prod P).prod γ := by
    rw [← Measure.map_map R.symm.measurable (hU.comp hS), ← Measure.map_map hU hS]
    rw [show (μ.prod P').map S = μ.prod (γ.prod P) by
      rw [← Measure.map_prod_map μ P' measurable_id e.measurable, Measure.map_id, hENoise]]
    rw [show (μ.prod (γ.prod P)).map U = μ.prod (P.prod γ) by
      rw [← Measure.map_prod_map μ (γ.prod P) measurable_id measurable_swap, Measure.map_id,
        Measure.prod_swap]]
    exact (measurePreserving_prodAssoc μ P γ).symm.map_eq
  have hDMap : ((μ.prod P).prod γ).map D = (relayProbeHistoryJoint j μ u).prod γ := by
    rw [← Measure.map_prod_map (μ.prod P) γ hA measurable_id, Measure.map_id]
    rfl
  have hParts (q : Fin (j + 1) → V n) : e q = (q 0, fun i => q i.succ) := by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  have hEq : W ∘ D ∘ L = A' := by
    funext p
    have hNoise := hParts p.2
    have hShift := hParts (fun i => u • p.1 + p.2 i)
    change (p.1, e.symm (u • p.1 + (e p.2).1, fun i => u • p.1 + (e p.2).2 i)) = A' p
    rw [hNoise]
    exact congrArg (fun q => (p.1, q)) ((congrArg e.symm hShift.symm).trans
      (e.symm_apply_apply _))
  change ((relayProbeHistoryJoint j μ u).prod γ).map W = (μ.prod P').map A'
  rw [← hDMap, ← hRaw, Measure.map_map hD hL, Measure.map_map hW (hD.comp hL), hEq]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
