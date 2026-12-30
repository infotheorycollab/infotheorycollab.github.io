import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryExtension
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationChainRule

/-! The next history has the same information in centered innovation coordinates. -/

open MeasureTheory ProbabilityTheory InformationTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem klDiv_map_measurableEquiv {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : E ≃ᵐ O) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
  simpa only [MeasurableEquiv.map_symm_map] using klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- Subtracting the history-dependent predictable part of the next observation
is an invertible measurable reparametrization of the enlarged history. -/
noncomputable def relayProbeHistoryCenteredEquiv {n j : ℕ}
    {m : (Fin j → V n) → V n} (hm : Measurable m) (u : ℝ) :
    ((Fin j → V n) × V n) ≃ᵐ (Fin (j + 1) → V n) :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0
  let shift : ((Fin j → V n) × V n) ≃ᵐ ((Fin j → V n) × V n) :=
    { toEquiv :=
        { toFun := fun p => (p.1, p.2 + u • m p.1)
          invFun := fun p => (p.1, p.2 - u • m p.1)
          left_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _)
          right_inv := fun p => Prod.ext rfl (sub_add_cancel _ _) }
      measurable_toFun := measurable_fst.prodMk
        (measurable_snd.add ((measurable_const (a := u)).smul (hm.comp measurable_fst)))
      measurable_invFun := measurable_fst.prodMk
        (measurable_snd.sub ((measurable_const (a := u)).smul (hm.comp measurable_fst))) }
  (shift.trans MeasurableEquiv.prodComm).trans e.symm

/-- The law in history, centered innovation, and input coordinates is the same
experiment as the enlarged history and input. Its mutual information is therefore
the information of the full new history. -/
theorem relayProbeHistory_innovation_information {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (u : ℝ)
    {m : (Fin j → V n) → V n} (hm : Measurable m) :
    let P := relayProbeHistoryJoint j μ u
    let J := (P.prod (gam n 1)).map (fun q =>
      ((q.1.2, u • (q.1.1 - m q.1.2) + q.2), q.1.1))
    let P' := relayProbeHistoryJoint (j + 1) μ u
    klDiv J (J.fst.prod μ) = klDiv P' (μ.prod (P'.map Prod.snd)) := by
  let H := Fin j → V n
  let H' := Fin (j + 1) → V n
  let P := relayProbeHistoryJoint j μ u
  let P' := relayProbeHistoryJoint (j + 1) μ u
  let B (q : (V n × H) × V n) := ((q.1.2, u • (q.1.1 - m q.1.2) + q.2), q.1.1)
  let W (q : (V n × H) × V n) := (q.1.1, relayProbeHistoryCons (u • q.1.1 + q.2) q.1.2)
  let J := (P.prod (gam n 1)).map B
  let e := relayProbeHistoryCenteredEquiv hm u
  let E := e.prodCongr (MeasurableEquiv.refl (V n))
  let T := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0
  have hB : Measurable B :=
    ((measurable_snd.comp measurable_fst).prodMk
      (((measurable_const (a := u)).smul
        ((measurable_fst.comp measurable_fst).sub (hm.comp
          (measurable_snd.comp measurable_fst)))).add measurable_snd)).prodMk
      (measurable_fst.comp measurable_fst)
  have hW : Measurable W :=
    (measurable_fst.comp measurable_fst).prodMk (T.symm.measurable.comp
      ((((measurable_const (a := u)).smul (measurable_fst.comp measurable_fst)).add
        measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  have hFn : E ∘ B = Prod.swap ∘ W := by
    funext q
    change (relayProbeHistoryCons (u • (q.1.1 - m q.1.2) + q.2 + u • m q.1.2) q.1.2, q.1.1) =
      (relayProbeHistoryCons (u • q.1.1 + q.2) q.1.2, q.1.1)
    rw [smul_sub, sub_add_eq_add_sub, sub_add_cancel]
  have hMap : J.map E = P'.map Prod.swap := by
    change ((P.prod (gam n 1)).map B).map E = _
    rw [Measure.map_map E.measurable hB, hFn, ← Measure.map_map measurable_swap hW,
      relayProbeHistoryJoint_succ μ u]
  have hMapMarg : (J.fst).map e = P'.map Prod.snd := by
    have hProj := congrArg Measure.fst hMap
    change (J.map E).map Prod.fst = (P'.map Prod.swap).map Prod.fst at hProj
    rw [Measure.map_map measurable_fst E.measurable,
      Measure.map_map measurable_fst measurable_swap] at hProj
    change J.map (e ∘ Prod.fst) = P'.map Prod.snd at hProj
    change (J.map Prod.fst).map e = _
    rw [Measure.map_map e.measurable measurable_fst, hProj]
  have hRef : (J.fst.prod μ).map E = (P'.map Prod.snd).prod μ := by
    change (J.fst.prod μ).map (Prod.map e id) = _
    rw [← Measure.map_prod_map _ _ e.measurable measurable_id, Measure.map_id, hMapMarg]
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  change klDiv J (J.fst.prod μ) = _
  rw [← klDiv_map_measurableEquiv J (J.fst.prod μ) E, hMap, hRef, ← Measure.prod_swap, klDiv_map_swap]

/-- The next-history information increment and innovation divergence balance
the divergence cost on the joint state and input space. -/
theorem relayProbeHistory_information_increment_kl {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (u : ℝ)
    {m : (Fin j → V n) → V n} (hm : Measurable m) :
    let P := relayProbeHistoryJoint j μ u
    let Q := P.map Prod.swap
    let ρ := P.map Prod.snd
    let J := (Q.prod (gam n 1)).map (fun p => (p.1, u • (p.1.2 - m p.1.1) + p.2))
    let R := J.map (fun p => (p.1.1, p.2))
    let P' := relayProbeHistoryJoint (j + 1) μ u
    klDiv P (μ.prod ρ) + klDiv J (Q.prod (gam n 1)) =
      klDiv R (ρ.prod (gam n 1)) + klDiv P' (μ.prod (P'.map Prod.snd)) := by
  let H := Fin j → V n
  let P := relayProbeHistoryJoint j μ u
  let Q := P.map Prod.swap
  let ρ := P.map Prod.snd
  let γ := gam n 1
  let A (p : (H × V n) × V n) := (p.1, u • (p.1.2 - m p.1.1) + p.2)
  let J := (Q.prod γ).map A
  let U (p : (H × V n) × V n) := ((p.1.1, p.2), p.1.2)
  let R := J.map U
  let P' := relayProbeHistoryJoint (j + 1) μ u
  have hA : Measurable A := measurable_fst.prodMk
    ((((measurable_const (a := u)).smul
      ((measurable_snd.comp measurable_fst).sub (hm.comp
        (measurable_fst.comp measurable_fst))))).add measurable_snd)
  have hU : Measurable U := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst)
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hJ : J.fst = Q := by
    change ((Q.prod γ).map A).map Prod.fst = Q
    rw [Measure.map_map measurable_fst hA]
    change (Q.prod γ).map Prod.fst = Q
    simp [Measure.map_fst_prod]
  have hR : R = (P.prod γ).map
      (fun p => ((p.1.2, u • (p.1.1 - m p.1.2) + p.2), p.1.1)) := by
    let E := Prod.map (Prod.swap : V n × H → H × V n) (id : V n → V n)
    have hE : Measurable E := (measurable_swap.comp measurable_fst).prodMk measurable_snd
    have hProd : (P.prod γ).map E = Q.prod γ := by
      rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.map_id]
    change ((Q.prod γ).map A).map U = _
    rw [← hProd, Measure.map_map hA hE, Measure.map_map hU (hA.comp hE)]
    rfl
  have hInfo : klDiv R (R.fst.prod μ) = klDiv P' (μ.prod (P'.map Prod.snd)) := by
    rw [hR]
    exact relayProbeHistory_innovation_information μ u hm
  have hOld : klDiv Q (ρ.prod μ) = klDiv P (μ.prod ρ) := by
    rw [← Measure.prod_swap, klDiv_map_swap]
  have hBalance := relayProbeInnovation_kl_balance J ρ μ γ
  change klDiv J.fst (ρ.prod μ) + klDiv J (J.fst.prod γ) =
    klDiv R.fst (ρ.prod γ) + klDiv R (R.fst.prod μ) at hBalance
  have hRFst : R.fst = J.map (fun p : (H × V n) × V n => (p.1.1, p.2)) := by
    change (J.map U).map Prod.fst = _
    rw [Measure.map_map measurable_fst hU] <;> rfl
  rw [hJ, hOld, hInfo, hRFst] at hBalance
  exact hBalance

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
