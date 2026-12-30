import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryCoupledDraws
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeTransportAggregate

/-! Appending the final entropy-power draw and combining all relay correlations. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Append the final conditional Gaussian draw to the earlier independent family.
The resulting admissible coupling attains the sum-of-squares correlation bound. -/
theorem stateGaussianJointCorrelations_final_step {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    {n j : ℕ} (ρ : Measure F) [IsProbabilityMeasure ρ]
    (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (Q : Measure (E × V n)) [IsProbabilityMeasure Q]
    (κQ : Kernel E (V n)) [IsMarkovKernel κQ] (hQ : Q = Q.fst ⊗ₘ κQ)
    {s : E → F} (hs : Measurable s)
    (hBase : Q.map (fun q => (s q.1, q.2)) = ρ ⊗ₘ κ)
    (χ : Kernel E (Fin j → V n)) [IsMarkovKernel χ]
    (η : Kernel (E × V n) (V n)) [IsMarkovKernel η]
    (hGaussian : ∀ᵐ f ∂Q.fst, (κQ f).bind (fun z => η (f, z)) = gam n 1)
    (hOldGaussian : (Q.fst ⊗ₘ χ).map (fun p => (s p.1, p.2)) =
      ρ.prod (relayProbeHistoryNoise n j))
    (hOldInt : ∀ i : Fin j, Integrable (fun p => dot p.1.2 (p.2 i))
      (Q ⊗ₘ χ.comap Prod.fst measurable_fst))
    (hNewInt : Integrable (fun p => dot p.1.2 p.2) (Q ⊗ₘ η))
    {b : Fin j → ℝ} {a : ℝ} (hb : ∀ i, 0 ≤ b i) (ha : 0 ≤ a)
    (hOld : ∀ i, b i ≤ (1 / (n : ℝ)) * ∫ p, dot p.1.2 (p.2 i)
      ∂(Q ⊗ₘ χ.comap Prod.fst measurable_fst))
    (hNew : a ≤ (1 / (n : ℝ)) * ∫ p, dot p.1.2 p.2 ∂(Q ⊗ₘ η))
    (hBdd : BddAbove (stateGaussianJointCorrelations ρ κ)) :
    (∑ i, b i ^ 2) + a ^ 2 ≤ (sSup (stateGaussianJointCorrelations ρ κ)) ^ 2 := by
  let H := Fin j → V n
  let H' := Fin (j + 1) → V n
  let N := relayProbeHistoryNoise n j
  let γ := gam n 1
  let K := χ.comap Prod.fst measurable_fst ×ₖ η
  let R := Q ⊗ₘ K
  let T (p : (E × V n) × (H × V n)) := ((s p.1.1, p.1.2), relayProbeGaussianCons p.2)
  let W (p : (F × V n) × H') := (p.1.1, p.2)
  let A (p : E × V n) := (s p.1, p.2)
  let ξ := R.map T
  have hA : Measurable A := (hs.comp measurable_fst).prodMk measurable_snd
  have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hT : Measurable T := (hA.comp measurable_fst).prodMk
    (measurable_relayProbeGaussianCons.comp measurable_snd)
  haveI : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure Q.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hξBase : ξ.fst = ρ ⊗ₘ κ := by
    change (R.map T).map Prod.fst = _
    rw [Measure.map_map measurable_fst hT]
    change R.map (A ∘ Prod.fst) = _
    rw [← Measure.map_map hA measurable_fst]
    change R.fst.map A = _
    rw [Measure.fst_compProd]
    exact hBase
  let P (p : (E × V n) × (H × V n)) := ((p.1.1, p.2.1), p.2.2)
  let B (p : E × H) := (s p.1, p.2)
  let U (p : (F × H) × V n) := (p.1.1, relayProbeGaussianCons (p.1.2, p.2))
  let D := Prod.map B (id : V n → V n)
  have hP : Measurable P :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hB : Measurable B := (hs.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (hB.comp measurable_fst).prodMk measurable_snd
  have hU : Measurable U := (measurable_fst.comp measurable_fst).prodMk
    (measurable_relayProbeGaussianCons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hRP : R.map P = (Q.fst ⊗ₘ χ).prod γ := by
    calc
      _ = ((Q.fst ⊗ₘ κQ) ⊗ₘ K).map P := congrArg
        (fun q : Measure (E × V n) => (q ⊗ₘ K).map P) hQ
      _ = _ := relayProbeInnovation_coupled_product Q.fst χ κQ η hGaussian
  have hRD : ((Q.fst ⊗ₘ χ).prod γ).map D = (ρ.prod N).prod γ := by
    rw [← Measure.map_prod_map _ _ hB measurable_id, Measure.map_id]
    exact congrArg (fun q : Measure (F × H) => q.prod γ) hOldGaussian
  have hξGaussian : ξ.map W = ρ.prod (relayProbeHistoryNoise n (j + 1)) := by
    change (R.map T).map W = _
    rw [Measure.map_map hW hT]
    change R.map (U ∘ D ∘ P) = _
    rw [← Measure.map_map hU (hD.comp hP), ← Measure.map_map hD hP, hRP, hRD]
    let e : (F × H) × V n ≃ᵐ F × H × V n := MeasurableEquiv.prodAssoc
    have hC : Measurable (Prod.map (id : F → F)
        (relayProbeGaussianCons : H × V n → H')) :=
      measurable_fst.prodMk (measurable_relayProbeGaussianCons.comp measurable_snd)
    change ((ρ.prod N).prod γ).map (Prod.map id relayProbeGaussianCons ∘ e) = _
    rw [← Measure.map_map hC e.measurable,
      show ((ρ.prod N).prod γ).map e = ρ.prod (N.prod γ) from (measurePreserving_prodAssoc ρ N γ).map_eq,
      ← Measure.map_prod_map _ _ measurable_id measurable_relayProbeGaussianCons,
      Measure.map_id, relayProbeGaussianCons_law n j]
  let Old := Prod.map (id : E × V n → E × V n) (Prod.fst : H × V n → H)
  let New := Prod.map (id : E × V n → E × V n) (Prod.snd : H × V n → V n)
  have hOldMap : R.map Old = Q ⊗ₘ χ.comap Prod.fst measurable_fst := by
    change (Q ⊗ₘ K).map (Prod.map id Prod.fst) = _
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  have hNewMap : R.map New = Q ⊗ₘ η := by
    change (Q ⊗ₘ K).map (Prod.map id Prod.snd) = _
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
  let g (i : Fin (j + 1)) (p : (F × V n) × H') := dot p.1.2 (p.2 i)
  have hg (i : Fin (j + 1)) : Measurable (g i) := measurable_dot.comp
    ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hInt (i : Fin (j + 1)) : Integrable (g i) ξ := by
    refine (integrable_map_measure (μ := R) (hg i).aestronglyMeasurable hT.aemeasurable).2 ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · have hN : Measurable (fun p : (E × V n) × V n => dot p.1.2 p.2) :=
        measurable_dot.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hPr : Measurable New := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      have hI := (integrable_map_measure (μ := R) hN.aestronglyMeasurable hPr.aemeasurable).1
        (hNewMap.symm ▸ hNewInt)
      exact hI.congr (ae_of_all _ fun p => by simp [g, T, New, relayProbeGaussianCons_zero])
    · have hO : Measurable (fun p : (E × V n) × H => dot p.1.2 (p.2 k)) :=
        measurable_dot.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd))
      have hPr : Measurable Old := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have hI := (integrable_map_measure (μ := R) hO.aestronglyMeasurable hPr.aemeasurable).1
        (hOldMap.symm ▸ hOldInt k)
      exact hI.congr (ae_of_all _ fun p => by simp [g, T, Old, relayProbeGaussianCons_succ])
  have hCorr0 : (∫ p, g 0 p ∂ξ) = ∫ p, dot p.1.2 p.2 ∂(Q ⊗ₘ η) := by
    have hN : Measurable (fun p : (E × V n) × V n => dot p.1.2 p.2) :=
      measurable_dot.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hPr : Measurable New := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    rw [show ξ = R.map T from rfl, integral_map hT.aemeasurable (hg 0).aestronglyMeasurable,
      ← hNewMap, integral_map hPr.aemeasurable hN.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun p => by simp [g, T, New, relayProbeGaussianCons_zero])
  have hCorrSucc (i : Fin j) : (∫ p, g i.succ p ∂ξ) =
      ∫ p, dot p.1.2 (p.2 i) ∂(Q ⊗ₘ χ.comap Prod.fst measurable_fst) := by
    have hO : Measurable (fun p : (E × V n) × H => dot p.1.2 (p.2 i)) :=
      measurable_dot.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    have hPr : Measurable Old := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [show ξ = R.map T from rfl, integral_map hT.aemeasurable (hg i.succ).aestronglyMeasurable,
      ← hOldMap, integral_map hPr.aemeasurable hO.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun p => by simp [g, T, Old, relayProbeGaussianCons_succ])
  have hK := stateGaussianJointCorrelations_sum_sq ρ κ ξ hξBase hξGaussian hInt hBdd
  change (∑ i, ((1 / (n : ℝ)) * ∫ p, g i p ∂ξ) ^ 2) ≤ _ at hK
  rw [Fin.sum_univ_succ, hCorr0] at hK
  simp_rw [hCorrSucc] at hK
  refine le_trans ?_ hK
  rw [add_comm (∑ i, b i ^ 2)]
  exact add_le_add (pow_le_pow_left₀ ha hNew 2)
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hb i) (hOld i) 2)

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
