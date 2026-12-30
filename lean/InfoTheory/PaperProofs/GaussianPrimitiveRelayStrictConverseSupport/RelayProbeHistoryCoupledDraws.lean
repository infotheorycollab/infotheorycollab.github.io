import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationHistoryUpdate

/-! A finite family of innovation couplings on the relay probe history. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

noncomputable def relayProbeGaussianCons {n j : ℕ}
    (p : (Fin j → V n) × V n) : Fin (j + 1) → V n :=
  relayProbeHistoryCons p.2 p.1

theorem measurable_relayProbeGaussianCons {n j : ℕ} :
    Measurable (relayProbeGaussianCons : (Fin j → V n) × V n → Fin (j + 1) → V n) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => V n) 0).symm.measurable.comp measurable_swap

theorem relayProbeGaussianCons_law (n j : ℕ) :
    ((relayProbeHistoryNoise n j).prod (gam n 1)).map relayProbeGaussianCons =
      relayProbeHistoryNoise n (j + 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0
  change ((relayProbeHistoryNoise n j).prod (gam n 1)).map (e.symm ∘ Prod.swap) = _
  rw [← Measure.map_map e.symm.measurable measurable_swap, Measure.prod_swap]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => gam n 1) 0).symm.map_eq

theorem relayProbeGaussianCons_zero {n j : ℕ} (p : (Fin j → V n) × V n) :
    relayProbeGaussianCons p 0 = p.2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0
  exact congrArg Prod.fst (e.apply_symm_apply (p.2, p.1))

theorem relayProbeGaussianCons_succ {n j : ℕ} (p : (Fin j → V n) × V n) (i : Fin j) :
    relayProbeGaussianCons p i.succ = p.1 i := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V n) 0
  have hParts (q : Fin (j + 1) → V n) : e q = (q 0, fun i => q i.succ) := by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  have h := e.apply_symm_apply (p.2, p.1)
  rw [hParts] at h
  exact congrFun (congrArg Prod.snd h) i

/-- Sample the conditional couplings in order, retaining the past draws and putting
the latest draw in the head coordinate of the Gaussian family. -/
noncomputable def relayProbeCoupledDraws {F : Type*} [MeasurableSpace F] {n : ℕ}
    (u : ℝ)
    (m : (j : ℕ) → F × (Fin j → V n) → V n) (hm : ∀ j, Measurable (m j))
    (η : (j : ℕ) → Kernel ((F × (Fin j → V n)) × V n) (V n)) :
    (j : ℕ) → Kernel (F × (Fin j → V n)) (Fin j → V n)
  | 0 => Kernel.const (F × (Fin 0 → V n)) (relayProbeHistoryNoise n 0)
  | j + 1 =>
    let e := relayProbeStateHistoryCenteredEquiv (hm j) u
    let χ := relayProbeCoupledDraws u m hm η j
    let K := χ.comap Prod.fst measurable_fst ×ₖ η j
    (K.map relayProbeGaussianCons).comap e e.measurable

theorem relayProbeCoupledDraws_markov {F : Type*} [MeasurableSpace F] {n : ℕ}
    (u : ℝ) (m : (j : ℕ) → F × (Fin j → V n) → V n) (hm : ∀ j, Measurable (m j))
    (η : (j : ℕ) → Kernel ((F × (Fin j → V n)) × V n) (V n))
    (hη : ∀ j, IsMarkovKernel (η j)) (j : ℕ) :
    IsMarkovKernel (relayProbeCoupledDraws u m hm η j) := by
  induction j with
  | zero =>
    change IsMarkovKernel (Kernel.const (F × (Fin 0 → V n)) (relayProbeHistoryNoise n 0))
    infer_instance
  | succ j ih =>
    haveI : IsMarkovKernel (η j) := hη j
    haveI : IsMarkovKernel (relayProbeCoupledDraws u m hm η j) := ih
    let e := relayProbeStateHistoryCenteredEquiv (hm j) u
    let K := (relayProbeCoupledDraws u m hm η j).comap Prod.fst measurable_fst ×ₖ η j
    haveI : IsMarkovKernel (K.map relayProbeGaussianCons) :=
      Kernel.IsMarkovKernel.map _ measurable_relayProbeGaussianCons
    change IsMarkovKernel ((K.map relayProbeGaussianCons).comap e e.measurable)
    infer_instance

/-- The sequentially sampled coupling draws have the product standard Gaussian
law, independent of the original relay state, at every finite history length. -/
theorem relayProbeCoupledDraws_independent {F : Type*} [MeasurableSpace F] {n : ℕ}
    (u : ℝ) (m : (j : ℕ) → F × (Fin j → V n) → V n) (hm : ∀ j, Measurable (m j))
    (η : (j : ℕ) → Kernel ((F × (Fin j → V n)) × V n) (V n))
    (hη : ∀ j, IsMarkovKernel (η j))
    (σ : (j : ℕ) → Measure (F × (Fin j → V n))) [∀ j, IsProbabilityMeasure (σ j)]
    (κ : (j : ℕ) → Kernel (F × (Fin j → V n)) (V n)) [∀ j, IsMarkovKernel (κ j)]
    (ρ : Measure F) [IsProbabilityMeasure ρ] (hInitial : (σ 0).map Prod.fst = ρ)
    (hσ : ∀ j, (σ (j + 1)).map (relayProbeStateHistoryCenteredEquiv (hm j) u) = σ j ⊗ₘ κ j)
    (hGaussian : ∀ j, ∀ᵐ f ∂σ j, (κ j f).bind (fun a => η j (f, a)) = gam n 1)
    (j : ℕ) :
    (σ j ⊗ₘ relayProbeCoupledDraws u m hm η j).map (fun q => (q.1.1, q.2)) =
      ρ.prod (relayProbeHistoryNoise n j) := by
  induction j with
  | zero =>
    change (σ 0 ⊗ₘ Kernel.const _ (relayProbeHistoryNoise n 0)).map (Prod.map Prod.fst id) = _
    rw [Measure.compProd_const, ← Measure.map_prod_map _ _ measurable_fst measurable_id,
      Measure.map_id, hInitial]
  | succ j ih =>
    let H := Fin j → V n
    let H' := Fin (j + 1) → V n
    let χ := relayProbeCoupledDraws u m hm η j
    let e := relayProbeStateHistoryCenteredEquiv (hm j) u
    let I := χ.comap Prod.fst measurable_fst ×ₖ η j
    let C : H × V n → H' := relayProbeGaussianCons
    let T (p : (F × H') × (H × V n)) := ((p.1.1, p.2.1), p.2.2)
    let U (p : (F × H) × V n) := (p.1.1, C (p.1.2, p.2))
    let N := relayProbeHistoryNoise n j
    let γ := gam n 1
    haveI : IsMarkovKernel χ := relayProbeCoupledDraws_markov u m hm η hη j
    haveI : IsMarkovKernel (η j) := hη j
    have hC : Measurable C := measurable_relayProbeGaussianCons
    have hT : Measurable T :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    have hU : Measurable U := (measurable_fst.comp measurable_fst).prodMk
      (hC.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hState (p : F × H') : (e p).1.1 = p.1 := rfl
    have hPair : ((σ (j + 1)) ⊗ₘ I.comap e e.measurable).map T = (ρ.prod N).prod γ := by
      have h := relayProbeInnovation_independent_history_step (σ (j + 1)) (σ j) (κ j)
        e (hσ j) χ (η j) (hGaussian j) (s := (Prod.fst : F × H → F)) measurable_fst ρ N ih
      simpa only [hState] using h
    change ((σ (j + 1)) ⊗ₘ (I.map C).comap e e.measurable).map
      (fun p => (p.1.1, p.2)) = ρ.prod (relayProbeHistoryNoise n (j + 1))
    have hMapC : Measurable (Prod.map (id : F × H' → F × H') C) :=
      measurable_fst.prodMk (hC.comp measurable_snd)
    have hOut : Measurable (fun p : (F × H') × H' => (p.1.1, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [Kernel.comap_map_comm I e.measurable hC, Measure.compProd_map hC,
      Measure.map_map hOut hMapC]
    change ((σ (j + 1)) ⊗ₘ I.comap e e.measurable).map (U ∘ T) = _
    rw [← Measure.map_map hU hT, hPair]
    let W : (F × H) × V n ≃ᵐ F × H × V n := MeasurableEquiv.prodAssoc
    have hMC : Measurable (Prod.map (id : F → F) C) :=
      measurable_fst.prodMk (hC.comp measurable_snd)
    change ((ρ.prod N).prod γ).map (Prod.map id C ∘ W) = _
    rw [← Measure.map_map hMC W.measurable,
      show ((ρ.prod N).prod γ).map W = ρ.prod (N.prod γ) from
        (measurePreserving_prodAssoc ρ N γ).map_eq,
      ← Measure.map_prod_map _ _ measurable_id hC, Measure.map_id,
      relayProbeGaussianCons_law n j]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
