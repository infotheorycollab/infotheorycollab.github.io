import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryZero

/-! Conditional disintegration of a relay history, including the empty history. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- At zero history length, the posterior is the original relay cell law. -/
theorem relayProbeHistoryStateJoint_eq_posterior_zero {F : Type*}
    [MeasurableSpace F] [Countable F] [MeasurableSingletonClass F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (u : ℝ) :
    let T := fun p : F × V n × (Fin 0 → V n) => ((p.1, p.2.2), p.2.1)
    let J := (relayProbeHistoryStateJoint ρ κ 0 u).map T
    J = J.fst ⊗ₘ relayProbeHistoryStatePosterior κ 0 := by
  let H := Fin 0 → V n
  let T (p : F × V n × H) := ((p.1, p.2.2), p.2.1)
  let N := relayProbeHistoryNoise n 0
  let U (p : (F × V n) × H) := (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
  let r (f : F) : F × H := (f, 0)
  let Q := relayProbeHistoryStatePosterior (j := 0) κ 0
  have hT : Measurable T := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  have hU : Measurable U := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_relayProbeHistoryShift u).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hr : Measurable r := measurable_id.prodMk measurable_const
  have hR : Measurable (Prod.map r (id : V n → V n)) := (hr.comp measurable_fst).prodMk measurable_snd
  have hFn : T ∘ U = Prod.map r (id : V n → V n) ∘ Prod.fst := by
    funext p
    have h : (fun i : Fin 0 => u • p.1.2 + p.2 i) = (0 : H) :=
      funext fun i => Fin.elim0 i
    change ((p.1.1, fun i : Fin 0 => u • p.1.2 + p.2 i), p.1.2) =
      ((p.1.1, 0), p.1.2)
    rw [h]
  have hQ : Q.comap r hr = κ := by
    apply Kernel.ext
    intro f
    change awgnPosterior (κ f) 0 (relayProbeHistoryStatistic (0 : H)) = κ f
    exact awgnPosterior_zero _ _
  have hJ : (relayProbeHistoryStateJoint ρ κ 0 u).map T = (ρ.map r) ⊗ₘ Q := by
    change ((((ρ ⊗ₘ κ).prod N).map U).map T) = _
    rw [Measure.map_map hT hU, hFn, ← Measure.map_map hR measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, ← hQ]
    exact map_state_compProd_comap ρ Q hr
  change (relayProbeHistoryStateJoint ρ κ 0 u).map T =
    ((relayProbeHistoryStateJoint ρ κ 0 u).map T).fst ⊗ₘ Q
  rw [hJ, Measure.fst_compProd]

/-- The actual state and history jointly condition the Gaussian probe posterior at
its accumulated SNR for every finite number of observations. -/
theorem relayProbeHistoryStateJoint_eq_posterior_all {F : Type*}
    [MeasurableSpace F] [Countable F] [MeasurableSingletonClass F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    let T := fun p : F × V n × (Fin j → V n) => ((p.1, p.2.2), p.2.1)
    let J := (relayProbeHistoryStateJoint ρ κ j u).map T
    J = J.fst ⊗ₘ relayProbeHistoryStatePosterior κ ((j : ℝ) * u ^ 2) := by
  cases j with
  | zero => simpa only [Nat.cast_zero, zero_mul] using
      relayProbeHistoryStateJoint_eq_posterior_zero ρ κ u
  | succ j =>
    exact relayProbeHistoryStateJoint_eq_posterior (Nat.succ_pos j) ρ κ
      (relayProbeHistory_sqrt_snr (j + 1) hu)

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
