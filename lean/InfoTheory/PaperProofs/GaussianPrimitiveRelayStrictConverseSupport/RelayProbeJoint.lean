import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorLaw

/-! The conditional joint law of the relay observation and its Gaussian probe. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Given the relay state, the probe is the Gaussian observation of the conditional relay
cell distribution. -/
noncomputable def relayProbeKernel (S t : ℝ) : Kernel (Fin M × Fin K) (V n × V n) :=
  Kernel.ofFunOfCountable fun f => awgnJoint (c.relaySliceKernel S f) t

private theorem awgnJoint_probability (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) :
    IsProbabilityMeasure (awgnJoint μ t) := by
  unfold awgnJoint
  infer_instance

instance (S t : ℝ) : IsMarkovKernel (c.relayProbeKernel S t) :=
  ⟨fun f => awgnJoint_probability (c.relaySliceKernel S f) t⟩

private theorem map_probe_compProd {State : Type*} [MeasurableSpace State]
    (ρ : Measure State) [IsProbabilityMeasure ρ] (κ : Kernel State (V n)) [IsMarkovKernel κ]
    (t : ℝ) (K : Kernel State (V n × V n)) [IsMarkovKernel K]
    (hK : ∀ s, K s = awgnJoint (κ s) t) :
    (((ρ ⊗ₘ κ).prod (gam n 1)).map (fun p => (p.1.1, (p.1.2, Real.sqrt t • p.1.2 + p.2)))) = ρ ⊗ₘ K := by
  let T (p : (State × V n) × V n) := (p.1.1, (p.1.2, Real.sqrt t • p.1.2 + p.2))
  let U (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk
      (((measurable_const (a := Real.sqrt t)).smul (measurable_snd.comp measurable_fst)).add measurable_snd))
  have hU : Measurable U := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFT : Measurable (fun p => F (T p)) := hF.comp hT
  have hInner : Measurable (fun q : State × V n => ∫⁻ g, F (q.1, (q.2, Real.sqrt t • q.2 + g)) ∂(gam n 1)) :=
    hFT.lintegral_prod_right'
  change (∫⁻ p, F p ∂(((ρ ⊗ₘ κ).prod (gam n 1)).map T)) = _
  rw [lintegral_map hF hT, lintegral_prod _ hFT.aemeasurable]
  change (∫⁻ q, ∫⁻ g, F (q.1, (q.2, Real.sqrt t • q.2 + g)) ∂(gam n 1) ∂(ρ ⊗ₘ κ)) = _
  rw [Measure.lintegral_compProd hInner, Measure.lintegral_compProd hF]
  refine lintegral_congr fun s => ?_
  have hFs : Measurable (fun q : V n × V n => F (s, q)) := hF.comp measurable_prodMk_left
  have hFsU : Measurable (fun p : V n × V n => F (s, U p)) := hFs.comp hU
  rw [hK s, awgnJoint]
  change _ = ∫⁻ p, F (s, p) ∂(((κ s).prod (gam n 1)).map U)
  rw [lintegral_map hFs hU, lintegral_prod _ hFsU.aemeasurable]

/-- The actual relay observation and probe have the stated conditional AWGN laws under
any prior on the finite input labels. -/
theorem relayProbe_jointLaw_prior [NeZero M] [NeZero K] (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    (priorLaw n π).map (fun p => ((p.1, c.J S p), (c.Z S p, c.relayProbe S t p))) =
      ((priorLaw n π).map (fun p => (p.1, c.J S p))) ⊗ₘ c.relayProbeKernel S t := by
  let μ := priorLaw n π
  let A := π.prod (gam n 1)
  let E : (Fin M × V n) × V n ≃ᵐ Fin M × V n × V n := MeasurableEquiv.prodAssoc
  let F (p : Fin M × V n) :=
    ((p.1, c.f (Real.sqrt S • c.x p.1 + p.2)), Real.sqrt S • c.x p.1 + p.2)
  let Q (p : Fin M × V n × V n) := ((p.1, c.J S p), c.Z S p)
  let T (p : ((Fin M × Fin K) × V n) × V n) := (p.1.1, (p.1.2, Real.sqrt t • p.1.2 + p.2))
  have hE : (A.prod (gam n 1)).map E = μ := (measurePreserving_prodAssoc _ _ _).map_eq
  have hY : Measurable (fun p : Fin M × V n => Real.sqrt S • c.x p.1 + p.2) :=
    ((measurable_const (a := Real.sqrt S)).smul ((measurable_of_finite c.x).comp measurable_fst)).add measurable_snd
  have hF : Measurable F := (measurable_fst.prodMk (c.hf.comp hY)).prodMk hY
  have hQ : Measurable Q := (measurable_fst.prodMk (c.measurable_J S)).prodMk (c.measurable_Z S)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk
      (((measurable_const (a := Real.sqrt t)).smul (measurable_snd.comp measurable_fst)).add measurable_snd))
  have hQMap : A.map F = μ.map Q := by
    rw [← hE, Measure.map_map hQ E.measurable]
    change A.map F = (A.prod (gam n 1)).map (F ∘ Prod.fst)
    rw [← Measure.map_map hF measurable_fst, Measure.map_fst_prod]
    simp
  let R (p : Fin M × V n × V n) := (Q p, p.2.2)
  have hR : Measurable R := hQ.prodMk (measurable_snd.comp measurable_snd)
  have hMap : μ.map R = (μ.map Q).prod (gam n 1) := by
    rw [← hQMap, ← hE, Measure.map_map hR E.measurable]
    change (A.prod (gam n 1)).map (Prod.map F id) = _
    rw [← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id]
  change μ.map (T ∘ R) = _
  rw [← Measure.map_map hT hR, hMap,
    show μ.map Q = (μ.map (fun p => (p.1, c.J S p))) ⊗ₘ c.relaySliceKernel S from
      c.relaySlice_jointLaw_prior S π]
  exact map_probe_compProd _ _ t (c.relayProbeKernel S t) (fun _ => rfl)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
