import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordState
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorAuxiliary

/-! The pinning inequalities for an arbitrary finite input law, with the state labelled by
its transmitted codeword and relay index. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

noncomputable instance : Fintype (Set.range c.x) := Fintype.ofFinite _

instance [NeZero M] : Nonempty (Set.range c.x) := ⟨⟨c.x 0, ⟨0, rfl⟩⟩⟩

/-- An enumeration without repeats identifies the finite labels with their codewords. -/
noncomputable def codewordEquiv (hinj : Function.Injective c.x) : Fin M ≃ᵐ Set.range c.x where
  toEquiv := Equiv.ofInjective c.x hinj
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private theorem mi_equiv_input {Ω ι κ O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ι} {Y : Ω → O}
    (hW : Measurable W) (hY : Measurable Y) (e : ι ≃ κ) : mi μ (e ∘ W) Y = mi μ W Y := by
  unfold mi
  rw [condEnt_equiv_finite hW measurable_const e, condEnt_equiv_finite hW hY e]

private theorem cmi_equiv_input {Ω ι κ A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ι} {Y : Ω → A} {J : Ω → B}
    (hW : Measurable W) (hY : Measurable Y) (hJ : Measurable J) (e : ι ≃ κ) :
    cmi μ (e ∘ W) Y J = cmi μ W Y J := by
  unfold cmi
  rw [condEnt_equiv_finite hW hJ e, condEnt_equiv_finite hW (hY.prodMk hJ) e]

/-- The conditional relay law after labelling its state by the transmitted codeword. -/
theorem relaySlice_jointLaw_codewords [NeZero M] [NeZero K] (hinj : Function.Injective c.x)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] (S : ℝ) :
    let e := c.codewordEquiv hinj
    let eState := e.prodCongr (MeasurableEquiv.refl (Fin K))
    let ρ := (priorLaw n π).map (fun ω => (e ω.1, c.J S ω))
    (priorLaw n π).map (fun ω => ((e ω.1, c.J S ω), c.Z S ω)) =
      ρ ⊗ₘ (c.relaySliceKernel S).comap eState.symm eState.symm.measurable := by
  let μ := priorLaw n π
  let e := c.codewordEquiv hinj
  let E := e.prodCongr (MeasurableEquiv.refl (Fin K))
  let T (ω : Fin M × V n × V n) := (ω.1, c.J S ω)
  let U (ω : Fin M × V n × V n) := (T ω, c.Z S ω)
  let F := E.prodCongr (MeasurableEquiv.refl (V n))
  have hT : Measurable T := measurable_fst.prodMk (c.measurable_J S)
  have hU : Measurable U := hT.prodMk (c.measurable_Z S)
  have hLaw : μ.map U = (μ.map T) ⊗ₘ c.relaySliceKernel S := c.relaySlice_jointLaw_prior S π
  change μ.map (F ∘ U) = (μ.map (E ∘ T)) ⊗ₘ (c.relaySliceKernel S).comap E.symm E.symm.measurable
  rw [← Measure.map_map F.measurable hU, ← Measure.map_map E.measurable hT, hLaw]
  exact (compProd_map_measurableEquiv (μ.map T) (c.relaySliceKernel S) E).symm

/-- Every probability law concentrated on a finite power-bounded set is represented by
an injective codebook and a finite prior, keeping the specified relay map. -/
theorem finiteInputLaw_admits_codeword_prior {μ : Measure (V n)} [IsProbabilityMeasure μ]
    {s : Set (V n)} (hFinite : s.Finite) (hSupport : μ sᶜ = 0)
    (hPower : ∀ x ∈ s, nsq x ≤ (n : ℝ)) (f : V n → Fin K) (hf : Measurable f) :
    ∃ (m : ℕ) (_ : NeZero m) (code : RelayCode n m K) (π : Measure (Fin m)) (_ : IsProbabilityMeasure π),
      Function.Injective code.x ∧ code.f = f ∧ π.map code.x = μ := by
  let _ : Fintype s := hFinite.fintype
  let μs := μ.comap (Subtype.val : s → V n)
  have hs : MeasurableSet s := hFinite.measurableSet
  have hAE : ∀ᵐ x ∂μ, x ∈ s := by rwa [ae_iff]
  have hMap : μs.map (Subtype.val : s → V n) = μ := by
    rw [show μs = μ.comap (Subtype.val : s → V n) from rfl, map_comap_subtype_coe hs,
      Measure.restrict_eq_self_of_ae_mem hAE]
  have hPush : IsProbabilityMeasure (μs.map (Subtype.val : s → V n)) := hMap.symm ▸ inferInstance
  let _ : IsProbabilityMeasure μs :=
    (Measure.isProbabilityMeasure_map_iff (MeasurableEmbedding.subtype_coe hs).measurable.aemeasurable).1 hPush
  let _ : Nonempty s := nonempty_of_isProbabilityMeasure μs
  let m := Fintype.card s
  let hm : NeZero m := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  let _ : NeZero m := hm
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  let π := μs.map e.symm
  let code : RelayCode n m K := {
    x := fun i => (e i).1
    hpow := fun i => hPower _ (e i).2
    f := f
    hf := hf
    dec := fun _ => 0
    hdec := measurable_const }
  refine ⟨m, hm, code, π, inferInstance, Subtype.val_injective.comp e.injective, rfl, ?_⟩
  change (μs.map e.symm).map (fun i : Fin m => (e i).1) = μ
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite e.symm)]
  have hComp : (fun i : Fin m => (e i).1) ∘ e.symm = (Subtype.val : s → V n) := by
    funext x
    simp
  rw [hComp, hMap]

/-- Lemma 3 for the prior on an enumeration of the distinct support points of the input,
with relay state `(codeword, relay index)` and information evaluated on the codewords. -/
theorem pinning_on_codewords [NeZero M] [NeZero K] (hinj : Function.Injective c.x)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] (hCT : ConditionalGaussianT2)
    (p : RelayParams) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0))
    (hNear : p.b - ε ≤ (1 / (n : ℝ)) * mi (priorLaw n π) ((c.codewordEquiv hinj) ∘ Prod.fst)
        (fun ω => (c.Y p.S13 ω, c.J p.S12 ω))) :
    let μ := priorLaw n π
    let e := c.codewordEquiv hinj
    let X := e ∘ (Prod.fst : Fin M × V n × V n → Fin M)
    let J := c.J p.S12
    let Z := c.Z p.S12
    let E := e.prodCongr (MeasurableEquiv.refl (Fin K))
    let ρ := μ.map (fun ω => (X ω, J ω))
    let κ := (c.relaySliceKernel p.S12).comap E.symm E.symm.measurable
    let d := Real.exp (-2 * (condEnt μ J X / (n : ℝ)))
    let k := (sSup (stateGaussianJointCorrelations ρ κ)) ^ 2
    (-(∫ ω, Real.log (c.relaySliceDensity p.S12 (e.symm (X ω)) (J ω) (Z ω)) ∂μ) / (n : ℝ) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d)) ∧
    p.dMin ε ≤ d ∧ d ≤ k ∧ k ≤ min 1 (p.kMax ε) ∧
    ((1 / 2 : ℝ) * Real.log (1 + p.S13) - ε - (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a) ≤
      (1 / (n : ℝ)) * cmi μ X (c.Y p.S13) J) ∧
    (1 / (n : ℝ)) * cmi μ X Z J ≤ p.U0 + ε := by
  let μ := priorLaw n π
  let W : Fin M × V n × V n → Fin M := Prod.fst
  let e := c.codewordEquiv hinj
  let X := e ∘ W
  let J := c.J p.S12
  let Y := c.Y p.S13
  let Z := c.Z p.S12
  let E := e.prodCongr (MeasurableEquiv.refl (Fin K))
  let ρW := μ.map (fun ω => (W ω, J ω))
  let ρX := μ.map (fun ω => (X ω, J ω))
  let κW := c.relaySliceKernel p.S12
  let κX := κW.comap E.symm E.symm.measurable
  have hW : Measurable W := measurable_fst
  have hJ : Measurable J := c.measurable_J p.S12
  have hY : Measurable Y := c.measurable_Y p.S13
  have hZ : Measurable Z := c.measurable_Z p.S12
  have hRate : mi μ X (fun ω => (Y ω, J ω)) = mi μ W (fun ω => (Y ω, J ω)) :=
    mi_equiv_input hW (hY.prodMk hJ) e.toEquiv
  change p.b - ε ≤ (1 / (n : ℝ)) * mi μ X (fun ω => (Y ω, J ω)) at hNear
  rw [hRate] at hNear
  have hPrior := c.pinning_on_prior π hCT p hn hε hK hNear
  have hState : ρX = ρW.map E := (Measure.map_map E.measurable (hW.prodMk hJ)).symm
  have hCorr : stateGaussianJointCorrelations ρX κX = c.relayPriorCorrelations p.S12 π := by
    rw [stateGaussianJointCorrelations_eq, hState]
    exact stateGaussianCorrelations_relabel ρW κW E
  have hEntropy : condEnt μ J X = condEnt μ J W := condEnt_relabel_observation hJ hW e
  have hInfoY : cmi μ X Y J = cmi μ W Y J := cmi_equiv_input hW hY hJ e.toEquiv
  have hInfoZ : cmi μ X Z J = cmi μ W Z J := cmi_equiv_input hW hZ hJ e.toEquiv
  have hDensity (ω : Fin M × V n × V n) :
      c.relaySliceDensity p.S12 (e.symm (X ω)) (J ω) (Z ω) = c.relaySliceDensity p.S12 (W ω) (J ω) (Z ω) := by
    change c.relaySliceDensity p.S12 (e.symm (e (W ω))) (J ω) (Z ω) = _
    rw [e.symm_apply_apply]
  change
    let d := Real.exp (-2 * (condEnt μ J X / (n : ℝ)))
    let k := (sSup (stateGaussianJointCorrelations ρX κX)) ^ 2
    (-(∫ ω, Real.log (c.relaySliceDensity p.S12 (e.symm (X ω)) (J ω) (Z ω)) ∂μ) / (n : ℝ) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d)) ∧
    p.dMin ε ≤ d ∧ d ≤ k ∧ k ≤ min 1 (p.kMax ε) ∧
    ((1 / 2 : ℝ) * Real.log (1 + p.S13) - ε - (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a) ≤
      (1 / (n : ℝ)) * cmi μ X Y J) ∧
    (1 / (n : ℝ)) * cmi μ X Z J ≤ p.U0 + ε
  simp only [hDensity, hEntropy, hInfoY, hInfoZ, hCorr]
  exact hPrior

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
