import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.TransportComparison

/-! Integrating the simulator inequality over a standard Borel auxiliary. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open MimoIcConstantDof GaussianDhtAffineBridge

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
  [StandardBorelSpace V] [Nonempty V]
  {E : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

private theorem fresh_conditional_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x z : Ω → E) (v : Ω → V) (hx : Measurable x) (hz : Measurable z) (hv : Measurable v)
    (hind : IndepFun (fun p ↦ (v p, x p)) z μ) :
    ∀ᵐ u ∂μ.map v, condDistrib (fun p ↦ (x p,z p)) v μ u =
      (condDistrib x v μ u).prod (μ.map z) := by
  have : IsProbabilityMeasure (μ.map z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  let K := condDistrib x v μ
  let R := Kernel.const (V × E) (μ.map z)
  have h : condDistrib (fun p ↦ (x p,z p)) v μ =ᵐ[μ.map v] K ⊗ₖ R := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hv.aemeasurable (hx.prodMk hz).aemeasurable ?_
    unfold R K
    rw [← Measure.compProd_assoc', Measure.compProd_const,
      compProd_map_condDistrib hv.aemeasurable hx.aemeasurable,
      ← hind.map_prod_eq_prod_map_map (hv.prodMk hx).aemeasurable hz.aemeasurable,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hv.prodMk hx).prodMk hz)]
    rfl
  filter_upwards [h] with u hu
  rw [hu, Kernel.compProd_apply_eq_compProd_sectR]
  exact Measure.compProd_const (ν := μ.map z)

private theorem conditional_observation_formula (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x z : Ω → E) (v : Ω → V) (hx : Measurable x) (hz : Measurable z) (hv : Measurable v)
    (A : E → E → E) (ha : Measurable (Function.uncurry A)) :
    conditionalMutualInformation μ x (fun p ↦ A (x p) (z p)) v =
      ∫⁻ u, jointMutualInformation (observationLaw (condDistrib (fun p ↦ (x p,z p)) v μ u) A)
      ∂(μ.map v) := by
  let y p := A (x p) (z p)
  have hy : Measurable y := ha.comp (hx.prodMk hz)
  let f (p : E × E) := (p.1,A p.1 p.2)
  have hf : Measurable f := measurable_fst.prodMk ha
  have hJ := condDistrib_comp (μ := μ) hv.aemeasurable (hx.prodMk hz).aemeasurable hf
  have hX := condDistrib_comp (μ := μ) hv.aemeasurable (hx.prodMk hy).aemeasurable measurable_fst
  have hY := condDistrib_comp (μ := μ) hv.aemeasurable (hx.prodMk hy).aemeasurable measurable_snd
  apply lintegral_congr_ae
  filter_upwards [hJ, hX, hY] with u hj hu hv'
  let P := condDistrib (fun p ↦ (x p,y p)) v μ u
  have he : P = observationLaw (condDistrib (fun p ↦ (x p,z p)) v μ u) A :=
    hj.trans (Kernel.map_apply _ hf _)
  have heX : condDistrib x v μ u = P.map Prod.fst := hu.trans (Kernel.map_apply _ measurable_fst _)
  have heY : condDistrib y v μ u = P.map Prod.snd := hv'.trans (Kernel.map_apply _ measurable_snd _)
  change klDiv P ((condDistrib x v μ u).prod (condDistrib y v μ u)) = _
  rw [heX, heY, ← he]
  rfl

theorem conditional_transport_bound (γ : Measure E) [IsProbabilityMeasure γ]
    (A B : E → E → E) (ha : Measurable (Function.uncurry A)) (hb : Measurable (Function.uncurry B))
    (w : ℝ≥0∞)
    (hFiber : ∀ P : Measure (E × E), IsProbabilityMeasure P →
      w * jointMutualInformation (observationLaw (P.fst.prod γ) B) ≤
        w * jointMutualInformation (observationLaw P A) + conditionalReferenceKL P γ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x n z : Ω → E) (v : Ω → V) (hx : Measurable x) (hn : Measurable n)
    (hz : Measurable z) (hv : Measurable v) (hN : μ.map n = γ) (hind : IndepFun n x μ)
    (hZ : μ.map z = γ) (hfresh : IndepFun z (fun p ↦ (x p, n p, v p)) μ) :
    w * conditionalMutualInformation μ x (fun p ↦ B (x p) (z p)) v ≤
      w * conditionalMutualInformation μ x (fun p ↦ A (x p) (n p)) v +
      conditionalMutualInformation μ v n x := by
  let κ := condDistrib (fun p ↦ (x p,n p)) v μ
  have hX := condDistrib_comp (μ := μ) hv.aemeasurable (hx.prodMk hn).aemeasurable measurable_fst
  have hFresh := fresh_conditional_law μ x z v hx hz hv
    (hfresh.symm.comp (show Measurable (fun p : E × E × V ↦ (p.2.2,p.1)) by fun_prop) measurable_id)
  have hMeas (K : Kernel V (E × E)) [IsMarkovKernel K] (C : E → E → E)
      (hc : Measurable (Function.uncurry C)) :
      Measurable (fun u ↦ jointMutualInformation (observationLaw (K u) C)) := by
    let f (p : E × E) := (p.1,C p.1 p.2)
    have hf : Measurable f := measurable_fst.prodMk hc
    let L := K.map f
    have : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hf
    have hm : Measurable (fun u ↦ jointMutualInformation (L u)) := by
      simpa only [Kernel.prod_apply, jointMutualInformation, Kernel.fst_apply, Kernel.snd_apply] using
        measurable_conditional_kl L (L.fst ×ₖ L.snd)
    simp only [L, Kernel.map_apply _ hf] at hm
    exact hm
  rw [conditional_observation_formula μ x z v hx hz hv B hb,
    conditional_observation_formula μ x n v hx hn hv A ha,
    forwarded_noise_penalty_eq_fiber_kl γ μ x n v hx hn hv hind.symm hN,
    ← lintegral_const_mul _ (hMeas _ B hb), ← lintegral_const_mul _ (hMeas _ A ha)]
  erw [← lintegral_add_left (measurable_const.mul (hMeas _ A ha))]
  apply lintegral_mono_ae
  filter_upwards [hFresh, hX] with u hu hx'
  have hF : condDistrib x v μ u = (κ u).fst := hx'.trans (Kernel.map_apply _ measurable_fst _)
  rw [hu, hF, hZ]
  exact hFiber (κ u) inferInstance

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
