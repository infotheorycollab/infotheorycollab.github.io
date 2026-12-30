import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MessageChannelChain

/-! Information accounting for an arbitrary state and randomized encoder. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped Classical ENNReal ProbabilityTheory
set_option maxHeartbeats 700000

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M] {n : ℕ}
local notation "V" => Fin n → ℝ

/-- The underlying sample includes all encoder randomness, with independent
Gaussian observation noise adjoined by the kernel. -/
def sampleGainJoint (μ : Measure Ω) (T : Ω → V) (hT : Measurable T) (t : ℝ) :=
  μ ⊗ₘ (messageGainKernel n t).comap T hT

instance sampleGainJoint_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) :
    IsProbabilityMeasure (sampleGainJoint μ T hT t) := by
  unfold sampleGainJoint
  infer_instance

theorem sampleGainJoint_map (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (m : Ω → M) (hm : Measurable m) :
    (sampleGainJoint μ T hT t).map (Prod.map m id) =
      messageGainLaw (μ.map fun x => (m x, T x)) t := by
  have hp := Measure.map_prod_map μ (Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (hm.prodMk hT) (measurable_id : Measurable (id : (V) → (V)))
  rw [Measure.map_id] at hp
  rw [messageGainLaw, hp, Measure.map_map (by fun_prop) ((hm.prodMk hT).prodMap measurable_id)]
  ext s hs
  have ha : Measurable (fun z : Ω × (V) => (m z.1, Real.sqrt t • T z.1 + z.2)) := by fun_prop
  rw [Measure.map_apply (hm.prodMap measurable_id) hs, sampleGainJoint,
    Measure.compProd_apply ((hm.prodMap measurable_id) hs)]
  change _ = ((μ.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
    (fun z => (m z.1, Real.sqrt t • T z.1 + z.2))) s
  rw [Measure.map_apply ha hs, Measure.prod_apply (ha hs)]
  apply lintegral_congr
  intro x
  rw [Kernel.comap_apply, messageGainKernel_apply,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left ((hm.prodMap measurable_id) hs))]
  rfl

/-- The KL cost against any independent output reference depends only on
the distribution of T. No countability assumption on the seed is needed. -/
theorem sampleGainJoint_cost (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (R : Measure (V)) [IsProbabilityMeasure R] :
    klDiv (sampleGainJoint μ T hT t) (μ.prod R) =
      klDiv ((messageGainKernel n t) ∘ₘ (μ.map T)) R +
        jointInformation (blockGainJoint (μ.map T) t) := by
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hm : Measurable (fun x => klDiv (messageGainKernel n t x) R) :=
    measurable_messageKernelKL _ (Kernel.const _ R)
  rw [sampleGainJoint, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral,
    blockGainJoint_compProd, ← channelReference_chain, lintegral_map hm hT]
  rfl

variable {A : Type*} [MeasurableSpace A]

/-- Joint law of the state, message and noisy observation. -/
def stateGainLaw (μ : Measure Ω) (T : Ω → V) (hT : Measurable T)
    (t : ℝ) (G : Ω → A) (m : Ω → M) :=
  (sampleGainJoint μ T hT t).map (fun z => (G z.1, m z.1, z.2))

/-- State information plus message information cannot exceed the input
information. This form retains infinite values. -/
theorem stateGainLaw_information [StandardBorelSpace A] [StandardBorelSpace M] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → A) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m)) :
    jointInformation (stateGainLaw μ T hT t G m) +
      blockMutualInformation (messageGainLaw (μ.map fun x => (m x, T x)) t) ≤
      jointInformation (blockGainJoint (μ.map T) t) := by
  let R := messageGainKernel n t ∘ₘ μ.map T
  let P := sampleGainJoint μ T hT t
  let J := stateGainLaw μ T hT t G m
  let f := fun z : Ω × (V) => (G z.1, m z.1, z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure R := by unfold R; infer_instance
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hfst : P.fst = μ := by unfold P sampleGainJoint; rw [Measure.fst_compProd]
  have hG' : J.fst = μ.map G := by
    change (P.map f).fst = _
    rw [Measure.fst, Measure.map_map measurable_fst hf, ← hfst, Measure.fst,
      Measure.map_map hG measurable_fst]
    rfl
  have hs : J.snd = messageGainLaw (μ.map fun x => (m x, T x)) t := by
    change (P.map f).snd = _
    rw [Measure.snd, Measure.map_map measurable_snd hf]
    exact sampleGainJoint_map μ T hT t m hm
  have hm' : J.snd.fst = μ.map m := by
    change (P.map f).snd.fst = _
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_snd hf,
      Measure.map_map measurable_fst (measurable_snd.comp hf), ← hfst, Measure.fst,
      Measure.map_map hm measurable_fst]
    rfl
  have hprod : (μ.prod R).map f = J.fst.prod ((μ.map m).prod R) := by
    rw [hG', ← Measure.prodAssoc_prod, ← hind]
    have hp := Measure.map_prod_map μ R (hG.prodMk hm) (measurable_id : Measurable (id : (V) → (V)))
    rw [Measure.map_id] at hp
    rw [hp, Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hG.prodMk hm).prodMap measurable_id)]
    rfl
  have hd := klDiv_map_le P (μ.prod R) hf
  rw [hprod, show P = sampleGainJoint μ T hT t from rfl, sampleGainJoint_cost,
    show messageGainKernel n t ∘ₘ μ.map T = R from rfl, klDiv_self, zero_add] at hd
  have hc := jointMutualInformation_add_klDiv_output J ((μ.map m).prod R)
  have hb := jointMutualInformation_le_klDiv_prod J.snd R
  change jointInformation J.snd ≤ klDiv J.snd (J.snd.fst.prod R) at hb
  rw [hm'] at hb
  rw [← hs]
  exact (add_le_add (le_refl (jointInformation J)) hb).trans (hc.le.trans hd)

open Lean in
run_cmd do
  for decl in #[``sampleGainJoint_map, ``sampleGainJoint_cost, ``stateGainLaw_information] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
