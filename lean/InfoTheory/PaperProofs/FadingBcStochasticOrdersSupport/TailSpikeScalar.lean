import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeGate

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

theorem tail_spike_joint_probability {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : Set Ω} (hT : MeasurableSet T)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {Y : Ω → S} (hy : Measurable Y) :
    IsProbabilityMeasure (tailSpikeJoint P hT ρ Y) := by
  haveI := tail_spike_gate_markov hT hρ hρ'
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_snd.prodMk (hy.comp measurable_fst)).aemeasurable).mpr inferInstance

/-- Adding fresh noise after generating the binary auxiliary gives exactly
the joint law obtained by applying the gate on the input-noise pair. -/
theorem tail_spike_scalar_receiver (a Δ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    ((tailSpikeJoint γ (T := Ici Δ) measurableSet_Ici ρ id).prod γ).map
      (fun z => (z.1.1,a*z.1.2+z.2)) =
    tailSpikeJoint ((γ).prod γ) (T := {z | Δ ≤ z.1})
      (measurable_fst measurableSet_Ici) ρ (fun z => a*z.1+z.2) := by
  let K := tailSpikeGate (T := Ici Δ) measurableSet_Ici ρ
  let L := tailSpikeGate (Ω := ℝ × ℝ) (T := {z | Δ ≤ z.1}) (measurable_fst measurableSet_Ici) ρ
  haveI : IsMarkovKernel K := tail_spike_gate_markov _ hρ hρ'
  haveI : IsMarkovKernel L := tail_spike_gate_markov _ hρ hρ'
  have he (z : ℝ × ℝ) : L z = K z.1 := by
    unfold K L tailSpikeGate
    rw [Kernel.piecewise_apply, Kernel.piecewise_apply, Kernel.const_apply, Kernel.const_apply,
      Kernel.const_apply, Kernel.const_apply]
    simp
  let e := fun z : (ℝ × Bool) × ℝ => ((z.1.1,z.2),z.1.2)
  have hm : Measurable e := by unfold e; fun_prop
  have hj : (((γ ⊗ₘ K).prod γ).map e) = ((γ).prod γ) ⊗ₘ L := by
    apply Measure.ext_prod₃_iff'.mpr
    intro s t u hs ht hu
    have hset : e ⁻¹' ((s ×ˢ t) ×ˢ u) = (s ×ˢ u) ×ˢ t := by
      ext z
      simp [e,and_assoc,and_comm]
    rw [Measure.map_apply hm ((hs.prod ht).prod hu), hset, Measure.prod_prod,
      Measure.compProd_apply_prod hs hu, Measure.compProd_apply_prod (hs.prod ht) hu]
    simp_rw [he]
    rw [← Measure.prod_restrict]
    have hf : Measurable (fun x => K x u) := K.measurable_coe hu
    rw [← lintegral_map hf measurable_fst, Measure.map_fst_prod, Measure.restrict_apply_univ,
      lintegral_smul_measure, smul_eq_mul, mul_comm]
  let b := fun z : ℝ × Bool => (z.2,id z.1)
  have hb : Measurable b := by unfold b; fun_prop
  have hp := Measure.map_prod_map (γ ⊗ₘ K) γ hb measurable_id
  rw [Measure.map_id] at hp
  change (((γ ⊗ₘ K).map b).prod γ).map (fun z => (z.1.1,a*z.1.2+z.2)) =
    (((γ).prod γ) ⊗ₘ L).map (fun z => (z.2,a*z.1.1 + z.1.2))
  rw [hp, ← hj, Measure.map_map (by fun_prop) (hb.prodMap measurable_id),
    Measure.map_map (by fun_prop) hm]
  rfl

open Lean in
run_cmd do
  for decl in [``tail_spike_joint_probability, ``tail_spike_scalar_receiver] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
