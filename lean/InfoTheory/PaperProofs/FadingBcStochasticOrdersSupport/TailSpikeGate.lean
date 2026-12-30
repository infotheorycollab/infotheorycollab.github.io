import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikePosterior
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashMeasures

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- Always open on the tail event. Off the tail use a Bernoulli coin
independent of any remaining coordinates of the sample. -/
noncomputable def tailSpikeGate {T : Set Ω} (hT : MeasurableSet T) (ρ : ℝ) : Kernel Ω Bool :=
  Kernel.piecewise hT (Kernel.const Ω (Measure.dirac true)) (Kernel.const Ω (flashBinaryLaw ρ))

theorem tail_spike_gate_markov {T : Set Ω} (hT : MeasurableSet T)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) : IsMarkovKernel (tailSpikeGate hT ρ) := by
  haveI := flashBinaryLaw_probability ρ hρ hρ'
  unfold tailSpikeGate
  infer_instance

theorem tail_spike_gate_apply {T : Set Ω} (hT : MeasurableSet T) (ρ : ℝ) (z : Ω) :
    tailSpikeGate hT ρ z {true} = if z ∈ T then 1 else ENNReal.ofReal ρ := by
  rw [tailSpikeGate, Kernel.piecewise_apply', Kernel.const_apply, Kernel.const_apply]
  simp [flashBinaryLaw, Measure.add_apply, Measure.smul_apply]

noncomputable def tailSpikeJoint (P : Measure Ω) {T : Set Ω} (hT : MeasurableSet T)
    (ρ : ℝ) (Y : Ω → S) : Measure (Bool × S) :=
  (P ⊗ₘ tailSpikeGate hT ρ).map (fun z => (z.2,Y z.1))

theorem tail_spike_joint_output (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Set Ω} (hT : MeasurableSet T) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {Y : Ω → S} (hy : Measurable Y) : (tailSpikeJoint P hT ρ Y).snd = P.map Y := by
  haveI := tail_spike_gate_markov hT hρ hρ'
  rw [tailSpikeJoint, Measure.snd_map_prodMk measurable_snd (show Measurable (fun z : Ω × Bool => Y z.1) from hy.comp measurable_fst)]
  change (P ⊗ₘ tailSpikeGate hT ρ).map (Y ∘ Prod.fst) = _
  rw [← Measure.map_map hy measurable_fst]
  change (P ⊗ₘ tailSpikeGate hT ρ).fst.map Y = _
  rw [Measure.fst_compProd]

/-- The unnormalized on-row splits into a background and a restricted
output measure. This identity also covers atoms on the threshold. -/
theorem tail_spike_true_row (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Set Ω} (hT : MeasurableSet T) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {Y : Ω → S} (hy : Measurable Y) {s : Set S} (hs : MeasurableSet s) :
    tailSpikeJoint P hT ρ Y ({true} ×ˢ s) =
      ENNReal.ofReal ρ * P.map Y s + ENNReal.ofReal (1-ρ) * (P.restrict T).map Y s := by
  haveI := tail_spike_gate_markov hT hρ hρ'
  have htrue : MeasurableSet ({true} : Set Bool) := measurableSet_singleton _
  have he : (fun z : Ω × Bool => (z.2,Y z.1)) ⁻¹' ({true} ×ˢ s) =
      (Y ⁻¹' s) ×ˢ {true} := by
    ext z
    simp [and_comm]
  have hg (z : Ω) : tailSpikeGate hT ρ z {true} =
      ENNReal.ofReal ρ + T.indicator (fun _ => ENNReal.ofReal (1-ρ)) z := by
    rw [tail_spike_gate_apply]
    by_cases hz : z ∈ T
    · rw [if_pos hz, indicator_of_mem hz, ← ENNReal.ofReal_add hρ (sub_nonneg.mpr hρ')]
      simp
    · rw [if_neg hz, indicator_of_notMem hz, add_zero]
  rw [tailSpikeJoint, Measure.map_apply (measurable_snd.prodMk (show Measurable (fun z : Ω × Bool => Y z.1) from hy.comp measurable_fst))
    (htrue.prod hs), he, Measure.compProd_apply_prod (hy hs) htrue,
    Measure.map_apply hy hs, Measure.map_apply hy hs, Measure.restrict_apply (hy hs)]
  simp_rw [hg]
  rw [lintegral_add_left measurable_const, lintegral_indicator hT,
    Measure.restrict_restrict hT, setLIntegral_const, setLIntegral_const, inter_comm T]

theorem tail_spike_gate_probability (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Set Ω} (hT : MeasurableSet T) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {Y : Ω → S} (hy : Measurable Y) :
    (tailSpikeJoint P hT ρ Y).fst {true} = ENNReal.ofReal (ρ+(1-ρ)*P.real T) := by
  have h := tail_spike_true_row P hT hρ hρ' hy MeasurableSet.univ
  rw [Measure.map_apply hy MeasurableSet.univ, Measure.map_apply hy MeasurableSet.univ,
    preimage_univ, measure_univ, mul_one, Measure.restrict_apply_univ] at h
  rw [Measure.fst_apply (measurableSet_singleton _), ENNReal.ofReal_add hρ
    (mul_nonneg (sub_nonneg.mpr hρ') measureReal_nonneg),
    ENNReal.ofReal_mul (sub_nonneg.mpr hρ'), ofReal_measureReal (measure_ne_top P T)]
  simpa only [prod_univ] using h

local notation "γ" => gaussianReal 0 1

/-- Joint mass of U=1 and an arbitrary measurable receiver event for
the scalar Gaussian observation Y=aG+W. -/
theorem tail_spike_receiver_row (a Δ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {s : Set ℝ} (hs : MeasurableSet s) :
    tailSpikeJoint ((γ).prod γ) (T := {z | Δ ≤ z.1})
      (measurable_fst measurableSet_Ici) ρ (fun z => a*z.1+z.2) ({true} ×ˢ s) =
    (((γ).prod γ).map (fun z => a*z.1+z.2)).withDensity (fun y =>
      ENNReal.ofReal (ρ + (1-ρ)*standardGaussianTail
        ((Δ-a/(1+a^2)*y)/Real.sqrt ((1+a^2)⁻¹)))) s := by
  let f := fun y => standardGaussianTail ((Δ-a/(1+a^2)*y)/Real.sqrt ((1+a^2)⁻¹))
  have hf (y) : 0 ≤ f y := measureReal_nonneg
  have he : (fun y => ENNReal.ofReal (ρ + (1-ρ)*f y)) =
      (fun _ => ENNReal.ofReal ρ) + ENNReal.ofReal (1-ρ) • (fun y => ENNReal.ofReal (f y)) := by
    funext y
    rw [ENNReal.ofReal_add hρ (mul_nonneg (sub_nonneg.mpr hρ') (hf y)),
      ENNReal.ofReal_mul (sub_nonneg.mpr hρ')]
    rfl
  have hy : Measurable (fun z : ℝ × ℝ => a*z.1+z.2) := by fun_prop
  rw [tail_spike_true_row _ _ hρ hρ' hy hs, tail_spike_posterior, he,
    withDensity_add_left measurable_const, withDensity_const,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply]
  rfl

/-- The Q argument at the realized observation equals the overshoot
expression used under the conditional pair law. -/
theorem tail_spike_threshold_identity {a : ℝ} (ha : 0 ≤ a) (Δ g w : ℝ) :
    let v := (1+a^2)⁻¹
    (Δ - a/(1+a^2)*(a*g+w)) / Real.sqrt v =
      Real.sqrt v*Δ - (1-v)/Real.sqrt v*(g-Δ) - Real.sqrt (1-v)*w := by
  intro v
  have hv : 0 < v := by unfold v; positivity
  have hp := Real.sqrt_pos.mpr hv
  have he : 1-v = a^2*v := by
    unfold v
    field_simp <;> ring
  have hs : Real.sqrt (1-v) = a*Real.sqrt v := by
    rw [he, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  rw [hs, div_eq_iff hp.ne', sub_mul, sub_mul, mul_right_comm _ Δ,
    mul_right_comm _ (g-Δ), mul_right_comm _ w, mul_assoc a (Real.sqrt v),
    Real.mul_self_sqrt hv.le, div_mul_cancel₀ _ hp.ne', he,
    show a/(1+a^2) = a*v from div_eq_mul_inv _ _]
  linear_combination Δ * he

open Lean in
run_cmd do
  for decl in [``tailSpikeGate, ``tail_spike_gate_markov, ``tail_spike_gate_apply,
      ``tailSpikeJoint, ``tail_spike_joint_output, ``tail_spike_true_row,
      ``tail_spike_gate_probability, ``tail_spike_receiver_row, ``tail_spike_threshold_identity] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
