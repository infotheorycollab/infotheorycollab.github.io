import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashMeasures

/-! The binary sine gate acts on the standardized real input before the fresh
channel noise is drawn. The row formula keeps the two operations separate. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

noncomputable def sineProbability (ε t x : ℝ) := (1+ε*Real.sin (t*x))/2

theorem sineProbability_range {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t x : ℝ) :
    sineProbability ε t x ∈ Icc (0:ℝ) 1 := by
  unfold sineProbability
  have h := abs_le.mp ((abs_mul ε (Real.sin (t*x))).le.trans
    (mul_le_one₀ (by simpa only [abs_of_nonneg he.1] using he.2) (abs_nonneg _)
      (Real.abs_sin_le_one _)))
  constructor <;> linarith [h.1,h.2]

private noncomputable def gate (ε t : ℝ) : Kernel ℝ Bool where
  toFun x := flashBinaryLaw (sineProbability ε t x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [flashBinaryLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul,sineProbability]
    fun_prop

private theorem gate_markov {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    IsMarkovKernel (gate ε t) :=
  ⟨fun x => flashBinaryLaw_probability _ (sineProbability_range he t x).1
    (sineProbability_range he t x).2⟩

noncomputable def sineInput (ε t : ℝ) :=
  (γ ⊗ₘ gate ε t).map Prod.swap

theorem sineInput_probability {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    IsProbabilityMeasure (sineInput ε t) := by
  haveI := gate_markov he t
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

theorem sineInput_snd {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    (sineInput ε t).snd = γ := by
  haveI := gate_markov he t
  rw [sineInput, Measure.snd_map_swap, Measure.fst_compProd]

noncomputable def sineReceiver (ε t a : ℝ) :=
  ((sineInput ε t).prod γ).map (fun z => (z.1.1, a*z.1.2+z.2))

theorem sineReceiver_probability {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t a : ℝ) :
    IsProbabilityMeasure (sineReceiver ε t a) := by
  haveI := sineInput_probability he t
  unfold sineReceiver
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem sineReceiver_eq {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t a : ℝ) :
    sineReceiver ε t a =
      (((γ).prod γ) ⊗ₘ ((gate ε t).comap Prod.fst measurable_fst)).map
        (fun z => (z.2,a*z.1.1 + z.1.2)) := by
  let K := gate ε t
  let L : Kernel (ℝ × ℝ) Bool := K.comap Prod.fst measurable_fst
  haveI : IsMarkovKernel K := gate_markov he t
  have he' (z : ℝ × ℝ) : L z = K z.1 := rfl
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
    simp_rw [he']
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

theorem sineReceiver_snd {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t a : ℝ) :
    (sineReceiver ε t a).snd = ((γ).prod γ).map (fun z => a*z.1+z.2) := by
  haveI := gate_markov he t
  let Y := fun z : ℝ × ℝ => a*z.1+z.2
  have hy : Measurable Y := by unfold Y; fun_prop
  rw [sineReceiver_eq he, Measure.snd_map_prodMk measurable_snd (by fun_prop)]
  change (((γ).prod γ) ⊗ₘ ((gate ε t).comap Prod.fst measurable_fst)).map (Y ∘ Prod.fst) = _
  rw [← Measure.map_map hy measurable_fst]
  change (((γ).prod γ) ⊗ₘ ((gate ε t).comap Prod.fst measurable_fst)).fst.map Y = _
  rw [Measure.fst_compProd]

theorem sineReceiver_row {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (t a : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    sineReceiver ε t a ({true} ×ˢ s) =
      ∫⁻ z in {z : ℝ × ℝ | a*z.1+z.2 ∈ s}, ENNReal.ofReal (sineProbability ε t z.1)
        ∂((γ).prod γ) := by
  haveI := gate_markov he t
  have htrue : MeasurableSet ({true} : Set Bool) := measurableSet_singleton _
  let Y := fun z : ℝ × ℝ => a*z.1+z.2
  have hy : Measurable Y := by unfold Y; fun_prop
  have hset : (fun z : (ℝ × ℝ) × Bool => (z.2,a*z.1.1+z.1.2)) ⁻¹' ({true} ×ˢ s) =
      (Y ⁻¹' s) ×ˢ {true} := by ext; simp [Y,and_comm]
  rw [sineReceiver_eq he, Measure.map_apply (by fun_prop) (htrue.prod hs), hset,
    Measure.compProd_apply_prod (hy hs) htrue]
  apply lintegral_congr
  intro z
  change flashBinaryLaw (sineProbability ε t z.1) {true} = _
  simp [flashBinaryLaw, Measure.add_apply, Measure.smul_apply]

open Lean in
run_cmd do
  for decl in [``sineProbability, ``sineProbability_range, ``sineInput,
      ``sineInput_probability, ``sineInput_snd, ``sineReceiver,
      ``sineReceiver_probability, ``sineReceiver_snd, ``sineReceiver_row] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
