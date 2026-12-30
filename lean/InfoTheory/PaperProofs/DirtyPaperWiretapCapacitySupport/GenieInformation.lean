import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StateEstimation

/-! Revealing the state to the receiver and subtracting the predictable
part of the input before bounding information. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped Classical ENNReal ProbabilityTheory
set_option maxHeartbeats 700000

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M] {n : ℕ}
local notation "V" => Fin n → ℝ

/-- Shift the noisy residual back to the original observation. -/
theorem sampleGainJoint_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T D : Ω → V) (hT : Measurable T) (hD : Measurable D) (t : ℝ) :
    (sampleGainJoint μ (T-D) (hT.sub hD) t).map
      (fun z => (z.1, z.2 + Real.sqrt t • D z.1)) = sampleGainJoint μ T hT t := by
  have ha : Measurable (fun z : Ω × (V) => (z.1, z.2 + Real.sqrt t • D z.1)) := by fun_prop
  ext s hs
  rw [Measure.map_apply ha hs, sampleGainJoint, sampleGainJoint, Measure.compProd_apply (ha hs),
    Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [Kernel.comap_apply, Kernel.comap_apply, messageGainKernel_apply, messageGainKernel_apply,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left (ha hs)),
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  congr 1
  ext y
  simp only [Set.mem_preimage, Pi.sub_apply, smul_sub]
  rw [sub_add_eq_add_sub, sub_add_cancel]

/-- State-revealed message information is bounded by input information in
the residual channel. This bound applies to every measurable predictor. -/
theorem genie_information_residual [StandardBorelSpace M]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (m x, G x)) = (μ.map m).prod (μ.map G))
    (d : (V) → (V)) (hd : Measurable d) :
    jointInformation (stateGainLaw μ T hT t m G) ≤
      jointInformation (blockGainJoint (μ.map (T - d ∘ G)) t) := by
  let D := d ∘ G
  have hD := hd.comp hG
  let R := messageGainKernel n t ∘ₘ μ.map (T - D)
  have : IsProbabilityMeasure (μ.map (T - D)) :=
    (Measure.isProbabilityMeasure_map_iff (hT.sub hD).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure R := by unfold R; infer_instance
  let a := fun z : (V) × (V) => (z.1, z.2 + Real.sqrt t • d z.1)
  have ha : Measurable a := by unfold a; fun_prop
  let B := ((μ.map G).prod R).map a
  have : IsProbabilityMeasure (μ.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure B :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  let f := fun z : Ω × (V) => (m z.1, G z.1, z.2 + Real.sqrt t • d (G z.1))
  let g := fun z : Ω × (V) => (m z.1, G z.1, z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  let J := stateGainLaw μ T hT t m G
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hleft : (sampleGainJoint μ (T-D) (hT.sub hD) t).map f = J := by
    change _ = (sampleGainJoint μ T hT t).map g
    rw [← sampleGainJoint_shift μ T D hT hD t, Measure.map_map hg (by fun_prop)]
    rfl
  have hfst : J.map Prod.fst = μ.map m := by
    change ((sampleGainJoint μ T hT t).map g).map Prod.fst = _
    have hh : (sampleGainJoint μ T hT t).fst.map m = μ.map m := by
      unfold sampleGainJoint
      rw [Measure.fst_compProd]
    rw [Measure.fst, Measure.map_map hm measurable_fst] at hh
    rw [Measure.map_map measurable_fst hg]
    exact hh
  have hright : (μ.prod R).map f = (μ.map m).prod B := by
    have hp := Measure.map_prod_map μ R (hm.prodMk hG) (measurable_id : Measurable (id : (V) → (V)))
    rw [Measure.map_id] at hp
    have hq := Measure.map_prod_map (μ.map m) ((μ.map G).prod R)
      (measurable_id : Measurable (id : M → M)) ha
    rw [Measure.map_id] at hq
    unfold B
    rw [hq, ← Measure.prodAssoc_prod, ← hind, hp,
      Measure.map_map (measurable_id.prodMap ha) MeasurableEquiv.prodAssoc.measurable,
      Measure.map_map ((measurable_id.prodMap ha).comp MeasurableEquiv.prodAssoc.measurable)
        ((hm.prodMk hG).prodMap measurable_id)]
    rfl
  have h := klDiv_map_le (sampleGainJoint μ (T-D) (hT.sub hD) t) (μ.prod R) hf
  rw [hleft, hright, sampleGainJoint_cost, show messageGainKernel n t ∘ₘ μ.map (T-D) = R
    from rfl, klDiv_self, zero_add, ← hfst] at h
  exact (jointMutualInformation_le_klDiv_prod J B).trans h

/-- The original message curve lies below the revealed-state curve. -/
theorem genie_information_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m) :
    blockMutualInformation (messageGainLaw (μ.map fun x => (m x, T x)) t) ≤
      jointInformation (stateGainLaw μ T hT t m G) := by
  let J := stateGainLaw μ T hT t m G
  have ha : Measurable (fun z : Ω × (V) => (m z.1, G z.1, z.2)) := by fun_prop
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have hp : Measurable (Prod.map (id : M → M) (Prod.snd : (V) × (V) → (V))) :=
    measurable_id.prodMap measurable_snd
  have he : J.map (Prod.map id Prod.snd) =
      messageGainLaw (μ.map fun x => (m x, T x)) t := by
    unfold J stateGainLaw
    rw [Measure.map_map hp ha]
    exact sampleGainJoint_map μ T hT t m hm
  rw [← he, blockMutualInformation]
  have h := klDiv_map_le J (J.fst.prod J.snd) hp
  rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id] at h
  have h1 : (J.map (Prod.map id Prod.snd)).fst = J.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hp]
    rfl
  have h2 : (J.map (Prod.map id Prod.snd)).snd = J.snd.map Prod.snd := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hp,
      Measure.map_map measurable_snd measurable_snd]
    rfl
  rw [h1,h2]
  exact h

theorem genie_message_bound [StandardBorelSpace M]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (m x, G x)) = (μ.map m).prod (μ.map G))
    (d : (V) → (V)) (hd : Measurable d)
    (r : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hp : Integrable blockPower (μ.map (T - d ∘ G)))
    (hpow : (∫ x, blockPower x ∂μ.map (T - d ∘ G)) = n*r) :
    messageGainRate (μ.map fun x => (m x, T x)) t ≤
        (jointInformation (stateGainLaw μ T hT t m G)).toReal / n ∧
      (jointInformation (stateGainLaw μ T hT t m G)).toReal / n ≤ Real.log (1+t*r)/2 := by
  have : IsProbabilityMeasure (μ.map (T - d ∘ G)) :=
    (Measure.isProbabilityMeasure_map_iff (hT.sub (hd.comp hG)).aemeasurable).mpr inferInstance
  have h1 := genie_information_lower μ T hT t G m hG hm
  have h2 := genie_information_residual μ T hT t G m hG hm hind d hd
  have h3 := gain_information_upper _ hp r t hr ht hpow
  have hfin := blockGainInformation_ne_top _ hp t
  have hb := ne_top_of_le_ne_top hfin h2
  have hc := (ENNReal.toReal_le_toReal hb hfin).mpr h2
  refine ⟨div_le_div_of_nonneg_right
    ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hb h1) hb).mpr h1) (by positivity), ?_⟩
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, div_zero]
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by norm_num)
  · rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
    linarith

/-- The residual second moment for the matched no-intercept predictor. -/
theorem genie_residual_moments (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T G : Ω → V) (hT : Measurable T) (hG : Measurable G)
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (hp : Integrable blockPower (μ.map T)) (v k : ℝ)
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hk : corr μ G T = k) :
    let D := fun x : V => k • x
    Integrable blockPower (μ.map (T - D ∘ G)) ∧
    (∫ x, blockPower x ∂μ.map (T - D ∘ G)) = n*(v-k^2) := by
  intro D
  have hm : Measurable (blockPower : (V) → ℝ) := by unfold blockPower; fun_prop
  have hd : Measurable D := by unfold D; fun_prop
  have hs : Integrable blockPower (μ.map G) ∧
      (∫ x, blockPower x ∂μ.map G) = n := by
    rw [hstd]
    unfold blockPower
    refine ⟨integrable_finsetSum _ (fun i _ => (standardBlockNoise_coordinate i).2.1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (standardBlockNoise_coordinate i).2.1)]
    simp only [(standardBlockNoise_coordinate _).2.2.2, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one]
  have hx : Integrable (fun z => blockPower (T z)) μ := hp.comp_measurable hT
  have hy : Integrable (fun z => blockPower (G z)) μ := hs.1.comp_measurable hG
  have hy' := hs.2
  rw [integral_map hG.aemeasurable hm.aestronglyMeasurable] at hy'
  rw [integral_map hT.aemeasurable hm.aestronglyMeasurable] at hpow
  have hc : Integrable (fun z => ∑ i, G z i * T z i) μ := by
    apply integrable_finsetSum
    intro i _
    have h1 : MemLp (fun z => G z i) 2 μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr
        ((blockPower_coordinate_integrable _ hs.1 i).comp_measurable hG)
    have h2 : MemLp (fun z => T z i) 2 μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr
        ((blockPower_coordinate_integrable _ hp i).comp_measurable hT)
    exact h1.integrable_mul h2
  have he (z : Ω) : blockPower ((T - D ∘ G) z) =
      blockPower (T z) - 2*k*(∑ i, G z i * T z i) + k^2 * blockPower (G z) := by
    simp only [blockPower, Pi.sub_apply, D, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold corr at hk
  rw [div_eq_iff (by positivity : (n : ℝ) ≠ 0)] at hk
  rw [integrable_map_measure hm.aestronglyMeasurable (hT.sub (hd.comp hG)).aemeasurable,
    integral_map (hT.sub (hd.comp hG)).aemeasurable hm.aestronglyMeasurable]
  change Integrable (fun z => blockPower ((T - D ∘ G) z)) μ ∧
    (∫ z, blockPower ((T - D ∘ G) z) ∂μ) = _
  simp_rw [he]
  have hl : Integrable (fun z => blockPower (T z) - 2*k*(∑ i, G z i * T z i)) μ :=
    hx.sub (hc.const_mul (2*k))
  refine ⟨hl.add (hy.const_mul (k^2)), ?_⟩
  rw [integral_add hl (hy.const_mul (k^2)), integral_sub hx (hc.const_mul (2*k)),
    integral_const_mul, integral_const_mul, hk, hpow, hy']
  ring

theorem genie_matched_bound [StandardBorelSpace M]
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (m x, G x)) = (μ.map m).prod (μ.map G))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (hp : Integrable blockPower (μ.map T)) (v k : ℝ)
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hk : corr μ G T = k)
    (hr : 0 ≤ v-k^2) (ht : 0 ≤ t) :
    messageGainRate (μ.map fun x => (m x, T x)) t ≤
        (jointInformation (stateGainLaw μ T hT t m G)).toReal / n ∧
      (jointInformation (stateGainLaw μ T hT t m G)).toReal / n ≤
        Real.log (1+t*(v-k^2))/2 := by
  obtain ⟨hi,he⟩ := genie_residual_moments hn μ T G hT hG hstd hp v k hpow hk
  exact genie_message_bound μ T hT t G m hG hm hind (fun x => k • x)
    (by fun_prop) _ hr ht hi he

open Lean in
run_cmd do
  for decl in #[``genie_matched_bound, ``sampleGainJoint_shift, ``genie_information_residual,
      ``genie_information_lower, ``genie_message_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
