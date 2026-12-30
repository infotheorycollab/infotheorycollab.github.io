import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GenieInformation

/-! The intermediate conditional input information in the genie inequality. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped Classical ENNReal ProbabilityTheory
set_option maxHeartbeats 1700000

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M] {n : ℕ}
local notation "V" => Fin n → ℝ

/-- P and Q observe the same W. The two Gaussian reference cost identities
cancel both the output divergence and its second moment. -/
theorem gaussian_information_difference
    (P Q : Measure ((V) × (V))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : (V) → (V)) (ha : Measurable a) (hb : Measurable b)
    (hp : P = gaussianRefJoint P.fst a 1) (hs : Q.snd = P.snd)
    (hn : Integrable (fun z => blockPower (z.2 - a z.1)) P)
    (hw : Integrable (fun z => blockPower (z.2 - 0)) P)
    (he : Integrable (fun z => blockPower (z.2 - b z.1)) Q)
    (u : ℝ) (hu : 0 < u) (hn' : (∫ z, blockPower (z.2 - a z.1) ∂P) = n)
    (he' : (∫ z, blockPower (z.2 - b z.1) ∂Q) = n*u)
    (hq : jointInformation Q ≠ ⊤) :
    (jointInformation P).toReal - (jointInformation Q).toReal ≤ n/2 * Real.log u := by
  let R := vectorGaussian (0 : V) (1 : ℝ).toNNReal
  have hk : klDiv P (gaussianRefJoint P.fst a 1) ≠ ⊤ := by
    rw [← hp, klDiv_self]
    exact ENNReal.zero_ne_top
  obtain ⟨hfin,hval⟩ := gaussianRefJoint_change P P.fst a (fun _ => 0) ha
    measurable_const zero_lt_one hk hn hw
  rw [gaussianRefJoint_const _ _ zero_lt_one] at hfin hval
  rw [← hp, klDiv_self, ENNReal.toReal_zero, Real.log_one, hn'] at hval
  have hP := jointMutualInformation_add_klDiv_output P R
  change jointInformation P + klDiv P.snd R = klDiv P (P.fst.prod R) at hP
  have hQ := jointMutualInformation_add_klDiv_output Q R
  change jointInformation Q + klDiv Q.snd R = klDiv Q (Q.fst.prod R) at hQ
  rw [hs] at hQ
  change klDiv P (P.fst.prod R) ≠ ⊤ at hfin
  rw [← hP, ENNReal.add_ne_top] at hfin
  have hk' : klDiv Q (gaussianRefJoint Q.fst (fun _ => (0 : V)) 1) ≠ ⊤ := by
    rw [gaussianRefJoint_const _ _ zero_lt_one]
    change klDiv Q (Q.fst.prod R) ≠ ⊤
    rw [← hQ, ENNReal.add_ne_top]
    exact ⟨hq,hfin.2⟩
  have hm : Measurable (fun z : V => blockPower (z - 0)) := by unfold blockPower; fun_prop
  have hw' : Integrable (fun z => blockPower (z.2 - 0)) Q := by
    have hpw : Integrable (fun z => blockPower (z - 0)) P.snd :=
      (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mpr hw
    rw [← hs] at hpw
    exact hpw.comp_measurable measurable_snd
  have hww : (∫ z, blockPower (z.2 - 0) ∂Q) = (∫ z, blockPower (z.2 - 0) ∂P) := by
    have h := congrArg (fun ν : Measure (V) => ∫ z, blockPower (z - 0) ∂ν) hs
    simpa only [Measure.snd, integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable] using h
  have hd := (gaussianRefJoint_change Q Q.fst (fun _ => 0) b measurable_const hb hu hk' hw' he).2
  rw [gaussianRefJoint_const _ _ zero_lt_one, he', hww,
    show (n : ℝ)*u/(2*u) = n/2 by field_simp] at hd
  have hpr := congrArg ENNReal.toReal hP
  have hqr := congrArg ENNReal.toReal hQ
  rw [ENNReal.toReal_add hfin.1 hfin.2] at hpr
  rw [ENNReal.toReal_add hq hfin.2] at hqr
  unfold R at hpr hqr
  have hz : 0 ≤ (klDiv Q (gaussianRefJoint Q.fst b u)).toReal := ENNReal.toReal_nonneg
  linarith

theorem shifted_state_output_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T G : Ω → V) (hT : Measurable T) (hG : Measurable G)
    (d : (V) → (V)) (hd : Measurable d) (t : ℝ) :
    (messageGainLaw (μ.map fun x => (G x, T x)) t).map
      (fun z => z.2 - Real.sqrt t • d z.1) =
      (blockGainJoint (μ.map (T - d ∘ G)) t).snd := by
  let N := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have h1 := Measure.map_prod_map μ N (hG.prodMk hT) (measurable_id : Measurable (id : (V) → (V)))
  have h2 := Measure.map_prod_map μ N (hT.sub (hd.comp hG))
    (measurable_id : Measurable (id : (V) → (V)))
  rw [Measure.map_id] at h1 h2
  unfold N at h1 h2
  rw [messageGainLaw, blockGainJoint, Measure.snd, h1, h2,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map measurable_snd (by fun_prop),
    Measure.map_map (by fun_prop) ((hG.prodMk hT).prodMap measurable_id),
    Measure.map_map (by fun_prop) ((hT.sub (hd.comp hG)).prodMap measurable_id)]
  congr 1
  funext x
  change Real.sqrt t • T x.1 + x.2 - Real.sqrt t • d (G x.1) =
    Real.sqrt t • (T x.1 - d (G x.1)) + x.2
  rw [smul_sub, sub_add_eq_add_sub]

private theorem transfer_residual_moments (P Q : Measure ((V) × (V)))
    (b : (V) → (V)) (hb : Measurable b) {a : ℝ}
    (hmap : Q.map (fun z => z.2 - b z.1) = P.snd)
    (hw : Integrable (fun z => blockPower (z.2 - 0)) P)
    (hw' : (∫ z, blockPower (z.2 - 0) ∂P) = a) :
    Integrable (fun z => blockPower (z.2 - b z.1)) Q ∧
      (∫ z, blockPower (z.2 - b z.1) ∂Q) = a := by
  have hm : Measurable (blockPower : (V) → ℝ) := by unfold blockPower; fun_prop
  have hm2 : Measurable (fun z : (V) × (V) => z.2 - b z.1) := by fun_prop
  simp only [sub_zero] at hw hw'
  have h : Integrable blockPower P.snd :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mpr hw
  have h' : (∫ z, blockPower z ∂P.snd) = a :=
    (integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable).trans hw'
  rw [← hmap] at h h'
  exact ⟨h.comp_measurable hm2, (integral_map hm2.aemeasurable hm.aestronglyMeasurable).symm.trans h'⟩

/-- The conditional input information is expressed by subtracting the
state information. The observation kernel depends on T alone. -/
theorem genie_input_chain [StandardBorelSpace M]
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (m x, G x)) = (μ.map m).prod (μ.map G))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (hp : Integrable blockPower (μ.map T)) (v k : ℝ)
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hk : corr μ G T = k)
    (hr : 0 ≤ v-k^2) (ht : 0 ≤ t) :
    let C := ((jointInformation (blockGainJoint (μ.map T) t)).toReal -
      (jointInformation (messageGainLaw (μ.map fun x => (G x,T x)) t)).toReal) / n
    messageGainRate (μ.map fun x => (m x,T x)) t ≤ C ∧ C ≤ Real.log (1+t*(v-k^2))/2 := by
  intro C
  let P := blockGainJoint (μ.map T) t
  let Q := messageGainLaw (μ.map fun x => (G x,T x)) t
  let D := fun x : V => k • x
  have hd : Measurable D := by unfold D; fun_prop
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (T - D ∘ G)) :=
    (Measure.isProbabilityMeasure_map_iff (hT.sub (hd.comp hG)).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure P := by unfold P; rw [blockGainJoint_compProd]; infer_instance
  have : IsProbabilityMeasure Q := by
    unfold Q
    rw [← sampleGainJoint_map μ T hT t G hG]
    exact (Measure.isProbabilityMeasure_map_iff (hG.prodMap measurable_id).aemeasurable).mpr inferInstance
  have hchain := stateGainLaw_information μ T hT t m G hm hG hind
  have hlow := genie_information_lower μ T hT t G m hG hm
  have hbound := (add_le_add hlow (le_refl (jointInformation Q))).trans hchain
  have hne := blockGainInformation_ne_top (μ.map T) hp t
  obtain ⟨hf,hq⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hne hbound)
  constructor
  · have h := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hf,hq⟩) hne).mpr hbound
    rw [ENNReal.toReal_add hf hq] at h
    exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr h) (by positivity)
  have hP : P = gaussianRefJoint P.fst (fun x => Real.sqrt t • x) 1 := by
    have hfst : P.fst = μ.map T := by unfold P; rw [blockGainJoint_compProd, Measure.fst_compProd]
    rw [hfst, gaussianRefJoint_channel]
  have hs : Q.snd = P.snd := by
    have h := shifted_state_output_law μ T G hT hG (fun _ => 0) measurable_const t
    simpa only [Function.comp_def, smul_zero, sub_zero, show (fun _ : Ω => (0 : V)) =
      (0 : Ω → V) from rfl, P, Q, Measure.snd] using h
  obtain ⟨hres,hres'⟩ := genie_residual_moments hn μ T G hT hG hstd hp v k hpow hk
  have hu : 0 < 1+t*(v-k^2) := by positivity
  obtain ⟨h1,h2,h3,_⟩ := gain_observation_moments _ hp v t ht hpow
  obtain ⟨_,hw,_,hw'⟩ := gain_observation_moments _ hres (v-k^2) t ht hres'
  let b := fun x : V => Real.sqrt t • D x
  have hb : Measurable b := by unfold b; fun_prop
  have hmap : Q.map (fun z => z.2 - b z.1) = (blockGainJoint (μ.map (T - D ∘ G)) t).snd :=
    shifted_state_output_law μ T G hT hG D hd t
  have he := transfer_residual_moments (blockGainJoint (μ.map (T - D ∘ G)) t) Q b hb hmap hw hw'
  have h := gaussian_information_difference P Q (fun x => Real.sqrt t • x) b
    (by fun_prop) hb hP hs h1 h2 he.1 _ hu h3 he.2 hq
  change ((jointInformation P).toReal - (jointInformation Q).toReal) / n ≤ _
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  linarith

open Lean in
run_cmd do
  for decl in #[``gaussian_information_difference, ``shifted_state_output_law, ``genie_input_chain] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
