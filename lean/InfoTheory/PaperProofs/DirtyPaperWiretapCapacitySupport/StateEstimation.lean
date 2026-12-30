import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianReferenceCost
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StateInformationBounds

/-! Sharp Gaussian observation and estimation bounds for vector block codes. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 700000

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M] {n : ℕ}
local notation "V" => Fin n → ℝ

/-- Gaussian distortion lower bound, even when the observation contains a
continuous vector and an arbitrary discrete label. -/
theorem gaussian_estimation_risk (hn : 0 < n) (J : Measure (Ω × (V)))
    [IsProbabilityMeasure J] (hG : J.snd = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (hfin : jointInformation J ≠ ⊤) (f : Ω → V) (hf : Measurable f)
    (he : Integrable (fun z => blockPower (z.2 - f z.1)) J) :
    Real.exp (-2 * (jointInformation J).toReal / n) ≤
      (∫ z, blockPower (z.2 - f z.1) ∂J) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let u := Real.exp (-2 * (jointInformation J).toReal / n)
  have hu : 0 < u := Real.exp_pos _
  have hs : gaussianRefJoint J.fst (fun _ => (0 : V)) 1 = J.fst.prod J.snd := by
    rw [gaussianRefJoint_const _ _ zero_lt_one, hG, Real.toNNReal_one]
    rfl
  have hK : klDiv J (gaussianRefJoint J.fst (fun _ => (0 : V)) 1) ≠ ⊤ := by
    rw [hs]
    exact hfin
  have hm : Measurable (blockPower : (V) → ℝ) := by unfold blockPower; fun_prop
  have hp : Integrable blockPower J.snd ∧ (∫ z, blockPower z ∂J.snd) = n := by
    rw [hG]
    unfold blockPower
    refine ⟨integrable_finsetSum _ (fun i _ => (standardBlockNoise_coordinate i).2.1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (standardBlockNoise_coordinate i).2.1)]
    simp only [(standardBlockNoise_coordinate _).2.2.2, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one]
  have h0 : Integrable (fun z => blockPower (z.2 - 0)) J := by
    simp only [sub_zero]
    exact hp.1.comp_measurable measurable_snd
  have h1 : (∫ z, blockPower z.2 ∂J) = n :=
    (integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable).symm.trans hp.2
  have h := (gaussianRefJoint_change J J.fst _ f measurable_const hf hu hK h0 he).2
  rw [hs, show klDiv J (J.fst.prod J.snd) = jointInformation J from rfl,
    show Real.log u = -2 * (jointInformation J).toReal / n from Real.log_exp _] at h
  simp only [sub_zero, h1] at h
  have hcancel : (jointInformation J).toReal + (n : ℝ) / 2 *
      (-2 * (jointInformation J).toReal / n) = 0 := by field_simp; ring
  rw [hcancel, zero_add] at h
  have hd := sub_nonneg.mp (show 0 ≤
    (∫ z, blockPower (z.2 - f z.1) ∂J) / (2*u) - n / 2 by rw [← h]; exact ENNReal.toReal_nonneg)
  change u ≤ _
  rw [le_div_iff₀ hn']
  linarith [(le_div_iff₀ (show 0 < 2*u by positivity)).mp hd]

theorem gain_observation_moments (μ : Measure (V)) [IsProbabilityMeasure μ]
    (hμ : Integrable blockPower μ) (v t : ℝ) (ht : 0 ≤ t)
    (hpow : (∫ x, blockPower x ∂μ) = n*v) :
    let J := blockGainJoint μ t
    Integrable (fun z => blockPower (z.2 - Real.sqrt t • z.1)) J ∧
    Integrable (fun z => blockPower (z.2 - 0)) J ∧
    (∫ z, blockPower (z.2 - Real.sqrt t • z.1) ∂J) = n ∧
    (∫ z, blockPower (z.2 - 0) ∂J) = n*(1+t*v) := by
  obtain ⟨hx,hy,hc,hx',hy',hc'⟩ := blockGaussianProduct_rawMoments μ
    (blockPower_coordinate_integrable μ hμ) v hpow
  have hm : Measurable (blockPower : (V) → ℝ) := by unfold blockPower; fun_prop
  have ha : Measurable (fun z : (V) × (V) => (z.1, Real.sqrt t • z.1 + z.2)) := by fun_prop
  have hb : Measurable (fun z : (V) × (V) => blockPower (z.2 - Real.sqrt t • z.1)) := by fun_prop
  have hc2 : Measurable (fun z : (V) × (V) => blockPower z.2) := hm.comp measurable_snd
  have he (z : (V) × (V)) : blockPower (Real.sqrt t • z.1 + z.2) =
      t * (∑ i, (z.1 i)^2) + (∑ i, (z.2 i)^2) +
        (2 * Real.sqrt t) * (∑ i, z.1 i*z.2 i) := by
    simp only [blockPower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_sq, mul_pow, Real.sq_sqrt ht]
    ring
  dsimp only [blockGainJoint]
  simp only [sub_zero, integrable_map_measure hb.aestronglyMeasurable ha.aemeasurable,
    integrable_map_measure hc2.aestronglyMeasurable ha.aemeasurable,
    integral_map ha.aemeasurable hb.aestronglyMeasurable,
    integral_map ha.aemeasurable hc2.aestronglyMeasurable,
    Function.comp_def, add_sub_cancel_left, he]
  refine ⟨hy, ((hx.const_mul _).add hy).add (hc.const_mul _), hy', ?_⟩
  have hl : Integrable (fun z => t * (∑ i, (z.1 i)^2) + (∑ i, (z.2 i)^2))
      (μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) := (hx.const_mul t).add hy
  rw [integral_add hl (hc.const_mul (2*Real.sqrt t)),
    integral_add (hx.const_mul t) hy, integral_const_mul, integral_const_mul, hx', hy', hc']
  ring

/-- Exact sharp input-information upper bound, including zero power. -/
theorem gain_information_upper (μ : Measure (V)) [IsProbabilityMeasure μ]
    (hμ : Integrable blockPower μ) (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hpow : (∫ x, blockPower x ∂μ) = n*v) :
    (jointInformation (blockGainJoint μ t)).toReal ≤ n/2 * Real.log (1+t*v) := by
  let J := blockGainJoint μ t
  have : IsProbabilityMeasure J := by
    unfold J
    rw [blockGainJoint_compProd]
    infer_instance
  have hu : 0 < 1+t*v := by positivity
  obtain ⟨he,he',h1,h2⟩ := gain_observation_moments μ hμ v t ht hpow
  have hk : klDiv J (gaussianRefJoint μ (fun x => Real.sqrt t • x) 1) ≠ ⊤ := by
    rw [gaussianRefJoint_channel, show blockGainJoint μ t = J from rfl, klDiv_self]
    exact ENNReal.zero_ne_top
  obtain ⟨hfin,h⟩ := gaussianRefJoint_change J μ (fun x => Real.sqrt t • x) (fun _ => 0) (by fun_prop)
    measurable_const hu hk he he'
  rw [gaussianRefJoint_const _ _ hu] at hfin h
  rw [gaussianRefJoint_channel, show blockGainJoint μ t = J from rfl, klDiv_self,
      ENNReal.toReal_zero, zero_add] at h
  change (∫ z, blockPower (z.2 - Real.sqrt t • z.1) ∂J) = n at h1
  change (∫ z, blockPower (z.2 - 0) ∂J) = n*(1+t*v) at h2
  rw [h1,h2, show (n : ℝ)*(1+t*v)/(2*(1+t*v)) = n/2 by field_simp, add_sub_cancel_right] at h
  have hl := jointMutualInformation_le_klDiv_prod J (vectorGaussian (0 : V) (1+t*v).toNNReal)
  have hf : J.map Prod.fst = μ := by
    unfold J
    rw [blockGainJoint_compProd]
    exact Measure.fst_compProd μ (messageGainKernel n t)
  rw [hf] at hl
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hl) hfin).mpr hl).trans_eq h

/-- Conditional information budget with the actual message law. -/
theorem state_estimation_budget [Fintype M] [MeasurableSingletonClass M]
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hp : Integrable blockPower (μ.map T))
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v)
    (f : M × (V) → V) (hf : Measurable f)
    (he : Integrable (fun z => blockPower (z.2 - f z.1))
      ((stateGainLaw μ T hT t G m).map Prod.swap)) :
    let J := stateGainLaw μ T hT t G m
    let F := messageGainRate (μ.map fun x => (m x, T x)) t
    let e := (∫ z, blockPower (z.2 - f z.1) ∂J.map Prod.swap) / n
    let C := (jointInformation (blockGainJoint (μ.map T) t)).toReal / n - F
    1 / (1+t*v) ≤ e ∧ 0 < e ∧
      -Real.log e / 2 ≤ (jointInformation J).toReal / n ∧
      (jointInformation J).toReal / n ≤ C ∧ C ≤ Real.log (1+t*v)/2 - F := by
  intro J F e C
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < 1+t*v := by positivity
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have ha : Measurable (fun z : Ω × (V) => (G z.1,m z.1,z.2)) := by fun_prop
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (J.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hs : (J.map Prod.swap).snd = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
    rw [Measure.snd_map_swap, ← hstd]
    unfold J stateGainLaw
    rw [Measure.fst, Measure.map_map measurable_fst ha]
    have hfst : (sampleGainJoint μ T hT t).fst = μ := by unfold sampleGainJoint; rw [Measure.fst_compProd]
    have hh := congrArg (fun ρ : Measure Ω => ρ.map G) hfst
    change (sampleGainJoint μ T hT t).fst.map G = μ.map G at hh
    rw [Measure.fst, Measure.map_map hG measurable_fst] at hh
    exact hh
  have hswap : jointInformation (J.map Prod.swap) = jointInformation J := by
    unfold jointInformation
    rw [Measure.fst_map_swap, Measure.snd_map_swap, ← Measure.prod_swap]
    exact flash_klDiv_map_equiv J (J.fst.prod J.snd) MeasurableEquiv.prodComm
  have hb := stateGainLaw_information μ T hT t G m hG hm hind
  have hne := blockGainInformation_ne_top (μ.map T) hp t
  have hfin := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hne hb)
  have h1 := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr hfin) hne).mpr hb
  rw [ENNReal.toReal_add hfin.1 hfin.2] at h1
  have h2 : (jointInformation J).toReal / n ≤ C := by
    unfold C F messageGainRate
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr h1) hn'.le
  have h3 : C ≤ Real.log (1+t*v)/2 - F := by
    unfold C
    refine sub_le_sub ?_ (le_refl F)
    rw [div_le_iff₀ hn']
    linarith [gain_information_upper (μ.map T) hp v t hv ht hpow]
  have h4 := gaussian_estimation_risk hn (J.map Prod.swap) hs (by rw [hswap]; exact hfin.1) f hf he
  rw [hswap] at h4
  change _ ≤ e at h4
  have he' := (Real.exp_pos _).trans_le h4
  have hl := Real.log_le_log (Real.exp_pos _) h4
  rw [Real.log_exp, mul_div_assoc] at hl
  refine ⟨?_, he', by linarith, h2, h3⟩
  apply (Real.log_le_log_iff (by positivity) he').mp
  rw [one_div, Real.log_inv]
  have hF : 0 ≤ F := div_nonneg ENNReal.toReal_nonneg hn'.le
  linarith

/-- A version of the state posterior mean with observation first. -/
def statePosterior (J : Measure (Ω × (V))) (z : Ω × (V)) (i : Fin n) : ℝ :=
  J[(fun p => p.2 i) | MeasurableSpace.comap Prod.fst inferInstance] z

theorem statePosterior_factors (J : Measure (Ω × (V))) [IsProbabilityMeasure J]
    (hG : J.snd = Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :
    ∃ f : Ω → V, Measurable f ∧ statePosterior J = f ∘ Prod.fst ∧
      Integrable (fun z => blockPower (z.2 - f z.1)) J := by
  have hi (i : Fin n) : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      (fun z => statePosterior J z i) := stronglyMeasurable_condExp
  have h : Measurable[MeasurableSpace.comap Prod.fst inferInstance] (statePosterior J) := by
    let : MeasurableSpace (Ω × (V)) := MeasurableSpace.comap Prod.fst inferInstance
    exact measurable_pi_iff.mpr (fun i => (hi i).measurable)
  obtain ⟨f,hf,he⟩ := h.exists_eq_measurable_comp
  refine ⟨f,hf,he, ?_⟩
  have hx (i : Fin n) : MemLp (fun z => z.2 i) 2 J := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    have hp : Integrable (fun x => (x i)^2) J.snd := by
      rw [hG]
      exact (standardBlockNoise_coordinate i).2.1
    exact hp.comp_measurable measurable_snd
  have hy (i : Fin n) : MemLp (fun z => statePosterior J z i) 2 J :=
    (hx i).condExp (by norm_num)
  rw [he] at hy
  exact integrable_finsetSum _ fun i _ => ((hx i).sub (hy i)).integrable_sq

theorem state_posterior_budget [Fintype M] [MeasurableSingletonClass M]
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hp : Integrable blockPower (μ.map T))
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) :
    let J := stateGainLaw μ T hT t G m
    let F := messageGainRate (μ.map fun x => (m x, T x)) t
    let e := (∫ z, blockPower (z.2 - statePosterior (J.map Prod.swap) z) ∂J.map Prod.swap) / n
    let C := (jointInformation (blockGainJoint (μ.map T) t)).toReal / n - F
    1 / (1+t*v) ≤ e ∧ 0 < e ∧
      -Real.log e / 2 ≤ (jointInformation J).toReal / n ∧
      (jointInformation J).toReal / n ≤ C ∧ C ≤ Real.log (1+t*v)/2 - F := by
  let J := stateGainLaw μ T hT t G m
  have ha : Measurable (fun z : Ω × (V) => (G z.1,m z.1,z.2)) := by fun_prop
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (J.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hs : (J.map Prod.swap).snd = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
    rw [Measure.snd_map_swap, ← hstd]
    unfold J stateGainLaw
    rw [Measure.fst, Measure.map_map measurable_fst ha]
    have hfst : (sampleGainJoint μ T hT t).fst = μ := by unfold sampleGainJoint; rw [Measure.fst_compProd]
    have hh := congrArg (fun ρ : Measure Ω => ρ.map G) hfst
    change (sampleGainJoint μ T hT t).fst.map G = μ.map G at hh
    rw [Measure.fst, Measure.map_map hG measurable_fst] at hh
    exact hh
  obtain ⟨f,hf,he,hi⟩ := statePosterior_factors (J.map Prod.swap) hs
  have hb := state_estimation_budget hn μ T hT t G m hG hm hind hstd v hv ht hp hpow f hf hi
  dsimp only at hb ⊢
  change statePosterior ((stateGainLaw μ T hT t G m).map Prod.swap) = _ at he
  rw [he]
  exact hb

open Lean in
run_cmd do
  for decl in #[``state_posterior_budget, ``state_estimation_budget, ``gaussian_estimation_risk, ``gain_observation_moments, ``gain_information_upper] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
