import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BlockMoments
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorInformationBaseline
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Degradation
import Mathlib.Probability.Kernel.Disintegration.Integral
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorInformationFinite
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation

/-! A finite message passed through an arbitrary standard Borel channel. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped Classical ENNReal ProbabilityTheory
set_option maxHeartbeats 600000

variable {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
  [StandardBorelSpace X] [StandardBorelSpace Y] [Fintype M] [MeasurableSingletonClass M]

-- Generalize the coherent-output measurability argument to arbitrary standard Borel outputs.
theorem measurable_messageKernelKL {A : Type*} [MeasurableSpace A]
    (W Q : Kernel A Y) [IsMarkovKernel W] [IsMarkovKernel Q] :
    Measurable (fun x => klDiv (W x) (Q x)) := by
  classical
  let f (z : A × Y) := ENNReal.ofReal (klFun ((W.rnDeriv Q z.1 z.2).toReal))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp
      (ENNReal.measurable_toReal.comp (Kernel.measurable_rnDeriv W Q)))
  have h (x : A) : klDiv (W x) (Q x) =
      if W x ≪ Q x then ∫⁻ y, f (x, y) ∂Q x else ⊤ := by
    rw [klDiv_eq_lintegral_klFun]
    split_ifs with ha
    · apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := W) (η := Q) (a := x)] with y hy
      simp only [f, hy]
    · rfl
  simp_rw [h]
  exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous W Q)
    (hf.lintegral_kernel_prod_right' (κ := Q)) measurable_const

theorem channelReference_chain (W : Kernel X Y) [IsMarkovKernel W]
    (μ : Measure X) [IsProbabilityMeasure μ] (R : Measure Y) [IsProbabilityMeasure R] :
    (∫⁻ x, klDiv (W x) R ∂μ) = klDiv (W ∘ₘ μ) R + jointInformation (μ ⊗ₘ W) := by
  have h := jointMutualInformation_add_klDiv_output (μ ⊗ₘ W) R
  change jointInformation (μ ⊗ₘ W) + klDiv (μ ⊗ₘ W).snd R =
    klDiv (μ ⊗ₘ W) ((μ ⊗ₘ W).fst.prod R) at h
  rw [Measure.fst_compProd, Measure.snd_compProd, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral, add_comm] at h
  exact h.symm

/-- Exact Markov identity, valid even when the input information is infinite. -/
theorem finiteMessage_channel_chain (W : Kernel X Y) [IsMarkovKernel W]
    (ν : Measure M) [IsProbabilityMeasure ν] (K : Kernel M X) [IsMarkovKernel K] :
    jointInformation ((K ∘ₘ ν) ⊗ₘ W) =
      jointInformation (ν ⊗ₘ (W ∘ₖ K)) +
        ∑ i, ν {i} * jointInformation (K i ⊗ₘ W) := by
  let R := W ∘ₘ K ∘ₘ ν
  have h := channelReference_chain W (K ∘ₘ ν) R
  rw [show W ∘ₘ (K ∘ₘ ν) = R from rfl, klDiv_self, zero_add] at h
  have h' := channelReference_chain (W ∘ₖ K) ν R
  rw [← Measure.comp_assoc, show W ∘ₘ (K ∘ₘ ν) = R from rfl, klDiv_self, zero_add] at h'
  rw [← h, ← h']
  change (∫⁻ x, klDiv (W x) R ∂ν.bind K) = _
  have hm : Measurable (fun x => klDiv (W x) R) :=
    measurable_messageKernelKL W (Kernel.const X R)
  rw [Measure.lintegral_bind (Kernel.aemeasurable K) hm.aemeasurable,
      lintegral_fintype, lintegral_fintype, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [channelReference_chain W (K i) R, add_mul, mul_comm (jointInformation _)]
  rfl

variable {n : ℕ}
local notation "V" => Fin n → ℝ

def messageGainKernel (n : ℕ) (t : ℝ) : Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  ((Kernel.id : Kernel (Fin n → ℝ) (Fin n → ℝ)) ×ₖ
    Kernel.const _ (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
    (fun z => Real.sqrt t • z.1 + z.2)

instance (t : ℝ) : IsMarkovKernel (messageGainKernel n t) := by
  unfold messageGainKernel
  apply Kernel.IsMarkovKernel.map
  fun_prop

theorem messageGainKernel_apply (t : ℝ) (x : V) :
    messageGainKernel n t x =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z => Real.sqrt t • x + z) := by
  unfold messageGainKernel
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

theorem blockGainJoint_compProd (μ : Measure (V)) [IsProbabilityMeasure μ] (t : ℝ) :
    blockGainJoint μ t = μ ⊗ₘ messageGainKernel n t := by
  ext s hs
  have hm : Measurable (fun z : (V) × (V) => (z.1, Real.sqrt t • z.1 + z.2)) := by fun_prop
  rw [blockGainJoint, Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [messageGainKernel_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- Independent unit Gaussian noise added after scaling the message-dependent input. -/
def messageGainLaw (μ : Measure (M × (V))) (t : ℝ) : Measure (M × (V)) :=
  (μ.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
    (fun z => (z.1.1, Real.sqrt t • z.1.2 + z.2))

omit [Fintype M] [MeasurableSingletonClass M] in
theorem messageGainLaw_kernel (μ : Measure (M × (V))) [IsProbabilityMeasure μ] (t : ℝ) :
    messageGainLaw μ t = (Kernel.id ∥ₖ messageGainKernel n t) ∘ₘ μ := by
  ext s hs
  have hm : Measurable (fun z : (M × (V)) × (V) => (z.1.1, Real.sqrt t • z.1.2 + z.2)) := by fun_prop
  rw [messageGainLaw, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  change _ = (μ.bind (Kernel.id ∥ₖ messageGainKernel n t)) s
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro x
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left hs, messageGainKernel_apply,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

theorem messageGain_chain (μ : Measure (M × (V))) [IsProbabilityMeasure μ] (t : ℝ) :
    jointInformation (blockGainJoint μ.snd t) = blockMutualInformation (messageGainLaw μ t) +
      ∑ i, μ.fst {i} * jointInformation (blockGainJoint (μ.condKernel i) t) := by
  have h := finiteMessage_channel_chain (messageGainKernel n t) μ.fst μ.condKernel
  rw [← Measure.snd_compProd, ← Measure.parallelComp_comp_compProd,
    Measure.disintegrate] at h
  simp only [blockGainJoint_compProd, messageGainLaw_kernel]
  exact h

/-- Only positive-mass messages need finite conditional power. -/
theorem messageGain_conditional_integrable (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) (i : M) (hi : μ.fst {i} ≠ 0) :
    Integrable blockPower (μ.condKernel i) := by
  have h : Integrable (fun p => blockPower p.2) μ :=
    (integrable_map_measure (g := blockPower) hp.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hp
  exact ae_iff_of_countable.mp h.condKernel_ae i hi

def messageGainRate (μ : Measure (M × (V))) (t : ℝ) : ℝ :=
  (blockMutualInformation (messageGainLaw μ t)).toReal / n

def messageGainRisk (μ : Measure (M × (V))) [IsProbabilityMeasure μ] (t : ℝ) : ℝ :=
  (∑ i, (μ.fst {i}).toReal * (blockGainMMSE (μ.condKernel i) t).toReal) / n

theorem messageGain_chain_real (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) (t : ℝ) :
    blockMutualInformation (messageGainLaw μ t) ≠ ⊤ ∧
    messageGainRate μ t = ((jointInformation (blockGainJoint μ.snd t)).toReal -
      ∑ i, (μ.fst {i}).toReal * (jointInformation (blockGainJoint (μ.condKernel i) t)).toReal) / n := by
  have h := blockGainInformation_ne_top μ.snd hp t
  rw [messageGain_chain, ENNReal.add_ne_top] at h
  refine ⟨h.1, ?_⟩
  rw [messageGainRate, messageGain_chain, ENNReal.toReal_add h.1 h.2,
    ENNReal.toReal_sum (ENNReal.sum_ne_top.mp h.2)]
  simp only [ENNReal.toReal_mul, add_sub_cancel_right]

/-- Exact derivative in terms of Bayes risks. The zero-mass summands are
constant zero and require no moment assumptions on the disintegration there. -/
theorem messageGainRate_derivative (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (messageGainRate μ)
      (((blockGainMMSE μ.snd t).toReal / n - messageGainRisk μ t) / 2) t := by
  let f (i : M) (s : ℝ) :=
    (μ.fst {i}).toReal * (jointInformation (blockGainJoint (μ.condKernel i) s)).toReal
  let r (i : M) := (μ.fst {i}).toReal * (blockGainMMSE (μ.condKernel i) t).toReal
  have hi (i : M) (_ : i ∈ Finset.univ) : HasDerivAt (f i) (r i / 2) t := by
    by_cases hz : μ.fst {i} = 0
    · simpa [f, r, hz] using (hasDerivAt_const t (0 : ℝ))
    · dsimp [f, r]
      rw [mul_div_assoc]
      exact (hI n hn _ (messageGain_conditional_integrable μ hp i hz) t ht).const_mul _
  have hs := HasDerivAt.sum (u := Finset.univ) hi
  have hd := ((hI n hn μ.snd hp t ht).sub hs).div_const (n : ℝ)
  convert hd using 1
  · funext s
    simpa only [Finset.sum_apply, f, Pi.sub_apply] using (messageGain_chain_real μ hp s).2
  · unfold messageGainRisk
    simp only [← Finset.sum_div, r]
    ring

theorem messageGainRate_derivative_bound (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) {v t : ℝ} (hv : 0 ≤ v)
    (hpow : (∫ x, blockPower x ∂μ.snd) = n*v) (ht : 0 < t) :
    2 * deriv (messageGainRate μ) t ≤ v / (1+t*v) - messageGainRisk μ t ∧
    v / (1+t*v) - messageGainRisk μ t ≤ v / (1+t*v) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := blockGainMMSE_le_optimalRawRisk μ.snd hp v t hv ht.le hpow
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  rw [(messageGainRate_derivative hI hn μ hp ht).deriv, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  constructor
  · apply sub_le_sub_right
    apply (div_le_iff₀ hnR).mpr
    rw [mul_comm]
    exact hr
  · exact sub_le_self _ (by unfold messageGainRisk; positivity)

/-- The message information gap in Lemma 2(1), with arbitrary finite
messages and a joint input law of finite raw power. -/
theorem messageGainRate_gap (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) {v b a : ℝ} (hv : 0 ≤ v)
    (hpow : (∫ x, blockPower x ∂μ.snd) = n*v) (hb : 0 < b) (hba : b < a) :
    messageGainRate μ a - messageGainRate μ b ≤ Real.log ((1+a*v)/(1+b*v)) / 2 := by
  apply baseline_gap_of_derivative _ (deriv (messageGainRate μ)) _ _ _ hv hb hba
  · intro t ht
    exact (messageGainRate_derivative hI hn μ hp (hb.trans_le ht.1)).differentiableAt.hasDerivAt
  · intro t ht
    have h := messageGainRate_derivative_bound hI hn μ hp hv hpow (hb.trans ht.1)
    calc
      _ ≤ (v/(1+t*v))/2 := by linarith [h.1.trans h.2]
      _ = _ := by rw [div_div, mul_comm _ (2 : ℝ)]


open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

/-- Scaling the observation at reciprocal SNR recovers the original
noise variance and preserves information exactly. -/
theorem messageGain_endpoint (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    {A : ℝ} (hA : 0 < A) :
    blockMutualInformation (messageGainLaw μ (1/A)) =
      blockMutualInformation (noisyMessageLaw μ A) := by
  have h : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  let e : (V) ≃ᵐ (V) :=
    { toFun := fun x => Real.sqrt A • x
      invFun := fun x => (Real.sqrt A)⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ h x
      right_inv := fun x => smul_inv_smul₀ h x
      measurable_toFun := by change Measurable (fun x : V => Real.sqrt A • x); fun_prop
      measurable_invFun := by change Measurable (fun x : V => (Real.sqrt A)⁻¹ • x); fun_prop }
  have hnoise : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map e = heatNoise n A := by
    have he := scale_noise n (show (0:ℝ) < 1 by norm_num) (Real.sqrt A)
    rw [Real.sq_sqrt hA.le, mul_one] at he
    change (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z i => Real.sqrt A * z i) = _
    simpa only [heatNoise, Real.toNNReal_one] using he
  have hm : (messageGainLaw μ (1/A)).map ((MeasurableEquiv.refl M).prodCongr e) =
      noisyMessageLaw μ A := by
    rw [messageGainLaw, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
      noisyMessageLaw, ← hnoise]
    have hp := Measure.map_prod_map μ (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (measurable_id : Measurable (id : M × (V) → M × (V))) e.measurable
    rw [Measure.map_id] at hp
    rw [hp, Measure.map_map (by fun_prop) (measurable_id.prodMap e.measurable)]
    congr 1
    funext z
    change (z.1.1, Real.sqrt A • (Real.sqrt (1/A) • z.1.2 + z.2)) =
      (z.1.1, z.1.2 + Real.sqrt A • z.2)
    rw [one_div, Real.sqrt_inv, smul_add, smul_inv_smul₀ h]
  have : IsProbabilityMeasure (messageGainLaw μ (1/A)) := by
    unfold messageGainLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [← hm]
  exact (jointInformation_map_snd_equiv _ e).symm

theorem noisyMessage_baseline_gap (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) {v A B : ℝ} (hv : 0 ≤ v)
    (hpow : (∫ x, blockPower x ∂μ.snd) = n*v) (hA : 0 < A) (hAB : A < B) :
    (blockMutualInformation (noisyMessageLaw μ A)).toReal / n -
      (blockMutualInformation (noisyMessageLaw μ B)).toReal / n ≤
        Real.log ((1+(1/A)*v)/(1+(1/B)*v)) / 2 := by
  have hB := hA.trans hAB
  rw [← messageGain_endpoint μ hA, ← messageGain_endpoint μ hB]
  exact messageGainRate_gap hI hn μ hp hv hpow (one_div_pos.mpr hB)
    (one_div_lt_one_div_of_lt hA hAB)

open Lean in
run_cmd do
  for decl in #[``measurable_messageKernelKL, ``channelReference_chain, ``finiteMessage_channel_chain,
      ``messageGainKernel_apply, ``blockGainJoint_compProd, ``messageGainLaw_kernel,
      ``messageGain_chain, ``messageGain_conditional_integrable, ``messageGain_chain_real,
      ``messageGainRate_derivative, ``messageGainRate_derivative_bound, ``messageGainRate_gap,
      ``messageGain_endpoint, ``noisyMessage_baseline_gap] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
