import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GenieChain

/-! Identify the genie bound with conditional information on the actual
Gaussian channel by disintegrating over the observed state. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem channel_conditional_kl_chain {G T W : Type*}
    [MeasurableSpace G] [MeasurableSpace T] [MeasurableSpace W]
    [StandardBorelSpace G] [StandardBorelSpace T] [StandardBorelSpace W]
    (K : Kernel T W) [IsMarkovKernel K]
    (γ : Measure G) [IsProbabilityMeasure γ] (J : Kernel G T) [IsMarkovKernel J] :
    jointInformation ((J ∘ₘ γ) ⊗ₘ K) =
      jointInformation (γ ⊗ₘ (K ∘ₖ J)) + ∫⁻ g, jointInformation (J g ⊗ₘ K) ∂γ := by
  let R := K ∘ₘ J ∘ₘ γ
  have h := channelReference_chain K (J ∘ₘ γ) R
  rw [show K ∘ₘ (J ∘ₘ γ) = R from rfl, klDiv_self, zero_add] at h
  have hg := channelReference_chain (K ∘ₖ J) γ R
  rw [← Measure.comp_assoc, show K ∘ₘ (J ∘ₘ γ) = R from rfl, klDiv_self, zero_add] at hg
  rw [← h, ← hg]
  change (∫⁻ z, klDiv (K z) R ∂γ.bind J) = _
  have hmeas : Measurable (fun x => klDiv (K x) R) := by
    simpa only [Kernel.const_apply] using measurable_messageKernelKL K (Kernel.const T R)
  have hmeas' : Measurable (fun g => klDiv ((K ∘ₖ J) g) R) := by
    simpa only [Kernel.const_apply] using measurable_messageKernelKL (K ∘ₖ J) (Kernel.const G R)
  rw [Measure.lintegral_bind (Kernel.aemeasurable J) hmeas.aemeasurable,
    ← lintegral_add_left hmeas']
  apply lintegral_congr
  intro g
  rw [channelReference_chain K (J g) R, Kernel.comp_apply]

variable {n : ℕ}
local notation "V" => Fin n → ℝ

/-- The input-output KL mutual information averaged over the actual
conditional input distributions given the auxiliary. -/
noncomputable def gainInputConditionalInformation {G : Type*} [MeasurableSpace G]
    (P : Measure (G × (V))) [IsProbabilityMeasure P] (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, jointInformation (blockGainJoint (P.condKernel g) t) ∂P.fst

/-- Conditional input information is exactly the difference of the
ordinary input information and the auxiliary information on this channel. -/
theorem gainInputConditionalInformation_eq {G : Type*} [MeasurableSpace G] [StandardBorelSpace G]
    (P : Measure (G × (V))) [IsProbabilityMeasure P] (hp : Integrable blockPower P.snd) (t : ℝ) :
    (gainInputConditionalInformation P t).toReal =
        (jointInformation (blockGainJoint P.snd t)).toReal -
          (jointInformation (messageGainLaw P t)).toReal ∧
      gainInputConditionalInformation P t ≠ ⊤ := by
  have h := channel_conditional_kl_chain (messageGainKernel n t) P.fst P.condKernel
  rw [← Measure.snd_compProd, ← Measure.parallelComp_comp_compProd, Measure.disintegrate] at h
  simp_rw [← blockGainJoint_compProd, ← messageGainLaw_kernel] at h
  change jointInformation (blockGainJoint P.snd t) = jointInformation (messageGainLaw P t) +
    gainInputConditionalInformation P t at h
  have hfin : jointInformation (blockGainJoint P.snd t) ≠ ⊤ :=
    blockGainInformation_ne_top P.snd hp t
  rw [h, ENNReal.add_ne_top] at hfin
  refine ⟨?_,hfin.2⟩
  rw [h, ENNReal.toReal_add hfin.1 hfin.2]
  ring

/-- Lemma 2(2) with conditional information under the actual Gaussian
observation and the actual conditional signal laws given the normalized state. -/
theorem genie_conditional_input_bound {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [StandardBorelSpace M]
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (t : ℝ) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (m x, G x)) = (μ.map m).prod (μ.map G))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (hp : Integrable blockPower (μ.map T)) (v k : ℝ)
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hk : corr μ G T = k)
    (hr : 0 ≤ v-k^2) (ht : 0 ≤ t) :
    let J := μ.map (fun x => (G x,T x))
    letI : IsProbabilityMeasure J :=
      (Measure.isProbabilityMeasure_map_iff (hG.prodMk hT).aemeasurable).mpr inferInstance
    let C := (gainInputConditionalInformation J t).toReal / n
    messageGainRate (μ.map fun x => (m x,T x)) t ≤ C ∧ C ≤ Real.log (1+t*(v-k^2))/2 := by
  let J := μ.map (fun x => (G x,T x))
  have hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hG.prodMk hT).aemeasurable).mpr inferInstance
  have hs : J.snd = μ.map T := Measure.snd_map_prodMk hG hT
  have hp' : Integrable blockPower J.snd := by rw [hs]; exact hp
  have he := (gainInputConditionalInformation_eq J hp' t).1
  rw [hs] at he
  dsimp only
  change _ ≤ (gainInputConditionalInformation J t).toReal / n ∧
    (gainInputConditionalInformation J t).toReal / n ≤ _
  rw [he]
  exact genie_input_chain hn μ T hT t G m hG hm hind hstd hp v k hpow hk hr ht

open Lean in
run_cmd do
  for result in #[``gainInputConditionalInformation_eq, ``genie_conditional_input_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
