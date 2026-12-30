import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BlockKernels
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridConditional

/-! Adjacent hybrid comparisons for an arbitrary transmitted word law. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Rest" => Fin n → CoherentOutput

private noncomputable def wordRestKernel (μ₁ μ₂ : Measure ℂ) (i : Fin (n+1)) :
    Kernel Word Rest :=
  (fadingHybridWordKernel μ₁ μ₂ i.val).map (Prod.fst ∘ fadingHybridOutputSplit i)

private instance (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (i : Fin (n+1)) : IsMarkovKernel (wordRestKernel μ₁ μ₂ i) :=
  Kernel.IsMarkovKernel.map _ (measurable_fst.comp (fadingHybridOutputSplit i).measurable)

private theorem hybridWord_split (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (i : Fin (n+1)) :
    let E := fadingHybridOutputSplit i
    let R := wordRestKernel μ₁ μ₂ i
    let W (μ : Measure ℂ) : Kernel Word CoherentOutput :=
      (fadingReceiverKernel μ).comap (fun w => w i) (measurable_pi_apply i)
    (fadingHybridWordKernel μ₁ μ₂ (i.val+1)).map E =
      R ⊗ₖ ((W μ₁).comap Prod.fst measurable_fst) ∧
    (fadingHybridWordKernel μ₁ μ₂ i.val).map E =
      R ⊗ₖ ((W μ₂).comap Prod.fst measurable_fst) := by
  intro E R W
  have hrest (x : Word) : R x = ((fadingHybridBlockLaw μ₁ μ₂ i.val x).map E).fst := by
    change ((fadingHybridWordKernel μ₁ μ₂ i.val).map (Prod.fst ∘ E)) x = _
    rw [Kernel.map_apply _ (measurable_fst.comp E.measurable), fadingHybridWordKernel_apply,
      Measure.fst, Measure.map_map measurable_fst E.measurable]
  have hRows (x : Word) :
      (fadingHybridBlockLaw μ₁ μ₂ (i.val+1) x).map E =
        (R x).prod (fadingReceiverKernel μ₁ (x i)) ∧
      (fadingHybridBlockLaw μ₁ μ₂ i.val x).map E =
        (R x).prod (fadingReceiverKernel μ₂ (x i)) := by
    obtain ⟨hl,hr⟩ := fadingHybridBlockLaw_split μ₁ μ₂ x i
    change (fadingHybridBlockLaw μ₁ μ₂ i.val x).map E = _ at hl
    change (fadingHybridBlockLaw μ₁ μ₂ (i.val+1) x).map E = _ at hr
    rw [hrest x, hl, Measure.fst_prod]
    exact ⟨hr,rfl⟩
  have hprod (k : ℕ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
      (hK : ∀ x, (fadingHybridBlockLaw μ₁ μ₂ k x).map E =
        (R x).prod (fadingReceiverKernel μ (x i))) :
      (fadingHybridWordKernel μ₁ μ₂ k).map E = R ⊗ₖ ((W μ).comap Prod.fst measurable_fst) := by
    ext x s hs
    rw [Kernel.map_apply _ E.measurable, fadingHybridWordKernel_apply,
      hK x, Measure.prod_apply hs, Kernel.compProd_apply hs]
    rfl
  exact ⟨hprod _ μ₁ (fun x => (hRows x).1), hprod _ μ₂ (fun x => (hRows x).2)⟩

set_option maxHeartbeats 600000 in
/-- Adjacent physical hybrids compare in mutual information under
increasing-concave gain order, including for continuously randomized words. -/
theorem fadingHybridWord_adjacent_moreCapable
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure Word) [IsProbabilityMeasure ν] (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    (i : Fin (n+1)) (hpower : Integrable (fun x : Word => ‖x i‖^2) ν) :
    jointInformation (ν ⊗ₘ fadingHybridWordKernel μ₁ μ₂ i.val) ≤
      jointInformation (ν ⊗ₘ fadingHybridWordKernel μ₁ μ₂ (i.val+1)) := by
  let E := fadingHybridOutputSplit i
  let R := wordRestKernel μ₁ μ₂ i
  let p : Word → ℂ := fun x => x i
  have hp : Measurable p := measurable_pi_apply i
  let P := (R†ν).map p
  let : IsMarkovKernel P := Kernel.IsMarkovKernel.map (R†ν) hp
  have hM : P ∘ₘ (R ∘ₘ ν) = ν.map p := by
    unfold P
    rw [← Kernel.deterministic_comp_eq_map hp, ← Measure.comp_assoc, posterior_comp_self,
      Measure.deterministic_comp_eq_map hp]
  have hI : Integrable (fun z : ℂ => ‖z‖^2) (P ∘ₘ (R ∘ₘ ν)) := by
    rw [hM, integrable_map_measure (by fun_prop) hp.aemeasurable]
    exact hpower
  have hle := fading_conditionalInformation_le hImmse μ₁ μ₂ hμ₁ hμ₂ horder (R ∘ₘ ν) P hI
  have hstep (k : ℕ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
      (hk : (fadingHybridWordKernel μ₁ μ₂ k).map E = R ⊗ₖ
        (((fadingReceiverKernel μ).comap p hp).comap Prod.fst measurable_fst)) :
      jointInformation (ν ⊗ₘ fadingHybridWordKernel μ₁ μ₂ k) =
        jointInformation (ν ⊗ₘ R) + fadingConditionalInformation μ (R ∘ₘ ν) P := by
    let K := fadingHybridWordKernel (n := n+1) μ₁ μ₂ k
    let W : Kernel (Word × Rest) CoherentOutput :=
      ((fadingReceiverKernel μ).comap p hp).comap Prod.fst measurable_fst
    have hk' : K.map E = R ⊗ₖ W := hk
    let : IsMarkovKernel (K.map E) := Kernel.IsMarkovKernel.map K E.measurable
    let J := ν ⊗ₘ K.map E
    let A : (Word × Rest) × CoherentOutput ≃ᵐ Word × (Rest × CoherentOutput) :=
      MeasurableEquiv.prodAssoc
    have hmap : J = (ν ⊗ₘ K).map ((MeasurableEquiv.refl Word).prodCongr E) := by
      rw [show J = ν ⊗ₘ K.map E from rfl, Measure.compProd_map E.measurable] <;> rfl
    have hi : jointInformation J = jointInformation (ν ⊗ₘ K) := by
      rw [hmap, jointInformation_map_snd_equiv]
    have hj : J.map (fun z => (z.1,z.2.1)) = ν ⊗ₘ R := by
      change J.map (Prod.map id Prod.fst) = _
      rw [show J = ν ⊗ₘ K.map E from rfl, hk', ← Measure.compProd_map measurable_fst,
        ← Kernel.fst_eq, Kernel.fst_compProd]
    have hj' : J = (ν ⊗ₘ R ⊗ₘ W).map A := by
      unfold A
      rw [show J = ν ⊗ₘ K.map E from rfl, hk', Measure.compProd_assoc'] <;> rfl
    have hcond := coherent_coordinate_conditional_information ν R μ p hp
    let : IsProbabilityMeasure ((ν ⊗ₘ R ⊗ₘ W).map A) :=
      (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance
    have heq {J₁ J₂ : Measure (Word × (Rest × CoherentOutput))}
        [IsProbabilityMeasure J₁] [IsProbabilityMeasure J₂] (h : J₁ = J₂) :
        jointOutputConditionalInformation J₁ = jointOutputConditionalInformation J₂ := by
      subst J₂
      rfl
    rw [show jointInformation (ν ⊗ₘ fadingHybridWordKernel μ₁ μ₂ k) =
      jointInformation J from hi.symm, jointInformation_output_chain, hj, (heq hj').trans hcond]
  obtain ⟨h₁,h₂⟩ := hybridWord_split μ₁ μ₂ i
  rw [hstep _ μ₁ h₁, hstep _ μ₂ h₂]
  exact add_le_add_right hle _

/-- The coherent block experiment at receiver 1 is more capable for
arbitrary jointly distributed input symbols with finite second moments. -/
theorem fadingWord_moreCapable (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure Word) [IsProbabilityMeasure ν] (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    (hpower : ∀ i : Fin (n+1), Integrable (fun x : Word => ‖x i‖^2) ν) :
    jointInformation (ν ⊗ₘ fadingWordReceiverKernel (fun _ => μ₂)) ≤
      jointInformation (ν ⊗ₘ fadingWordReceiverKernel (fun _ => μ₁)) := by
  let f (k : ℕ) := jointInformation (ν ⊗ₘ fadingHybridWordKernel μ₁ μ₂ k)
  have hle (k : ℕ) : k ≤ n+1 → f 0 ≤ f k := by
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      let i : Fin (n+1) := ⟨k, Nat.lt_of_succ_le hk⟩
      exact (ih (le_trans (Nat.le_succ k) hk)).trans
        (fadingHybridWord_adjacent_moreCapable hImmse ν μ₁ μ₂ hμ₁ hμ₂ horder i (hpower i))
  have h₁ : fadingHybridWordKernel (n := n+1) μ₁ μ₂ (n+1) =
      fadingWordReceiverKernel (fun _ => μ₁) := by
    ext x s hs
    rw [fadingHybridWordKernel_apply, fadingWordReceiverKernel_apply,
      (fadingHybridBlockLaw_endpoints μ₁ μ₂ x).1]
  have h₂ : fadingHybridWordKernel (n := n+1) μ₁ μ₂ 0 =
      fadingWordReceiverKernel (fun _ => μ₂) := by
    ext x s hs
    rw [fadingHybridWordKernel_apply, fadingWordReceiverKernel_apply,
      (fadingHybridBlockLaw_endpoints μ₁ μ₂ x).2]
  have h := hle (n+1) le_rfl
  dsimp only [f] at h
  rwa [h₁,h₂] at h

/-- Conditional block input information compares under the same gain
order for a randomized encoder with finite average symbol powers. -/
theorem fadingWord_conditional_moreCapable {U : Type*} [MeasurableSpace U]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U Word) [IsMarkovKernel κ]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    (hpower : ∀ i : Fin (n+1), Integrable (fun x : Word => ‖x i‖^2) (κ ∘ₘ ν)) :
    (∫⁻ u, jointInformation (κ u ⊗ₘ fadingWordReceiverKernel (fun _ => μ₂)) ∂ν) ≤
      ∫⁻ u, jointInformation (κ u ⊗ₘ fadingWordReceiverKernel (fun _ => μ₁)) ∂ν := by
  apply lintegral_mono_ae
  filter_upwards [Filter.eventually_all.mpr fun i =>
    Measure.ae_integrable_of_integrable_comp (hpower i)] with u hu
  exact fadingWord_moreCapable hImmse (κ u) μ₁ μ₂ hμ₁ hμ₂ horder hu

open Lean in
run_cmd do
  for result in #[``fadingHybridWord_adjacent_moreCapable, ``fadingWord_moreCapable,
      ``fadingWord_conditional_moreCapable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
