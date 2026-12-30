import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorLaw
import Mathlib.Probability.Kernel.CompProdEqIff

/-! Changing finite relay state labels to codewords preserves the Gaussian coupling set. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Composition with a kernel is preserved by relabeling its conditioning state. -/
theorem compProd_map_measurableEquiv {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A C) [IsMarkovKernel κ]
    (e : A ≃ᵐ B) :
    (μ.map e) ⊗ₘ (κ.comap e.symm e.symm.measurable) =
      (μ ⊗ₘ κ).map (e.prodCongr (MeasurableEquiv.refl C)) := by
  let K := κ.comap e.symm e.symm.measurable
  let E := e.prodCongr (MeasurableEquiv.refl C)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hK : Measurable (fun b => ∫⁻ c, f (b, c) ∂K b) := hf.lintegral_kernel_prod_right'
  have hE : Measurable (fun p => f (E p)) := hf.comp E.measurable
  change (∫⁻ p, f p ∂((μ.map e) ⊗ₘ K)) = ∫⁻ p, f p ∂((μ ⊗ₘ κ).map E)
  rw [Measure.lintegral_compProd hf, lintegral_map hK e.measurable,
    lintegral_map hf E.measurable, Measure.lintegral_compProd hE]
  refine lintegral_congr fun a => ?_
  have hKa : K (e a) = κ a := by simp [K, Kernel.comap_apply]
  rw [hKa]
  rfl

/-- The correlations achievable by a standard Gaussian independent of the given state,
for the specified state law and conditional law of the relay observation. -/
noncomputable def stateGaussianCorrelations {State : Type*} [MeasurableSpace State]
    {n : ℕ} (ρ : Measure State) (κ : Kernel State (V n)) : Set ℝ :=
  {r | ∃ (η : Kernel (State × V n) (V n)) (_ : IsMarkovKernel η),
    (∀ᵐ f ∂ρ, (κ f).bind (fun v => η (f, v)) = gam n 1) ∧
    r = (1 / (n : ℝ)) * ∫ p, dot p.1.2 p.2 ∂((ρ ⊗ₘ κ) ⊗ₘ η)}

private theorem stateGaussianCorrelations_subset_relabel {State Other : Type*}
    [MeasurableSpace State] [MeasurableSpace Other] [Countable Other] [MeasurableSingletonClass Other]
    {n : ℕ} (ρ : Measure State) [IsProbabilityMeasure ρ] (κ : Kernel State (V n)) [IsMarkovKernel κ]
    (e : State ≃ᵐ Other) :
    stateGaussianCorrelations ρ κ ⊆
      stateGaussianCorrelations (ρ.map e) (κ.comap e.symm e.symm.measurable) := by
  intro r hr
  obtain ⟨η, hη, hLaw, hCorr⟩ := hr
  let _ : IsMarkovKernel η := hη
  let E := e.prodCongr (MeasurableEquiv.refl (V n))
  let F := E.prodCongr (MeasurableEquiv.refl (V n))
  let ρ' := ρ.map e
  let κ' := κ.comap e.symm e.symm.measurable
  let η' := η.comap E.symm E.symm.measurable
  have hLaw' : ∀ᵐ f ∂ρ', (κ' f).bind (fun v => η' (f, v)) = gam n 1 := by
    refine (ae_map_iff e.measurable.aemeasurable ((Set.to_countable _).measurableSet)).2 ?_
    filter_upwards [hLaw] with f hf
    have hκ : κ' (e f) = κ f := by simp [κ', Kernel.comap_apply]
    have hη' (v : V n) : η' (e f, v) = η (f, v) := by
      change η (e.symm (e f), v) = _
      rw [e.symm_apply_apply]
    rw [hκ]
    simp_rw [hη']
    exact hf
  have hBase : ρ' ⊗ₘ κ' = (ρ ⊗ₘ κ).map E := compProd_map_measurableEquiv ρ κ e
  have hFull : (ρ' ⊗ₘ κ') ⊗ₘ η' = ((ρ ⊗ₘ κ) ⊗ₘ η).map F := by
    rw [hBase]
    exact compProd_map_measurableEquiv (ρ ⊗ₘ κ) η E
  refine ⟨η', inferInstance, hLaw', ?_⟩
  have hDot : Measurable (fun p : (Other × V n) × V n => dot p.1.2 p.2) :=
    measurable_dot.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  change r = (1 / (n : ℝ)) * ∫ p, dot p.1.2 p.2 ∂((ρ' ⊗ₘ κ') ⊗ₘ η')
  rw [hFull, integral_map F.measurable.aemeasurable hDot.aestronglyMeasurable]
  exact hCorr

/-- A measurable bijection of states does not change the attainable correlations. -/
theorem stateGaussianCorrelations_relabel {State Other : Type*}
    [MeasurableSpace State] [MeasurableSpace Other]
    [Countable State] [MeasurableSingletonClass State] [Countable Other] [MeasurableSingletonClass Other]
    {n : ℕ} (ρ : Measure State) [IsProbabilityMeasure ρ] (κ : Kernel State (V n)) [IsMarkovKernel κ]
    (e : State ≃ᵐ Other) :
    stateGaussianCorrelations (ρ.map e) (κ.comap e.symm e.symm.measurable) = stateGaussianCorrelations ρ κ := by
  refine Set.Subset.antisymm ?_ (stateGaussianCorrelations_subset_relabel ρ κ e)
  have h := stateGaussianCorrelations_subset_relabel (ρ.map e) (κ.comap e.symm e.symm.measurable) e.symm
  have hρ : (ρ.map e).map e.symm = ρ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp [Function.comp_def]
  have hκ : (κ.comap e.symm e.symm.measurable).comap e.symm.symm e.symm.symm.measurable = κ := by
    ext x s hs
    simp [Kernel.comap_apply]
  rw [hρ, hκ] at h
  exact h

/-- Relabeling an observed variable by a measurable bijection preserves conditional entropy. -/
theorem condEnt_relabel_observation {Ω A B ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ι} {O : Ω → A}
    (hW : Measurable W) (hO : Measurable O) (e : A ≃ᵐ B) : condEnt μ W (e ∘ O) = condEnt μ W O := by
  have hForward : condEnt μ W O ≤ condEnt μ W (e ∘ O) :=
    condEnt_le_comp (μ := μ) (g := (e : A → B)) hW hO e.measurable
  have hBack : condEnt μ W (e ∘ O) ≤ condEnt μ W (e.symm ∘ (e ∘ O)) :=
    condEnt_le_comp (μ := μ) (g := (e.symm : B → A)) hW (e.measurable.comp hO) e.symm.measurable
  have hRound : (e.symm : B → A) ∘ ((e : A → B) ∘ O) = O := funext fun p => e.symm_apply_apply (O p)
  rw [hRound] at hBack
  exact le_antisymm hBack hForward

/-- The correlations of all probability laws preserving the observation-state law and
making the coupled Gaussian independent of the state. -/
noncomputable def stateGaussianJointCorrelations {State : Type*} [MeasurableSpace State] {n : ℕ}
    (ρ : Measure State) (κ : Kernel State (V n)) : Set ℝ :=
  {r | ∃ (ν : Measure ((State × V n) × V n)) (_ : IsProbabilityMeasure ν),
    ν.fst = ρ ⊗ₘ κ ∧ ν.map (fun p => (p.1.1, p.2)) = ρ.prod (gam n 1) ∧
    r = (1 / (n : ℝ)) * ∫ p, dot p.1.2 p.2 ∂ν}

private theorem compProd_map_stateAndNoise {State : Type*} [MeasurableSpace State] {n : ℕ}
    (ρ : Measure State) [IsProbabilityMeasure ρ] (κ : Kernel State (V n)) [IsMarkovKernel κ]
    (η : Kernel (State × V n) (V n)) [IsMarkovKernel η] :
    (((ρ ⊗ₘ κ) ⊗ₘ η).map (fun p => (p.1.1, p.2))) = ρ ⊗ₘ (η ∘ₖ (Kernel.id ×ₖ κ)) := by
  let T (p : (State × V n) × V n) := (p.1.1, p.2)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFT : Measurable (fun p => F (T p)) := hF.comp hT
  have hInner : Measurable (fun q : State × V n => ∫⁻ g, F (q.1, g) ∂η q) :=
    hFT.lintegral_kernel_prod_right'
  rw [lintegral_map hF hT, Measure.lintegral_compProd hFT]
  change (∫⁻ q, ∫⁻ g, F (q.1, g) ∂η q ∂(ρ ⊗ₘ κ)) = _
  rw [Measure.lintegral_compProd hInner, Measure.lintegral_compProd hF]
  refine lintegral_congr fun f => ?_
  have hBind : (η ∘ₖ (Kernel.id ×ₖ κ)) f = (κ f).bind (fun z => η (f, z)) := by
    rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.bind_map measurable_prodMk_left.aemeasurable (Kernel.aemeasurable η)]
  have hEta : Measurable (fun z : V n => η (f, z)) := η.measurable.comp measurable_prodMk_left
  have hFf : Measurable (fun z : V n => F (f, z)) := hF.comp measurable_prodMk_left
  rw [hBind, Measure.lintegral_bind hEta.aemeasurable hFf.aemeasurable]

/-- Markov sampling kernels and joint laws yield exactly the same achievable Gaussian
correlations. -/
theorem stateGaussianJointCorrelations_eq {State : Type*} [MeasurableSpace State] {n : ℕ}
    (ρ : Measure State) [IsProbabilityMeasure ρ] (κ : Kernel State (V n)) [IsMarkovKernel κ] :
    stateGaussianJointCorrelations ρ κ = stateGaussianCorrelations ρ κ := by
  refine Set.Subset.antisymm ?_ ?_
  · intro r hr
    obtain ⟨ν, hν, hFst, hState, hCorr⟩ := hr
    let _ : IsProbabilityMeasure ν := hν
    let η := ν.condKernel
    have hνJoint : (ρ ⊗ₘ κ) ⊗ₘ η = ν := by
      rw [← hFst]
      exact Measure.disintegrate ν η
    have hStateKernel : ρ ⊗ₘ (η ∘ₖ (Kernel.id ×ₖ κ)) = ρ ⊗ₘ Kernel.const State (gam n 1) := by
      rw [← compProd_map_stateAndNoise ρ κ η, hνJoint, hState, Measure.compProd_const]
    have hAe := Kernel.ae_eq_of_compProd_eq hStateKernel
    have hLaw : ∀ᵐ f ∂ρ, (κ f).bind (fun z => η (f, z)) = gam n 1 := by
      filter_upwards [hAe] with f hf
      rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.bind_map measurable_prodMk_left.aemeasurable (Kernel.aemeasurable η),
        Kernel.const_apply] at hf
      exact hf
    exact ⟨η, inferInstance, hLaw, by rw [hνJoint]; exact hCorr⟩
  · intro r hr
    obtain ⟨η, hη, hLaw, hCorr⟩ := hr
    let _ : IsMarkovKernel η := hη
    exact ⟨(ρ ⊗ₘ κ) ⊗ₘ η, inferInstance, Measure.fst_compProd _ _,
      coupling_stateNoise_jointLaw ρ κ η hLaw, hCorr⟩

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
