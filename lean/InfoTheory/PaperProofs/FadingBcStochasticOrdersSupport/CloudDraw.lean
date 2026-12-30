import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SuperpositionTests

/-! One cloud and its conditionally independent satellites in one channel use. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem fadingDraw_pair {A : Type} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    MeasurePreserving (fun b : Fin m → A => (b i, b j))
      (Measure.pi fun _ : Fin m => ν) (ν.prod ν) := by
  have hi : iIndepFun (fun i : Fin m => fun b : Fin m → A => b i)
      (Measure.pi fun _ : Fin m => ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨by fun_prop, ?_⟩
  rw [(hi.indepFun h).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable, Measure.pi_map_eval, Measure.pi_map_eval]
  simp

private theorem conditional_seed {U A B Z : Type}
    [MeasurableSpace U] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U A) [IsMarkovKernel P]
    (ν : Measure Z) [IsProbabilityMeasure ν] (Q : Kernel U B) [IsMarkovKernel Q]
    (f : A × Z → B) (hf : Measurable f)
    (h : ∀ u, MeasurePreserving f ((P u).prod ν) (Q u)) :
    MeasurePreserving (fun z : (U × A) × Z => (z.1.1, f (z.1.2,z.2)))
      ((ρ ⊗ₘ P).prod ν) (ρ ⊗ₘ Q) := by
  let g := fun z : (U × A) × Z => (z.1.1, f (z.1.2,z.2))
  have hg : Measurable g := by unfold g; fun_prop
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs),
    Measure.lintegral_compProd (measurable_measure_prodMk_left (hg hs)), Measure.compProd_apply hs]
  apply lintegral_congr
  intro u
  rw [← (h u).map_eq, Measure.map_apply hf (measurable_prodMk_left hs),
    Measure.prod_apply (hf (measurable_prodMk_left hs))]
  rfl

/-- Realization of a coherent output using its independent gain and noise. -/
noncomputable def fadingSample (x : ℂ) (z : ℂ × ℂ) : CoherentOutput :=
  (z.1, z.1*x + z.2)

theorem fadingSample_joint (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : ℂ × (ℂ × ℂ) => (z.1, fadingSample z.1 z.2))
      (ν.prod (μ.prod circularNoise)) (ν ⊗ₘ fadingReceiverKernel μ) := by
  have hm : Measurable (fun z : ℂ × (ℂ × ℂ) => (z.1, fadingSample z.1 z.2)) := by
    unfold fadingSample
    fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [fadingReceiverKernel_apply, fadingReceiverLaw,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

theorem fadingSample_output (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : ℂ × (ℂ × ℂ) => fadingSample z.1 z.2)
      (ν.prod (μ.prod circularNoise)) (fadingReceiverKernel μ ∘ₘ ν) := by
  have h : MeasurePreserving Prod.snd (ν ⊗ₘ fadingReceiverKernel μ)
      (fadingReceiverKernel μ ∘ₘ ν) := ⟨measurable_snd, Measure.snd_compProd _ _⟩
  exact h.comp (fadingSample_joint μ ν)

variable {U : Type} [MeasurableSpace U] [Fintype U] [StandardBorelSpace U]
    {S : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U ℂ) [IsMarkovKernel P]

/-- The satellites are independent given one cloud symbol. -/
noncomputable def fadingSatellites (S : ℕ) (P : Kernel U ℂ) : Kernel U (Fin S → ℂ) :=
  Kernel.ofFunOfCountable (fun u => Measure.pi fun _ : Fin S => P u)

instance (S : ℕ) : IsMarkovKernel (fadingSatellites S P) := by
  constructor
  intro u
  exact (inferInstance : IsProbabilityMeasure (Measure.pi fun _ : Fin S => P u))

local notation "Cloud" => U × (Fin S → ℂ)

theorem fadingCloud_input (s : Fin S) :
    MeasurePreserving (fun z : Cloud => z.2 s)
      (ρ ⊗ₘ fadingSatellites S P) (P ∘ₘ ρ) := by
  have hm : Measurable (fun z : Cloud => z.2 s) := by fun_prop
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA),
    Measure.bind_apply hA P.aemeasurable]
  apply lintegral_congr
  intro u
  rw [← (measurePreserving_eval (fun _ : Fin S => P u) s).map_eq,
    Measure.map_apply (measurable_pi_apply s) hA]
  rfl

theorem fadingCloud_weak (s : Fin S) :
    MeasurePreserving (fun z : Cloud × (ℂ × ℂ) =>
      (z.1.1, fadingSample (z.1.2 s) z.2))
      ((ρ ⊗ₘ fadingSatellites S P).prod (μ.prod circularNoise))
      (ρ ⊗ₘ (fadingReceiverKernel μ ∘ₖ P)) := by
  refine conditional_seed ρ _ _ _ (fun z : (Fin S → ℂ) × (ℂ × ℂ) =>
    fadingSample (z.1 s) z.2) (by unfold fadingSample; fun_prop) ?_
  intro u
  exact (fadingSample_output μ (P u)).comp
    ((measurePreserving_eval (fun _ : Fin S => P u) s).prod (MeasurePreserving.id _))

theorem fadingCloud_intended (s : Fin S) :
    MeasurePreserving (fun z : Cloud × (ℂ × ℂ) =>
      (z.1.1, z.1.2 s, fadingSample (z.1.2 s) z.2))
      ((ρ ⊗ₘ fadingSatellites S P).prod (μ.prod circularNoise))
      (ρ ⊗ₘ (P ⊗ₖ Kernel.prodMkLeft U (fadingReceiverKernel μ))) := by
  refine conditional_seed ρ _ _ _ (fun z : (Fin S → ℂ) × (ℂ × ℂ) =>
    (z.1 s, fadingSample (z.1 s) z.2)) (by unfold fadingSample; fun_prop) ?_
  intro u
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft]
  exact (fadingSample_joint μ (P u)).comp
    ((measurePreserving_eval (fun _ : Fin S => P u) s).prod (MeasurePreserving.id _))

theorem fadingCloud_rival {s t : Fin S} (hst : t ≠ s) :
    MeasurePreserving (fun z : Cloud × (ℂ × ℂ) =>
      (z.1.1, z.1.2 t, fadingSample (z.1.2 s) z.2))
      ((ρ ⊗ₘ fadingSatellites S P).prod (μ.prod circularNoise))
      (ρ ⊗ₘ (P ×ₖ (fadingReceiverKernel μ ∘ₖ P))) := by
  refine conditional_seed ρ _ _ _ (fun z : (Fin S → ℂ) × (ℂ × ℂ) =>
    (z.1 t, fadingSample (z.1 s) z.2)) (by unfold fadingSample; fun_prop) ?_
  intro u
  rw [Kernel.prod_apply]
  have h := (measurePreserving_prodAssoc (P u) (P u) (μ.prod circularNoise)).comp
    ((fadingDraw_pair (P u) hst).prod (MeasurePreserving.id _))
  exact ((MeasurePreserving.id (P u)).prod (fadingSample_output μ (P u))).comp h

open Lean in
run_cmd do
  for result in #[``fadingDraw_pair, ``fadingSample, ``fadingSample_joint,
      ``fadingSample_output, ``fadingSatellites, ``fadingCloud_input, ``fadingCloud_weak, ``fadingCloud_intended,
      ``fadingCloud_rival] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
