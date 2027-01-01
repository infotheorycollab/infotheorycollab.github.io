import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Lean.Util.CollectAxioms

/-! Distributions of selected words from independent sender and helper codebooks. -/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

variable {I J X H : Type*} [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace H]

/-- The two codebooks are independent, and each is an independent product of input laws. -/
def rectangularBookMeasure (μ : Measure X) (ν : Measure H) : Measure ((I → X) × (J → H)) :=
  (Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : J => ν)

instance (μ : Measure X) (ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rectangularBookMeasure μ ν (I := I) (J := J)) := by
  unfold rectangularBookMeasure
  infer_instance

private theorem independent_book_pair {A B : Type*} [Fintype A] [MeasurableSpace B]
    (μ : Measure B) [IsProbabilityMeasure μ] {i j : A} (hij : i ≠ j) :
    (Measure.pi fun _ : A => μ).map (fun book => (book i, book j)) = μ.prod μ := by
  let P : Measure (A → B) := Measure.pi fun _ : A => μ
  have hI : iIndepFun (fun (a : A) (w : A → B) => w a) P :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h := (hI.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  change P.map (fun book => (book i, book j)) =
    (P.map (fun b => b i)).prod (P.map (fun b => b j)) at h
  unfold P at h
  rwa [(measurePreserving_eval (fun _ : A => μ) i).map_eq,
    (measurePreserving_eval (fun _ : A => μ) j).map_eq] at h

theorem rectangular_word_pair (μ : Measure X) (ν : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : I) (j : J) :
    (rectangularBookMeasure μ ν).map (fun w => (w.1 i, w.2 j)) = μ.prod ν := by
  unfold rectangularBookMeasure
  change ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : J => ν)).map
    (Prod.map (fun a => a i) (fun b => b j)) = _
  rw [← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply j),
    (measurePreserving_eval (fun _ : I => μ) i).map_eq,
    (measurePreserving_eval (fun _ : J => ν) j).map_eq]

theorem rectangular_shared_sender (μ : Measure X) (ν : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : I) {j j' : J} (h : j ≠ j') :
    (rectangularBookMeasure μ ν).map (fun w => (w.1 i, (w.2 j, w.2 j'))) = μ.prod (ν.prod ν) := by
  change ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : J => ν)).map
    (Prod.map (fun a => a i) (fun b => (b j, b j'))) = _
  rw [← Measure.map_prod_map _ _ (measurable_pi_apply i)
      ((measurable_pi_apply j).prodMk (measurable_pi_apply j')),
    (measurePreserving_eval (fun _ : I => μ) i).map_eq, independent_book_pair ν h]

theorem rectangular_shared_helper (μ : Measure X) (ν : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {i i' : I} (h : i ≠ i') (j : J) :
    (rectangularBookMeasure μ ν).map (fun w => (w.2 j, (w.1 i, w.1 i'))) = ν.prod (μ.prod μ) := by
  have hSwap : Measurable (Prod.swap : (X × X) × H → H × (X × X)) := measurable_swap
  have hProject : Measurable (fun w : (I → X) × (J → H) =>
      ((w.1 i, w.1 i'), w.2 j)) := by fun_prop
  rw [show (fun w : (I → X) × (J → H) => (w.2 j, (w.1 i, w.1 i'))) =
      Prod.swap ∘ (fun w => ((w.1 i, w.1 i'), w.2 j)) by rfl,
    ← Measure.map_map hSwap hProject]
  have hp : (rectangularBookMeasure μ ν).map (fun w => ((w.1 i, w.1 i'), w.2 j)) =
      (μ.prod μ).prod ν := by
    change ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : J => ν)).map
      (Prod.map (fun a => (a i, a i')) (fun b => b j)) = _
    rw [← Measure.map_prod_map _ _ ((measurable_pi_apply i).prodMk (measurable_pi_apply i'))
        (measurable_pi_apply j), independent_book_pair μ h,
      (measurePreserving_eval (fun _ : J => ν) j).map_eq]
  rw [hp, Measure.prod_swap]

theorem rectangular_disjoint_words (μ : Measure X) (ν : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {i i' : I} {j j' : J}
    (hi : i ≠ i') (hj : j ≠ j') :
    (rectangularBookMeasure μ ν).map (fun w => ((w.1 i, w.1 i'), (w.2 j, w.2 j'))) =
      (μ.prod μ).prod (ν.prod ν) := by
  change ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : J => ν)).map
    (Prod.map (fun a => (a i, a i')) (fun b => (b j, b j'))) = _
  rw [← Measure.map_prod_map _ _ ((measurable_pi_apply i).prodMk (measurable_pi_apply i'))
      ((measurable_pi_apply j).prodMk (measurable_pi_apply j')),
    independent_book_pair μ hi, independent_book_pair ν hj]

/-- A sender-helper pair is independent of another pair using neither of its words. -/
theorem rectangular_independent_pairs (μ : Measure X) (ν : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {i i' : I} {j j' : J}
    (hi : i ≠ i') (hj : j ≠ j') :
    IndepFun (fun w => (w.1 i, w.2 j)) (fun w => (w.1 i', w.2 j'))
      (rectangularBookMeasure μ ν) := by
  let e1 : (X × X) × (H × H) ≃ᵐ X × (X × (H × H)) := MeasurableEquiv.prodAssoc
  let e2 : X × (H × H) ≃ᵐ (X × H) × H := MeasurableEquiv.prodAssoc.symm
  let e3 : (X × H) × H ≃ᵐ (H × X) × H :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl H)
  let e4 : (H × X) × H ≃ᵐ H × (X × H) := MeasurableEquiv.prodAssoc
  let e5 : X × (H × (X × H)) ≃ᵐ (X × H) × (X × H) := MeasurableEquiv.prodAssoc.symm
  have h2 : (μ.prod (ν.prod ν)).map e2 = (μ.prod ν).prod ν :=
    (measurePreserving_prodAssoc μ ν ν).symm.map_eq
  have h3 : ((μ.prod ν).prod ν).map e3 = (ν.prod μ).prod ν := by
    change ((μ.prod ν).prod ν).map (Prod.map Prod.swap id) = _
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id]
  have h4 : ((ν.prod μ).prod ν).map e4 = ν.prod (μ.prod ν) :=
    (measurePreserving_prodAssoc ν μ ν).map_eq
  let f : (I → X) × (J → H) → X × H := fun w => (w.1 i, w.2 j)
  let g : (I → X) × (J → H) → X × H := fun w => (w.1 i', w.2 j')
  let v : (I → X) × (J → H) → (X × X) × (H × H) :=
    fun w => ((w.1 i, w.1 i'), (w.2 j, w.2 j'))
  let perm : (X × X) × (H × H) → (X × H) × (X × H) :=
    (e5 ∘ Prod.map id (e4 ∘ e3 ∘ e2)) ∘ e1
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hv : Measurable v := by unfold v; fun_prop
  have hrest : Measurable (e4 ∘ e3 ∘ e2) := e4.measurable.comp (e3.measurable.comp e2.measurable)
  have hperm : Measurable perm :=
    e5.measurable.comp ((measurable_id.prodMap hrest).comp e1.measurable)
  apply (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).2
  change (rectangularBookMeasure μ ν).map (perm ∘ v) =
    ((rectangularBookMeasure μ ν).map f).prod ((rectangularBookMeasure μ ν).map g)
  rw [← Measure.map_map hperm hv, show (rectangularBookMeasure μ ν).map v = _ from
    rectangular_disjoint_words μ ν hi hj, show (rectangularBookMeasure μ ν).map f = _ from
    rectangular_word_pair μ ν i j, show (rectangularBookMeasure μ ν).map g = _ from
    rectangular_word_pair μ ν i' j']
  unfold perm
  rw [← Measure.map_map (e5.measurable.comp (measurable_id.prodMap hrest)) e1.measurable,
    show ((μ.prod μ).prod (ν.prod ν)).map e1 = _ from
      (measurePreserving_prodAssoc μ μ (ν.prod ν)).map_eq,
    ← Measure.map_map e5.measurable (measurable_id.prodMap hrest),
    ← Measure.map_prod_map _ _ measurable_id hrest, Measure.map_id,
    ← Measure.map_map e4.measurable (e3.measurable.comp e2.measurable),
    ← Measure.map_map e3.measurable e2.measurable, h2, h3, h4]
  exact (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm.map_eq

open Lean in
run_cmd do
  for decl in [``rectangular_word_pair, ``rectangular_shared_sender,
      ``rectangular_shared_helper, ``rectangular_disjoint_words, ``rectangular_independent_pairs] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
