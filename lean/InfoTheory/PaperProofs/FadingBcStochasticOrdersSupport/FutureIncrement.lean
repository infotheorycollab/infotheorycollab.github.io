import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridFuture

/-! Reverse-chain information increments of the weak receiver. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Observation" => Fin (n+1) → CoherentOutput
local notation "Rest" => Fin n → CoherentOutput

private def tailMask (k : ℕ) (y : Observation) : Observation :=
  fun j => if j.val < k then 0 else y j

private theorem tailMask_measurable (k : ℕ) : Measurable (tailMask (n := n) k) := by
  apply Measurable.of_eval
  intro j
  unfold tailMask
  split_ifs <;> fun_prop

private noncomputable def tailKernel (μ₁ μ₂ : Measure ℂ) (k : ℕ) : Kernel Word Observation :=
  (fadingHybridWordKernel μ₁ μ₂ k).map (tailMask k)

private instance (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (k : ℕ) : IsMarkovKernel (tailKernel (n := n) μ₁ μ₂ k) :=
  Kernel.IsMarkovKernel.map _ (tailMask_measurable k)

private theorem hybrid_rows (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (i : Fin (n+1)) (x : Word) :
    let E := fadingHybridOutputSplit i
    let R := fadingSideKernel μ₁ μ₂ i
    (fadingHybridBlockLaw μ₁ μ₂ i.val x).map E =
        (R x).prod (fadingReceiverKernel μ₂ (x i)) ∧
    (fadingHybridBlockLaw μ₁ μ₂ (i.val+1) x).map E =
        (R x).prod (fadingReceiverKernel μ₁ (x i)) := by
  intro E R
  have hrest : R x = ((fadingHybridBlockLaw μ₁ μ₂ i.val x).map E).fst := by
    change ((fadingHybridWordKernel μ₁ μ₂ i.val).map (Prod.fst ∘ E)) x = _
    rw [Kernel.map_apply _ (measurable_fst.comp E.measurable), fadingHybridWordKernel_apply,
      Measure.fst, Measure.map_map measurable_fst E.measurable]
  obtain ⟨hl,hr⟩ := fadingHybridBlockLaw_split μ₁ μ₂ x i
  change (fadingHybridBlockLaw μ₁ μ₂ i.val x).map E = _ at hl
  change (fadingHybridBlockLaw μ₁ μ₂ (i.val+1) x).map E = _ at hr
  rw [hrest, hl, Measure.fst_prod]
  exact ⟨rfl,hr⟩

set_option maxHeartbeats 500000 in
private theorem tail_rows (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (i : Fin (n+1)) (x : Word) :
    let E := fadingHybridOutputSplit i
    let F := fadingFutureKernel μ₁ μ₂ i
    (tailKernel μ₁ μ₂ i.val x).map E =
        (F x).prod (fadingReceiverKernel μ₂ (x i)) ∧
    (tailKernel μ₁ μ₂ (i.val+1) x).map E =
        (F x).prod (Measure.dirac 0) := by
  intro E F
  let D := fadingMaskRest i
  have hd : Measurable D := fadingMaskRest_measurable i
  have hF : F x = (fadingSideKernel μ₁ μ₂ i x).map D := by
    unfold F fadingFutureKernel
    rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hd]
  have hl : E ∘ tailMask i.val = (Prod.map D id) ∘ E := by
    funext y
    refine Prod.ext rfl ?_
    change (if i.val < i.val then 0 else y i) = y i
    simp
  have hr : E ∘ tailMask (i.val+1) = (Prod.map D (fun _ => (0 : CoherentOutput))) ∘ E := by
    funext y
    apply Prod.ext
    · funext j
      have hne : (i.succAbove j).val ≠ i.val := fun h => i.succAbove_ne j (Fin.ext h)
      change (if (i.succAbove j).val < i.val+1 then 0 else y (i.succAbove j)) =
        (if (i.succAbove j).val < i.val then 0 else y (i.succAbove j))
      simp only [show (i.succAbove j).val < i.val+1 ↔ (i.succAbove j).val < i.val by omega]
    · change (if i.val < i.val+1 then 0 else y i) = 0
      simp
  obtain ⟨h₁,h₂⟩ := hybrid_rows μ₁ μ₂ i x
  constructor
  · rw [tailKernel, Kernel.map_apply _ (tailMask_measurable _), fadingHybridWordKernel_apply,
      Measure.map_map E.measurable (tailMask_measurable _), hl,
      ← Measure.map_map (hd.prodMap measurable_id) E.measurable, h₁,
      ← Measure.map_prod_map _ _ hd measurable_id, Measure.map_id, hF]
  · rw [tailKernel, Kernel.map_apply _ (tailMask_measurable _), fadingHybridWordKernel_apply,
      Measure.map_map E.measurable (tailMask_measurable _), hr,
      ← Measure.map_map (hd.prodMap measurable_const) E.measurable, h₂,
      ← Measure.map_prod_map _ _ hd measurable_const, Measure.map_const,
      measure_univ, one_smul, hF]

private theorem split_information (ν : Measure Word) [IsProbabilityMeasure ν]
    (K : Kernel Word Observation) [IsMarkovKernel K]
    (i : Fin (n+1)) :
    jointInformation (ν ⊗ₘ K) = jointInformation (ν ⊗ₘ K.map (fadingHybridOutputSplit i)) := by
  let E := fadingHybridOutputSplit i
  rw [Measure.compProd_map E.measurable]
  exact (jointInformation_map_snd_equiv (ν ⊗ₘ K) E).symm

set_option maxHeartbeats 500000 in
private theorem future_increment (ν : Measure Word) [IsProbabilityMeasure ν]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (i : Fin (n+1)) :
    let F := fadingFutureKernel μ₁ μ₂ i
    jointInformation (ν ⊗ₘ tailKernel μ₁ μ₂ i.val) =
      jointInformation (ν ⊗ₘ tailKernel μ₁ μ₂ (i.val+1)) +
        fadingConditionalInformation μ₂ (F ∘ₘ ν) ((F†ν).map (fun x => x i)) := by
  intro F
  let E := fadingHybridOutputSplit i
  let p := fun x : Word => x i
  have hp : Measurable p := measurable_pi_apply i
  let L : Kernel (Word × Rest) CoherentOutput :=
    ((fadingReceiverKernel μ₂).comap p hp).comap Prod.fst measurable_fst
  let D := Kernel.const (Word × Rest) (Measure.dirac (0 : CoherentOutput))
  have hl : (tailKernel μ₁ μ₂ i.val).map E = F ⊗ₖ L := by
    ext x s hs
    rw [Kernel.map_apply _ E.measurable, (tail_rows μ₁ μ₂ i x).1,
      Measure.prod_apply hs, Kernel.compProd_apply hs]
    rfl
  have hr : (tailKernel μ₁ μ₂ (i.val+1)).map E = F ⊗ₖ D := by
    ext x s hs
    rw [Kernel.map_apply _ E.measurable, (tail_rows μ₁ μ₂ i x).2,
      Measure.prod_apply hs, Kernel.compProd_apply hs]
    rfl
  have hzero : jointInformation (ν ⊗ₘ (F ⊗ₖ D)) = jointInformation (ν ⊗ₘ F) := by
    rw [← Measure.compProd_assoc', show D = Kernel.const (Word × Rest)
      (Measure.dirac (0 : CoherentOutput)) from rfl, Measure.compProd_const]
    exact jointInformation_independent_output _ _
  let J := ν ⊗ₘ (F ⊗ₖ L)
  have hj : J.map (fun z => (z.1,z.2.1)) = ν ⊗ₘ F := by
    change (ν ⊗ₘ (F ⊗ₖ L)).map (Prod.map id Prod.fst) = _
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_compProd]
  have hcond : jointOutputConditionalInformation J =
      fadingConditionalInformation μ₂ (F ∘ₘ ν) ((F†ν).map p) := by
    let A : (Word × Rest) × CoherentOutput ≃ᵐ Word × (Rest × CoherentOutput) :=
      MeasurableEquiv.prodAssoc
    have hA : J = (ν ⊗ₘ F ⊗ₘ L).map A := Measure.compProd_assoc'.symm
    let hprob : IsProbabilityMeasure ((ν ⊗ₘ F ⊗ₘ L).map A) :=
      (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance
    have heq {J₁ J₂ : Measure (Word × (Rest × CoherentOutput))}
        [IsProbabilityMeasure J₁] [IsProbabilityMeasure J₂] (h : J₁ = J₂) :
        jointOutputConditionalInformation J₁ = jointOutputConditionalInformation J₂ := by
      subst J₂
      rfl
    exact (heq hA).trans (coherent_coordinate_conditional_information ν F μ₂ p hp)
  rw [split_information ν (tailKernel μ₁ μ₂ i.val) i,
    split_information ν (tailKernel μ₁ μ₂ (i.val+1)) i, hl, hr, hzero]
  exact (jointInformation_output_chain J).trans (congrArg₂ (· + ·) (congrArg jointInformation hj) hcond)

private theorem reverse_sum {m : ℕ} (f : ℕ → ℝ≥0∞) (c : Fin m → ℝ≥0∞)
    (h : ∀ i : Fin m, f i.val = f (i.val+1) + c i) :
    ∑ i, c i ≤ f 0 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, show f 0 = f 1 + c 0 from h 0, add_comm (f 1)]
    exact add_le_add le_rfl (ih (fun j => f (j+1)) (fun i => c i.succ) (fun i => h i.succ))

/-- Reverse-chain lower bound on receiver two's block information with
each posterior refined by receiver one's past outputs. -/
theorem fadingWord_side_lower (ν : Measure Word) [IsProbabilityMeasure ν]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (∑ i : Fin (n+1), fadingConditionalInformation μ₂ (fadingSideKernel μ₁ μ₂ i ∘ₘ ν)
      (((fadingSideKernel μ₁ μ₂ i)†ν).map (fun x => x i))) ≤
      jointInformation (ν ⊗ₘ fadingWordReceiverKernel (fun _ => μ₂)) := by
  have h0 : tailKernel (n := n) μ₁ μ₂ 0 =
      fadingWordReceiverKernel (n := n+1) (fun _ => μ₂) := by
    have hm : tailMask (n := n) 0 = id := by
      funext y i
      simp [tailMask]
    ext x s hs
    rw [tailKernel, Kernel.map_apply _ (tailMask_measurable _), fadingHybridWordKernel_apply,
      hm, Measure.map_id, (fadingHybridBlockLaw_endpoints μ₁ μ₂ x).2,
      fadingWordReceiverKernel_apply]
  rw [← h0]
  let f := fun k => jointInformation (ν ⊗ₘ tailKernel μ₁ μ₂ k)
  let c := fun i : Fin (n+1) => fadingConditionalInformation μ₂ (fadingFutureKernel μ₁ μ₂ i ∘ₘ ν)
    (((fadingFutureKernel μ₁ μ₂ i)†ν).map (fun x => x i))
  refine le_trans ?_ (reverse_sum f c (fun i => future_increment ν μ₁ μ₂ i))
  apply Finset.sum_le_sum
  intro i _
  exact fading_posterior_refinement μ₂ ν (fadingSideKernel μ₁ μ₂ i)
    (Kernel.deterministic (fadingMaskRest i) (fadingMaskRest_measurable i))
    (fun x => x i) (measurable_pi_apply i)

open Lean in
run_cmd do
  for result in #[``fadingWord_side_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
