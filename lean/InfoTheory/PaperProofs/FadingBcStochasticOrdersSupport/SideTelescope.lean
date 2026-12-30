import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WeakMessageInformation

/-! An additive telescoping identity for arbitrary word laws and the actual hybrid posterior. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Observation" => Fin (n+1) → CoherentOutput
local notation "Rest" => Fin n → CoherentOutput

private theorem side_split_rows (μ₁ μ₂ : Measure ℂ)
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

private theorem switched_information (ν : Measure Word) [IsProbabilityMeasure ν]
    (K : Kernel Word Observation) [IsMarkovKernel K]
    (i : Fin (n+1)) :
    jointInformation (ν ⊗ₘ K) = jointInformation (ν ⊗ₘ K.map (fadingHybridOutputSplit i)) := by
  let E := fadingHybridOutputSplit i
  rw [Measure.compProd_map E.measurable]
  exact (jointInformation_map_snd_equiv (ν ⊗ₘ K) E).symm

set_option maxHeartbeats 500000 in
private theorem side_increment (ν : Measure Word) [IsProbabilityMeasure ν]
    (K : Kernel Word Observation) [IsMarkovKernel K]
    (R : Kernel Word Rest) [IsMarkovKernel R]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (i : Fin (n+1))
    (h : ∀ x : Word, (K x).map (fadingHybridOutputSplit i) =
       (R x).prod (fadingReceiverKernel μ (x i))) :
    jointInformation (ν ⊗ₘ K) = jointInformation (ν ⊗ₘ R) +
      fadingConditionalInformation μ (R ∘ₘ ν) ((R†ν).map (fun x => x i)) := by
  let E := fadingHybridOutputSplit i
  let p := fun x : Word => x i
  have hp : Measurable p := measurable_pi_apply i
  let L : Kernel (Word × Rest) CoherentOutput :=
    ((fadingReceiverKernel μ).comap p hp).comap Prod.fst measurable_fst
  have hl : K.map E = R ⊗ₖ L := by
    ext x s hs
    rw [Kernel.map_apply _ E.measurable, h x, Measure.prod_apply hs, Kernel.compProd_apply hs]
    rfl
  let J := ν ⊗ₘ (R ⊗ₖ L)
  have hj : J.map (fun z => (z.1,z.2.1)) = ν ⊗ₘ R := by
    change (ν ⊗ₘ (R ⊗ₖ L)).map (Prod.map id Prod.fst) = _
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_compProd]
  have hcond : jointOutputConditionalInformation J =
      fadingConditionalInformation μ (R ∘ₘ ν) ((R†ν).map p) := by
    let A : (Word × Rest) × CoherentOutput ≃ᵐ Word × (Rest × CoherentOutput) :=
      MeasurableEquiv.prodAssoc
    have hA : J = (ν ⊗ₘ R ⊗ₘ L).map A := Measure.compProd_assoc'.symm
    let hprob : IsProbabilityMeasure ((ν ⊗ₘ R ⊗ₘ L).map A) :=
      (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance
    have heq {J₁ J₂ : Measure (Word × (Rest × CoherentOutput))}
        [IsProbabilityMeasure J₁] [IsProbabilityMeasure J₂] (h : J₁ = J₂) :
        jointOutputConditionalInformation J₁ = jointOutputConditionalInformation J₂ := by
      subst J₂
      rfl
    exact (heq hA).trans (coherent_coordinate_conditional_information ν R μ p hp)
  rw [switched_information ν K i, hl]
  exact (jointInformation_output_chain J).trans (congrArg₂ (· + ·) (congrArg jointInformation hj) hcond)

private theorem additive_telescope {m : ℕ} (f : ℕ → ℝ≥0∞) (a b : Fin m → ℝ≥0∞)
    (h : ∀ i : Fin m, f (i.val+1) + b i = f i.val + a i) :
    f m + ∑ i, b i = f 0 + ∑ i, a i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => h i.castSucc)
    have hs : f (m+1) + b (Fin.last m) = f m + a (Fin.last m) := h (Fin.last m)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_comm (∑ i : Fin m, b i.castSucc),
      ← add_assoc, hs, add_right_comm, hh, add_assoc]

/-- The exact additive identity for switching between the two physical
word channels. No finiteness assumption or subtraction is required. -/
theorem fadingWord_side_telescope (ν : Measure Word) [IsProbabilityMeasure ν]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    let R := fun i : Fin (n+1) => fadingSideKernel μ₁ μ₂ i
    let c := fun (μ : Measure ℂ) (i : Fin (n+1)) => fadingConditionalInformation μ (R i ∘ₘ ν) (((R i)†ν).map (fun x => x i))
    jointInformation (ν ⊗ₘ fadingWordReceiverKernel (fun _ => μ₁)) + ∑ i, c μ₂ i =
      jointInformation (ν ⊗ₘ fadingWordReceiverKernel (fun _ => μ₂)) + ∑ i, c μ₁ i := by
  intro R c
  let f (k : ℕ) := jointInformation (ν ⊗ₘ fadingHybridWordKernel μ₁ μ₂ k)
  have step (i : Fin (n+1)) : f (i.val+1) + c μ₂ i = f i.val + c μ₁ i := by
    have h₁ := side_increment ν (fadingHybridWordKernel μ₁ μ₂ (i.val+1)) (R i) μ₁ i
      (fun x => by rw [fadingHybridWordKernel_apply]; exact (side_split_rows μ₁ μ₂ i x).2)
    have h₂ := side_increment ν (fadingHybridWordKernel μ₁ μ₂ i.val) (R i) μ₂ i
      (fun x => by rw [fadingHybridWordKernel_apply]; exact (side_split_rows μ₁ μ₂ i x).1)
    unfold f
    rw [h₁, h₂]
    exact add_right_comm _ _ _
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
  have h := additive_telescope f (c μ₁) (c μ₂) step
  dsimp only [f] at h
  rwa [h₁,h₂] at h

/-- Conditional symbol information with the exact joint auxiliary
(M₂, receiver-one past, receiver-two future). -/
noncomputable def fadingSideConditional {B : ℕ} (π : Measure (Fin B))
    (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (μ : Measure ℂ) (i : Fin (n+1)) : ℝ≥0∞ :=
  let R := fadingSideKernel μ₁ μ₂ i
  fadingConditionalInformation μ (π ⊗ₘ (R ∘ₖ K)) (fadingAuxiliaryPosterior K R i)

/-- Averaging the exact identity over M₂ preserves the same auxiliary
in both symbol information terms, even for a randomized encoder. -/
theorem fadingMessage_side_telescope {B : ℕ} (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (∑ b, π {b} * jointInformation (K b ⊗ₘ fadingWordReceiverKernel (fun _ => μ₁))) +
      ∑ i, fadingSideConditional π K μ₁ μ₂ μ₂ i =
    (∑ b, π {b} * jointInformation (K b ⊗ₘ fadingWordReceiverKernel (fun _ => μ₂))) +
      ∑ i, fadingSideConditional π K μ₁ μ₂ μ₁ i := by
  unfold fadingSideConditional
  simp_rw [fadingAuxiliaryPosterior_rows, lintegral_fintype]
  conv_lhs => rhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm (π {b}), mul_comm (π {b}),
    ← add_mul, ← add_mul]
  exact congrArg (fun t => t * π {b}) (fadingWord_side_telescope (K b) μ₁ μ₂)

open Lean in
run_cmd do
  for result in #[``fadingWord_side_telescope, ``fadingMessage_side_telescope] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
