import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalBlockChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChainSteps
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MutualReferenceEntropy

/-! Dropping conditioning after expanding the Gaussian block entropy. -/

noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open MimoIcConstantDof

variable {Γ E : Type*} [MeasurableSpace Γ] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E]

/-- A coarsening preserves conditional entropy when the original conditioning
variable can be recovered almost surely. -/
theorem conditional_reference_entropy_of_recovery {Δ : Type*} [MeasurableSpace Δ]
    (P : Measure (Γ × E)) [IsProbabilityMeasure P] (Q : Measure E) [IsProbabilityMeasure Q]
    (c : E → ℝ) (f : Γ → Δ) (g : Δ → Γ) (hf : Measurable f) (hg : Measurable g)
    (hRecover : ∀ᵐ p ∂P, g (f p.1) = p.1) (hKL : conditionalReferenceKL P Q ≠ ⊤) :
    conditionalReferenceEntropy P Q c = conditionalReferenceEntropy (P.map (Prod.map f id)) Q c := by
  let T := P.map (Prod.map f id)
  have hMapF : Measurable (Prod.map f id : Γ × E → Δ × E) := hf.prodMap measurable_id
  have hMapG : Measurable (Prod.map g id : Δ × E → Γ × E) := hg.prodMap measurable_id
  have : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hMapF.aemeasurable).mpr inferInstance
  have hTKL : conditionalReferenceKL T Q ≠ ⊤ :=
    ne_top_of_le_ne_top hKL (conditionalReferenceKL_coarsen P Q f hf)
  have hBack : T.map (Prod.map g id) = P := by
    rw [show T = P.map (Prod.map f id) from rfl, Measure.map_map hMapG hMapF]
    conv_rhs => rw [← (show P.map id = P from Measure.map_id)]
    apply Measure.map_congr
    filter_upwards [hRecover] with p hp
    exact Prod.ext hp rfl
  apply le_antisymm (conditionalReferenceEntropy_coarsen P Q c f hf hKL)
  have h := conditionalReferenceEntropy_coarsen T Q c g hg hTKL
  rw [hBack] at h
  exact h

/-- The conditional reference divergence of each coordinate given the actual
past is finite whenever the whole block reference divergence is finite. -/
theorem blockPastJoint_referenceKL_finite {n : ℕ} (P : Measure (Γ × (Fin n → E)))
    [IsProbabilityMeasure P] (Q : Measure E) [IsProbabilityMeasure Q]
    (hKL : conditionalReferenceKL P (Measure.pi (fun _ : Fin n ↦ Q)) ≠ ⊤) (t : Fin n) :
    conditionalReferenceKL (blockPastJoint P t) Q ≠ ⊤ := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    cases t using Fin.lastCases with
    | last =>
      let e := blockSplit E n
      let T : Γ × (Fin (n + 1) → E) → Γ × ((Fin n → E) × E) := Prod.map id e
      let R := P.map T
      have hT : Measurable T := measurable_id.prodMap e.measurable
      have : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
      have hE := conditionalReferenceKL_output_equiv P (Measure.pi (fun _ : Fin (n + 1) ↦ Q)) e
      rw [blockSplit_map_pi] at hE
      have hR : conditionalReferenceKL R ((Measure.pi (fun _ : Fin n ↦ Q)).prod Q) ≠ ⊤ := by
        change conditionalReferenceKL (P.map T) _ ≠ ⊤
        rwa [hE]
      have h := conditionalReferenceKL_pair_chain R (Measure.pi (fun _ : Fin n ↦ Q)) Q
      have hRight := (ENNReal.add_ne_top.mp (h ▸ hR)).2
      have hMap : R.map (MeasurableEquiv.prodAssoc.symm :
          Γ × ((Fin n → E) × E) ≃ᵐ (Γ × (Fin n → E)) × E) = blockPastJoint P (Fin.last n) := by
        rw [show R = P.map T from rfl, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hT]
        unfold blockPastJoint
        congr 1
        funext z
        change ((z.1, (blockSplit E n z.2).1), (blockSplit E n z.2).2) = _
        rw [blockSplit_apply]; rfl
      exact hMap ▸ hRight
    | cast i =>
      let pre : Γ × (Fin (n + 1) → E) → Γ × (Fin n → E) :=
        fun z ↦ (z.1, fun j ↦ z.2 j.castSucc)
      let R := P.map pre
      have hPrefix : Measurable pre := by unfold pre; fun_prop
      have : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hPrefix.aemeasurable).mpr inferInstance
      have hR := conditional_block_prefix_kl_finite n P Q hKL
      have hMap : blockPastJoint R i = blockPastJoint P i.castSucc := by
        unfold blockPastJoint R
        rw [Measure.map_map (by fun_prop) hPrefix]
        rfl
      exact hMap ▸ ih R hR i

/-- A conditional block entropy is bounded by the sum of the coordinate
entropies after each actual prefix is measurably coarsened. -/
theorem conditional_block_entropy_le_of_coarsening {n : ℕ} (P : Measure (Γ × (Fin n → E)))
    [IsProbabilityMeasure P] (Q : Measure E) [IsProbabilityMeasure Q]
    (c : E → ℝ) (hc : Measurable c)
    (hInt : ∀ i : Fin n, Integrable (fun z : Γ × (Fin n → E) ↦ c (z.2 i)) P)
    (hKL : conditionalReferenceKL P (Measure.pi (fun _ : Fin n ↦ Q)) ≠ ⊤)
    {Δ : Fin n → Type*} [∀ i, MeasurableSpace (Δ i)]
    (coarse : ∀ i : Fin n, (Γ × (Fin i.val → E)) → Δ i)
    (hCoarse : ∀ i, Measurable (coarse i)) :
    conditionalReferenceEntropy P (Measure.pi (fun _ : Fin n ↦ Q)) (blockReferenceCost c) ≤
      ∑ i : Fin n, conditionalReferenceEntropy ((blockPastJoint P i).map (Prod.map (coarse i) id)) Q c := by
  rw [conditional_block_chain n P Q c hc hInt hKL]
  apply Finset.sum_le_sum
  intro i _
  have : IsProbabilityMeasure (blockPastJoint P i) := by
    unfold blockPastJoint
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact conditionalReferenceEntropy_coarsen (blockPastJoint P i) Q c (coarse i) (hCoarse i)
    (blockPastJoint_referenceKL_finite P Q hKL i)

/-- The ordinary block entropy is bounded by conditional coordinate entropies
when each conditioning variable is a function of only the preceding coordinates. -/
theorem block_entropy_le_of_history_function {n : ℕ} (P : Measure (Fin n → E))
    [IsProbabilityMeasure P] (Q : Measure E) [IsProbabilityMeasure Q]
    (c : E → ℝ) (hc : Measurable c) (hInt : ∀ i : Fin n, Integrable (fun z ↦ c (z i)) P)
    (hKL : klDiv P (Measure.pi (fun _ : Fin n ↦ Q)) ≠ ⊤)
    {Δ : Fin n → Type*} [∀ i, MeasurableSpace (Δ i)]
    (coarse : ∀ i : Fin n, (Fin i.val → E) → Δ i) (hCoarse : ∀ i, Measurable (coarse i)) :
    (∫ z, ∑ j, c (z j) ∂P) - (klDiv P (Measure.pi (fun _ : Fin n ↦ Q))).toReal ≤
      ∑ i : Fin n, conditionalReferenceEntropy
        (P.map (fun z ↦ (coarse i (fun j ↦ z ⟨j.val, j.isLt.trans i.isLt⟩), z i))) Q c := by
  let U := unitReferenceJoint P
  have hU : U = P.map (fun z ↦ ((), z)) := Measure.dirac_prod ()
  have hIntU (i : Fin n) : Integrable (fun p : Unit × (Fin n → E) ↦ c (p.2 i)) U := by
    unfold U unitReferenceJoint
    exact (hInt i).comp_snd (Measure.dirac ())
  have hKLU : conditionalReferenceKL U (Measure.pi (fun _ : Fin n ↦ Q)) ≠ ⊤ := by
    rw [show U = unitReferenceJoint P from rfl, unitReferenceJoint_kl]
    exact hKL
  have h := conditional_block_entropy_le_of_coarsening U Q c hc hIntU hKLU
    (fun i (p : Unit × (Fin i.val → E)) ↦ coarse i p.2)
    (fun i ↦ (hCoarse i).comp measurable_snd)
  change conditionalReferenceEntropy (unitReferenceJoint P) _ _ ≤ _ at h
  rw [unitReferenceJoint_entropy] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hPast : Measurable (fun z : Unit × (Fin n → E) ↦
      ((z.1, fun j : Fin i.val ↦ z.2 ⟨j.val, j.isLt.trans i.isLt⟩), z.2 i)) := by fun_prop
  unfold blockPastJoint
  rw [hU, Measure.map_map hPast (show Measurable (fun z : Fin n → E ↦ ((), z)) by fun_prop),
    Measure.map_map ((show Measurable (fun p : Unit × (Fin i.val → E) ↦ coarse i p.2) from (hCoarse i).comp measurable_snd).prodMap measurable_id)
      (hPast.comp (show Measurable (fun z : Fin n → E ↦ ((), z)) by fun_prop))]
  rfl

/-- The message information equals the destination entropy plus the relay
entropy given the message and destination, minus the joint conditional entropy. -/
theorem message_information_eq_two_output_entropy {M Y R : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Y]
    [MeasurableSpace R] [StandardBorelSpace R] [Nonempty R]
    (P : Measure (M × (Y × R))) [IsProbabilityMeasure P]
    (Q : Measure Y) (S : Measure R) [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (c : Y → ℝ) (d : R → ℝ) (hc : Measurable c) (hd : Measurable d)
    (hY : Integrable (fun p : M × (Y × R) ↦ c p.2.1) P)
    (hR : Integrable (fun p : M × (Y × R) ↦ d p.2.2) P)
    (hKL : conditionalReferenceKL P (Q.prod S) ≠ ⊤) :
    let U := P.map (fun p ↦ (p.1, p.2.1))
    let F := P.map (MeasurableEquiv.prodAssoc.symm : M × (Y × R) ≃ᵐ (M × Y) × R)
    jointMutualInformation U ≠ ⊤ ∧ (jointMutualInformation U).toReal =
      ((∫ y, c y ∂U.snd) - (klDiv U.snd Q).toReal) + conditionalReferenceEntropy F S d -
        conditionalReferenceEntropy P (Q.prod S) (fun p ↦ c p.1 + d p.2) := by
  intro U F
  have : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable).mpr inferInstance
  have hChain := conditionalReferenceKL_pair_chain P Q S
  change conditionalReferenceKL P (Q.prod S) = conditionalReferenceKL U Q + conditionalReferenceKL F S at hChain
  have hUKL := (ENNReal.add_ne_top.mp (hChain ▸ hKL)).1
  have hI := mutualInformation_eq_reference_entropy_difference U Q c hUKL
  have hEnt := conditionalReferenceEntropy_pair_chain P Q S c d hc hd hY hR hKL
  change conditionalReferenceEntropy P (Q.prod S) _ =
    conditionalReferenceEntropy U Q c + conditionalReferenceEntropy F S d at hEnt
  constructor
  · have eq : jointMutualInformation U + klDiv U.snd Q = conditionalReferenceKL U Q :=
      jointMutualInformation_add_klDiv_output U Q
    rw [← eq] at hUKL
    exact (ENNReal.add_ne_top.mp hUKL).1
  · linarith only [hI, hEnt]

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
